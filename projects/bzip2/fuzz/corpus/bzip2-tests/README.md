# bzip2-tests seeds

The `.bz2` and `.bz2.bad` files under 100 kB of the bzip2-tests collection, seeds of the
`decompress` target (`fuzz/run.sh` reads this directory after `corpus/seed/`; `fuzz/coverage.sh
decompress` replays it). OSS-Fuzz seeds its bzip2 decompression target with the same files
(`oss-fuzz/projects/bzip2/build.sh`).

- Source: `https://sourceware.org/git/bzip2-tests.git`
- Commit: `5f31d0d2ef548f5232e1806796817f8e342ff63f` ("README: Correct name of run-tests.sh
  script")

## What is here

- Every `*.bz2` and `*.bz2.bad` file of the collection that is smaller than 100 000 bytes: 42
  files. Each stays in its source directory, at its path in the collection (`lbzip2/`,
  `go/compress/`, `go/crypto/`, `commons-compress/`, `dotnetzip/`, `pyflate/`).
  `.bz2.bad` files are corrupt on purpose (the collection's `README` says so): the harness
  must give the same verdict on them with libbz2 and the oracle. The largest file is
  `go/crypto/SigVer.rsp.bz2`, 95 485 bytes.
- Beside them, the `README` and license files of each directory they came from, unchanged,
  since the collection mixes licenses and each file stays with its own: `commons-compress/`
  (Apache License 2.0: `LICENSE.txt`, `NOTICE.txt`), `dotnetzip/` (Ms-PL: `License.txt`, and
  `License.zlib.txt` for the BZ2 resources), `go/` (BSD-style: `LICENSE`; `go/README` is the
  directory above `go/compress/` and `go/crypto/`), `lbzip2/` (GPLv3: `COPYING`), `pyflate/`
  (the `README`'s terms: any DFSG-compatible license). The collection's top-level `README`
  is here too.
- Not here: the files of 100 kB or more (`go/compress/Isaac.Newton-Opticks.txt.bz2`,
  `go/regexp/re2-exhaustive.txt.bz2`, `dotnetzip/dancing-color.ps.bz2`,
  `commons-compress/zip64support.tar.bz2`), and the `.md5` files, which hold the checksum of
  the original input and are of no use to a fuzzer that compares two decompressors.

libFuzzer reads the license and `README` files as inputs too (they are not `.bz2` data, so
every decompressor rejects them: that is a valid, cheap input).

## Redo it

From a clean directory (the collection is cloned outside the repository), with `$repo` the
repository root:

    git clone https://sourceware.org/git/bzip2-tests.git /tmp/bzip2-tests
    git -C /tmp/bzip2-tests checkout 5f31d0d2ef548f5232e1806796817f8e342ff63f
    dest=$repo/projects/bzip2/fuzz/corpus/bzip2-tests
    cd /tmp/bzip2-tests
    find . -path ./.git -prune -o -type f \( -name '*.bz2' -o -name '*.bz2.bad' \) \
        -size -100000c -print | sort > /tmp/selected
    { echo ./README
      while read f; do
          d=$(dirname "$f")
          while [ "$d" != . ]; do
              ls "$d"/README* "$d"/LICENSE* "$d"/COPYING* "$d"/NOTICE* "$d"/License* 2>/dev/null
              d=$(dirname "$d")
          done
      done < /tmp/selected
      cat /tmp/selected; } | sort -u > /tmp/files
    tar -cf - -T /tmp/files | tar -xf - -C "$dest"

`-size -100000c` selects files of fewer than 100 000 bytes. The files are committed with
`git add -f`, because the root `.gitignore` ignores `fuzz/corpus/*/` apart from `seed/` and
`stream_vm-seed/`. This `README.md` is the only file here that is not from the collection.

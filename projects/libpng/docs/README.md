# libpng documentation

Written by afe-fleet tasks; see `../README.md`. Each document names the task that maintains it.
`surface-area.json` is generated, in the project's image, from the repository root:

```sh
tools/ingest_oss_fuzz.py surface libpng --header png.h --header pngconf.h \
    --private-header pngpriv.h --cmake-flag=-DPNG_TESTS=OFF --cmake-flag=-DPNG_TOOLS=OFF \
    --cmake-flag=-DPNG_SHARED=OFF --cmake-flag=-DPNG_HARDWARE_OPTIMIZATIONS=OFF
```

`PNG_HARDWARE_OPTIMIZATIONS=OFF`: without it CMake adds the host's SIMD filters (`intel/` on x86,
`arm/` on ARM), so the surface would depend on the host, and list code that cannot be cited
(`../STYLE.md`).

It is libpng's default configuration (`scripts/pnglibconf.h.prebuilt`: reading and writing),
not OSS-Fuzz's read-only one (`../fuzz/oss-fuzz.md`), so that it covers the whole library; the
`plan` task decides what the formalization covers. `pngpriv.h` is the only private header given:
`pngstruct.h`, `pnginfo.h` and `pngdebug.h` refuse to be included except through it. The
surface-area task documents this skeleton in `surface-area.md`.

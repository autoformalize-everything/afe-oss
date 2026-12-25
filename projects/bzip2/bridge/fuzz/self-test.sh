#!/bin/sh
# self-test.sh [NAME...]: after build.sh, from any directory, in the image afe-bzip2-bridge:dev.
#
# 1. Each harness runs for one minute and must find nothing.
# 2. Each mistake below is planted in a scratch copy of the project (build/self-test/NAME), which
#    is built with the copy's own build.sh; the harness named with it must report a disagreement
#    or a stop within two minutes.
# With names, only those mistakes are tried, and part 1 is left out.
set -eu

fuzz=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(CDPATH= cd -- "$fuzz/../.." && pwd)
scratch="$fuzz/build/self-test"
rm -rf "$scratch"
mkdir -p "$scratch"
only=" $* "
failed=0

# plant NAME HARNESS FILE OLD NEW: copy the project, replace the one OLD in bridge/FILE with NEW,
# and build. The compiled lifted code is copied too, so that only what the change reaches is
# compiled again. Runs in the background; NAME.harness is written before.
names=
plant() {
    [ "$only" = "  " ] || case $only in *" $1 "*) ;; *) return 0 ;; esac
    names="$names $1"
    echo "$2" > "$scratch/$1.harness"
    (
        copy="$scratch/$1"
        mkdir -p "$copy/fuzz" "$copy/bridge" "$copy/.lake/build"
        cd "$project"
        cp -R lakefile.toml lake-manifest.json lean-toolchain upstream "$copy/"
        cp -R fuzz/corpus "$copy/fuzz/"
        ln -s "$project/.lake/packages" "$copy/.lake/packages"
        # From bridge/ and Lake's build, what belongs to the lifted library; not the proofs.
        for path in bridge/Bzip2 bridge/fn/*/Lifted.lean bridge/fuzz/*.* bridge/fuzz/ffi \
                .lake/build/*/Bzip2/Bridge .lake/build/*/Bzip2/BridgeFfi* \
                .lake/build/*/*/Bzip2/Bridge .lake/build/*/*/Bzip2/BridgeFfi* \
                .lake/build/*/fn/*/Lifted.* .lake/build/*/*/fn/*/Lifted.*; do
            [ -e "$path" ] || continue
            mkdir -p "$copy/$(dirname "$path")"
            cp -Rp "$path" "$copy/$path"
        done
        python3 - "$copy/bridge/$3" "$4" "$5" <<'PY'
import sys
path, old, new = sys.argv[1:]
text = open(path).read()
if text.count(old) != 1:
    sys.exit(f"{path}: {old!r} is there {text.count(old)} times, not once")
open(path, "w").write(text.replace(old, new))
PY
        sh "$copy/bridge/fuzz/build.sh"
        touch "$copy/built"
    ) > "$scratch/$1.build.log" 2>&1 &
}

if [ "$only" = "  " ]; then
    for harness in decompress_lifted compress_lifted; do
        CORPUS="$scratch/$harness.corpus" "$fuzz/run.sh" "$harness" 60 \
            > "$scratch/$harness.log" 2>&1 &
        eval "pid_$harness=\$!"
    done
    for harness in decompress_lifted compress_lifted; do
        eval "pid=\$pid_$harness"
        if wait "$pid"; then
            echo "self-test: $harness: one minute, no disagreement," \
                "$(sed -n 's/^stat::number_of_executed_units: *//p' "$scratch/$harness.log") inputs"
        else
            echo "self-test: $harness: FAILED on the real code; the end of $scratch/$harness.log:"
            tail -n 25 "$scratch/$harness.log"
            failed=1
        fi
    done
fi

# In the semantics.
plant semantics-signed-comparison compress_lifted Bzip2/Bridge/Semantics.lean \
    'def sle (a b : Bits w) : Bits 1 := icmp BitVec.sle a b' \
    'def sle (a b : Bits w) : Bits 1 := icmp BitVec.ule a b'
plant semantics-zero-extension decompress_lifted Bzip2/Bridge/Semantics.lean \
    '⟨a.val.setWidth n &&&' '⟨a.val.signExtend n &&&'
# In lifted code.
plant lifted-shift-width compress_lifted fn/bsW/Lifted.lean \
    'let i9 ← lshr i8 (Bits.ofBitVec (24 : BitVec 32))' \
    'let i9 ← lshr i8 (Bits.ofBitVec (16 : BitVec 32))'
plant lifted-signed-comparison compress_lifted fn/fallbackSimpleSort/Lifted.lean \
    'let i13 := (Bits.sle arg4 x_01)' 'let i13 := (Bits.ule arg4 x_01)'
plant lifted-field-offset decompress_lifted fn/unRLE_obuf_to_output_FAST/Lifted.lean \
    'let i57 ← gep arg [3184]' 'let i57 ← gep arg [3176]'

wait
for name in $names; do
    harness=$(cat "$scratch/$name.harness")
    if [ ! -e "$scratch/$name/built" ]; then
        echo "self-test: $name: FAILED to build:"
        tail -n 15 "$scratch/$name.build.log"
        failed=1
        continue
    fi
    "$scratch/$name/bridge/fuzz/run.sh" "$harness" 120 > "$scratch/$name.log" 2>&1 &
    echo $! > "$scratch/$name.pid"
done
for name in $names; do
    [ -e "$scratch/$name.pid" ] || continue
    harness=$(cat "$scratch/$name.harness")
    # Only what the harness itself reports counts: not a timeout, a leak or a crash of Lean's.
    if ! wait "$(cat "$scratch/$name.pid")" && grep -aq '^BRIDGE-FUZZ: ' "$scratch/$name.log"; then
        echo "self-test: $name: caught by $harness:" \
            "$(grep -a -m1 '^BRIDGE-FUZZ: ' "$scratch/$name.log" | sed 's/^BRIDGE-FUZZ: //')"
    else
        echo "self-test: $name: MISSED by $harness; see $scratch/$name.log"
        failed=1
    fi
done

[ "$failed" = 0 ] && echo "self-test: ok" || { echo "self-test: FAILED"; exit 1; }

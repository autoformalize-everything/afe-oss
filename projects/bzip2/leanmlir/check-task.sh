#!/bin/sh
# check-task.sh FUNCTION: the leanmlir track's check of one function (trial/CONTRACT.md §5).
# Run in the image afe-bzip2-leanmlir:dev (it needs clang-19 to regenerate the import), from any
# directory. Prints each failure on a line starting with `check-task: FAIL`; exits 0 only if
# there is none. What it checks: tools/check_task.py's docstring. Logs: build/check/FUNCTION/.
exec python3 "$(dirname "$0")/tools/check_task.py" "$@"

#!/bin/sh
# The bridge's check of one function (trial/CONTRACT.md §5), in the image, from any directory:
#   bridge/check-task.sh BZ2_hbAssignCodes
# Every failure is printed on a line starting with `check-task: FAIL`; see
# bridge/tools/check_task.py for what is checked.
exec python3 "$(dirname "$0")/tools/check_task.py" "$@"

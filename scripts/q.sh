#!/bin/bash
# usage : q.sh Module...  (depuis Git Bash ; compile sans verrou, log dans $LOG)
dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -W)"
MSYS_NO_PATHCONV=1 NOLOCK=1 WSLENV=NOLOCK:ONLY ONLY="$*" wsl -d Ubuntu-24.04 --cd "$dir" -- bash -l ./build-impl.sh

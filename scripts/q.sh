#!/bin/bash
# usage : q.sh Module...  (compile sans verrou, log dans $LOG)
MSYS_NO_PATHCONV=1 NOLOCK=1 WSLENV=NOLOCK:ONLY ONLY="$*" wsl -d Ubuntu-24.04 -- bash -l /path/to/aizelin-auction/scripts/build-impl.sh

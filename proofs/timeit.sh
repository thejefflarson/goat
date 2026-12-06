#!/bin/sh
# Runs a command and prints "TIME <seconds> <last argument>" afterwards. The
# Makefile passes it to CoqMakefile as TIMECMD, so each coqc invocation reports
# the wall time of its .v file. Whole seconds: a file below one second is noise.
start=$(date +%s)
"$@"
status=$?
for last; do :; done
echo "TIME $(( $(date +%s) - start )) $last" >&2
exit $status

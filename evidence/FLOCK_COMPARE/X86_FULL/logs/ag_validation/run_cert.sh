#!/bin/bash
set -u
cd ~/agval/cert
echo "host: $(uname -a)"; echo "start: $(date -u +%FT%TZ)"
IMG=sagemath/sagemath:10.8@sha256:e2e4747b0e1ea8753a9cb5a399314a8b2c25fcefaf69ba85b22ee075829d09ea
/usr/bin/time -v docker run --rm --user 0:0 --volume "$PWD:/work" --workdir /work --env DOT_SAGE=/tmp/sage --entrypoint /bin/bash $IMG -euc "sage --version; echo == test_certificate; time sage -python F2_human_audit/test_certificate.py; echo rc_tests=\$?; echo == verify; time sage -python verify.py; echo rc_verify=\$?"
echo "docker rc=$?"; echo "end: $(date -u +%FT%TZ)"

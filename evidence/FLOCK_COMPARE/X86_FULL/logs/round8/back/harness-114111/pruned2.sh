#!/bin/bash
export ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18
exec /work/zx10-pruned/tree/target/challenge/examples/qe2e_p4 "$@"

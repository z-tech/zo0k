#!/bin/zsh
cd /private/tmp/flock_cmp
./run.sh 18 fast 5 out/s1a2_fast_base1.txt
STEP1_USEFUL=11264 ./run.sh 18 fast 5 out/s1a2_fast_u11264_1.txt
./run.sh 18 fast 5 out/s1a2_fast_base2.txt
STEP1_USEFUL=11264 ./run.sh 18 fast 5 out/s1a2_fast_u11264_2.txt
echo FINISHED > out/s1a2_done.txt

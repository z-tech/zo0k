#!/bin/bash
# push changed files of new/ (vs src/ with path rewrite) to server staging dir ~/zx11-back-in (mirrors src/)
S=/private/tmp/claude-502/s/145348163798/scratchpad; cd $S/zb/new
tar czf - . | $S/bx 'rm -rf ~/zx11-back-in && mkdir -p ~/zx11-back-in && tar xzf - -C ~/zx11-back-in'

#!/bin/bash
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
DEST="${1:-$HOME/sms}"
git clone https://github.com/markirch/sat-modulo-symmetries "$DEST"
cd "$DEST"
git checkout 0f53aae5aa053287bbf15adeee563fc29ce02bd9
python3 "$HERE/apply_patch.py" "$DEST" "$HERE"
./build-and-install.sh --build-only
echo "built $DEST/build/src/smsg; export SMS_DIR=$DEST SMS2_DIR=$DEST"

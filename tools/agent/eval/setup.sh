#!/bin/sh
# A tiny E1-style task for the agent skill and hooks (docs/agent-skill.md, "Measured").
# Usage: tools/agent/eval/setup.sh DIR   -> DIR/store with workspace ws/dev for the agent,
# and a concurrent landing by `bob` that the agent's landing will conflict with
# (both append to textkit/_core.py and edit the import line of textkit/__init__.py).
set -e
D=$1; [ -n "$D" ] || { echo "usage: $0 DIR"; exit 2; }
M=${MOCHI:-mochi}
mkdir -p "$D/store/src/textkit" "$D/store/src/tests"; cd "$D/store"
cat > src/textkit/__init__.py <<'EOF'
"""Small text helpers."""
from ._core import squash, words

__all__ = ["squash", "words"]
EOF
cat > src/textkit/_core.py <<'EOF'
import re


def words(text):
    """The words of text, split on whitespace."""
    return text.split()


def squash(text):
    """text with each run of whitespace replaced by one space."""
    return re.sub(r"\s+", " ", text).strip()
EOF
cat > src/tests/test_core.py <<'EOF'
import unittest

from textkit import squash, words


class TestCore(unittest.TestCase):
    def test_words(self):
        self.assertEqual(words(" a  b "), ["a", "b"])

    def test_squash(self):
        self.assertEqual(squash(" a \n b "), "a b")


if __name__ == "__main__":
    unittest.main()
EOF
: > src/tests/__init__.py
$M init >/dev/null; $M snapshot --agent setup --intent "textkit" src >/dev/null
$M workspace new dev --base 1 >/dev/null
$M workspace new bob --base 1 >/dev/null
# bob: titlecase, landed while dev works
cat >> ws/bob/textkit/_core.py <<'EOF'


def titlecase(text):
    """text with the first letter of each word upper-cased."""
    return " ".join(w[:1].upper() + w[1:] for w in text.split())
EOF
sed -i.b 's/from ._core import squash, words/from ._core import squash, titlecase, words/; s/__all__ = \["squash", "words"\]/__all__ = ["squash", "titlecase", "words"]/' ws/bob/textkit/__init__.py
rm ws/bob/textkit/__init__.py.b
$M land --agent bob --intent "Add titlecase" bob >/dev/null
$M workspace rm bob >/dev/null
echo "$D/store/ws/dev"

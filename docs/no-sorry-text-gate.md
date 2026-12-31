# The source-text gate

Land and resolve check every supplied Lean file before planning. Local and
served requests use `Mochi.Remote.TextGate.findingB` on the sampled input.
The check skips paths under `.lake`, `.mochi` and `lake-packages`.
An unchanged Lean file can block a landing.

The check rejects proof holes and prohibited tactics even in unreachable code.
A clean elaboration alone cannot catch them. Use
`python3 tools/no_sorry_text.py spec` to find them before submitting.
The command exits 0 for clean sources and 1 for a finding.

Project settings and the status cache cannot narrow or disable this check.
On refusal, fix the named file and submit again. The store's object and log
files stay unchanged. Checked publication still requires an authorized root
and evidence for the candidate.

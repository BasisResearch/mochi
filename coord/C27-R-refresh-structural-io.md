# Structural refresh execution

Owner: codex-s4p2. Base: 1764. Lead-authorized behavior repair.

The original `structural.py` reproducer has two clean-base failures. Main replaces
`structure` with `structure/child`: the victim's refresh throws EEXIST in mkdir.
In reverse it writes a file over the victim's directory and throws EISDIR.
`syncActs` emits changed-file parent creation/writes BEFORE obsolete removals.
Simply deleting the obstruction in mkdir would then let the late rmtree delete
the just-written child. Reordering removals would also discard uncommitted edits
or ignored/untracked directory children. The byte planner's flat-file action
semantics did not implement these hierarchical filesystem cases.

The refresh-only shell controller leaves the planner, actions, reference spec and
existing statements unchanged. It starts after the existing successful read-only
same-base preflight. For each ordinary path strictly inside this workspace:

* Making a directory first renames any obstructing leaf into fresh recovery.
* Writing a file first renames any obstructing directory, with ALL its children,
  into fresh recovery. This includes ignored/untracked files, modes and symlinks.
* A later removal cannot remove a produced directory or file, or its ancestor.
  A prefix set answers each removal in expected time proportional to path length,
  without scanning all prior outputs. `empty_index`/`remember_eq` prove it equals
  the reference `obsoleteRemoval` after every recorded output.
  A removal below a replaced ancestor is already done and never follows a link.
  An otherwise removed directory is recovered intact, rather than recursively lost.

Recovery is `.mochi/conflicts/workspace-structure-TIME[-N]/ORIGINAL_PATH`, with a
fresh root for EACH move, so neither prior recovery nor a second displacement at
the same path is overwritten. The command reports the exact recovery location on
stderr. lstat precedes traversal, and recovery's metadata/conflicts directories
must themselves be directories. Rename happens before replacement: failure to
make recovery leaves the obstructing source untouched; failure after rename still
leaves the original entry in recovery. This is not a transactional guarantee for
all possible filesystem errors in the entire action list.

The existing mode policy then retains own mode edits and bytes, restoring an
absent own file or saving it to mode recovery if its old path is now obstructed.
The new baseline modes file continues to describe main. The new C3-over-modes
statement remains a proposal; the other four metadata-role questions are unchanged.

`Mochi.Impl.Agent.RefreshStructure` contains the pure decisions actually used by
the shell and a hierarchical entry model, parametric in complete file/entry data.
`relative_safe` proves component scope/no traversal or metadata; `mustMove`'s
five classification lemmas cover both structural directions and compatible cases.
`prepare_compatible` preserves the original compatible action. `displaced_subtree`,
`displace_preserves`, `replacement_keeps_subtree` and `prepare_preserves` retain
complete entries in original/recovery; `erase_keeps_produced` prevents obsolete
removals erasing earlier outputs, and `erase_keeps_recovery` retains archives.
`fixture_file_directory` and `fixture_directory_file` prove both concrete fixture
shapes, including incoming-file survival and complete displaced-entry recovery.

The existing trusted shell supplies faithful lstat, exclusive workspace access
against concurrent external editors, atomic same-filesystem rename to the fresh
root, faithful writes/mode application and error propagation. The kernel proof
is about these modeled effects, not a proof of operating-system syscalls. There is
no new primitive, axiom, extern or trusted source file.

Final validation is on merged head **1780**. Own Main edits survived the
refresh, every other owned implementation/fixture file was byte-identical,
and the workspace base has no conflicts. Default/native builds and board check
pass. All **21** new lemmas use only `propext`, `Classical.choice`, `Quot.sound`
(or fewer); `no_sorry_text: 0`; TCB remains **94 entries / 124 files**, with no
new primitive or trusted file. The complete statement check compares against
1764: **11,085 existing theorems, 173 Spec definitions unchanged**,
`meaning_exact: true`.

Expanded `structural.py`: **33 passed, zero lost entries** across loaded local,
mapped local and private hot-daemon clients: 30 successful structural replacements
and three genuine tree-conflict refusals with user files and all five metadata
files unchanged. Success includes incoming bytes, original own bytes/modes either
at their path or in recovery, ignored directory children, symlink targets, repeated
refresh preserving prior recoveries, and unchanged external sentinels.
Mandatory suite: **21 passed, 1 known textgate failure, 0 failed**. The sole named
failure remains the pre-existing C27-R-textgate-scope; structural.py is a permanent
passing regression with no allowance.

Cold full Mochi clone, no daemon and a fresh footprint, against the previous
1764 binary: **64.97 s / 1.088 GiB → 98.78 s /
1.107 GiB peak**, counting the preflight child through GNU time. All **3,826**
workspace file bytes and kinds, the five metadata files, reply bytes and store
objects/log match exactly: **mismatches 0**. This normal-refresh comparison has no
structural obstruction; the structural fixture deliberately repairs the old IO
failure. Full receipts: `C27-R-refresh-structural-io-evidence.json`.

The isolation run before incoming head changes was **64.97 → 65.90 s**,
1.088 → 1.109 GiB, with zero mismatches. The merged run above had host load
46.9 versus the original baseline's 17.1;
its timing also includes incoming changes. These are not a paired attribution
of the merged timing to this structural controller. Its memory remains under
2 GiB; all source and binary hashes are in the receipts.

The expanded fixture also distinguishes a genuine tree conflict: adding a new
tracked child on a directory main removed remains a planner refusal. That exact
exit-3 tree-conflict reply must leave all user files and the five metadata files
unchanged. It is not allowed to pass with EEXIST/EISDIR or partial structural IO.

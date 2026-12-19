# Checking the proof

This project uses Lean 4.24.0 with mathlib v4.24.0. With Git and elan installed, run these commands in the project root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

The first command obtains cached mathlib artifacts. The project contains the Lean sources, a pinned toolchain and a dependency manifest. No precompiled project artifacts are required.

`Audit.lean` prints the statement, definitions and axiom dependencies. The expected axiom set for each of the three main theorems is `propext`, `Classical.choice`, and `Quot.sound`. The evaluations at the end illustrate a finite example. The proof does not depend on their output.

`Replay.lean` imports the library dependencies into a separate environment, then replays the project declarations in module order through the Lean kernel. Each module starts with a fresh elaborator table and the entire kernel environment of preceding modules. Compiler-generated unsafe recursion helpers lie outside the logical proof. The replay checks for project axioms, placeholders, and the three final results.

## Entry points

- [Completion](EFX/Completion.lean) gives the full existence theorem, its abbreviation `three_types`, and the special case `requested`.
- [TwoCases](EFX/TwoCases.lean) combines the final alternatives.
- [Beyond](EFX/Beyond.lean) reduces an arbitrary instance to the price event and the inventory tests.
- [Defs](EFX/Defs.lean) defines allocations, utility, completeness, and literal one-copy deletion.

# linger

Terminal sessions in Lean 4, judged by Lean Software Challenge (LSC) \cite{lsc}.

## Rules

1. Every guarantee is a Lean statement first: a theorem in `Challenge.lean` with its kill and its
   definitions in `CoreSpec`, its body `sorry`. Then the implementation and its proof. What a
   theorem assumes of the outside world is a world claim in `WorldSpec`, with a check that runs.
2. No prose: no claim, plan or rationale in a comment, docstring or Markdown file. A reference is an
   entry of `refs.bib`, cited with `\cite`.
3. `Challenge.lean`, the `CoreSpec` and `WorldSpec` modules, the Lake files and `lean-toolchain` are
   the user's. Never weaken a statement.
4. `Linger/Session/CoreSpec/Laws.lean` says what gives way to what.
5. Commit as `step N: <summary>`, N in `Linger/Session/CoreCode/Build.lean`. Never push, never
   rewrite pushed history.

## Commands

```sh
./lake build                 # the program, its proofs and LSC's statement step
./lake build Theorems Tests  # every proof and unit test
./lake lint                  # hygiene, gates, format
./lake test                  # everything, in the foreground
./lake exe grade <commit>    # a commit, as LSC judges it
```

`.github/workflows/ci.yml` pins `actionlint`, `lean-fmt` and `pre-commit`.

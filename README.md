# Epistemic Sabotage Modal Logic

We implement Sabotage Modal Logic with an additional Knowledge modality for the traveller.

The implementation is written in Lean 4 and contains two semantics.
The semantics are equivalent and this is proven in `EpistemicSabotage/Equivalence.lean`.

![Dependency graph](dependencies.svg)

## Model Checker

For both semantics we also provide an executable model checker.

To compile and run it for the first time use `lake exe sabokcheck`.
After that you can call the binary at `.lake/build/bin/sabokcheck` directly.

For example, the graph-based semantics is faster for `input-examples/large.txt`
which describes a line-graph of 20 nodes, does 3 deletions, and then checks
that traveller still has a path to node 9 but does not know this.

```
$ alias mytime='/usr/bin/time -f "%e seconds"'
$ mytime .lake/build/bin/sabokcheck --graph input-examples/large.txt
TRUE
FALSE
0.64 seconds
$ mytime .lake/build/bin/sabokcheck --history input-examples/large.txt
TRUE
FALSE
2.05 seconds
```
## Input Format

- TODO: change to only read in number of nodes, not names
  (Currently renaming a node from 20 to 10020 slows things down a lot!)

- TODO: explain input format here with example

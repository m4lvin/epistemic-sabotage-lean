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
Following is an example of input file for the model checker
```
NODES
1
2
3
4
5:p
6

LINKS
1->2
2->3
3->4
3->6
4->5
5->3
6->1
6->4

START
1

HISTORY
move 1 2
del 6 4
move 2 3

QUERY
~K~(<><>([]F & 1))
```
There are four sections to the input file: NODES, LINKS, START, HISTORY and QUERY. All these are case sensitive. Under the 'NODE' section one can list the node names. '5:p: is thwe way to signify propostion p is true in node named '5'. 'LINKS' contains the list of edges. 'START' states the node from which the formula start executing. 'HISTORY' section is optional. If given one must specify the history by specifying one actions per line. Lastly 'QUERY' has the formula to be tested. 

Syntax (recursive-descent, right-too-left for unary prefix operators):
- `T`          → `Form.top`
- `F`          → `⊥` (= `~ ⊤`)
- `~ φ`        → `Form.neg φ`
- `K φ`        → `Form.K φ`
- `<> φ`       → `Form.mov φ`
- `[] φ`       → `Form.movBox φ`
- `<D> φ`      → `Form.del φ`
- `[D] φ`      → `Form.delBox φ`
- `( φ & ψ )`  → `Form.conj φ ψ`
- `( φ | ψ )`  → disjunction (encoded via neg/conj)
- `( φ -> ψ )` → implication (encoded via neg/conj)
- alphanumeric token → `Form.atom token`

Atoms are single-character tokens (letters or digits) that are not reserved.
Reserved tokens: `T` (top), `F` (bottom), `K` (knowledge), `D` (used in `<D>`, `[D]`).
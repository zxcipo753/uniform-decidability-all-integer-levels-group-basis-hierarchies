# Covering, Separation, and Membership at All Integer Levels Over a Group Basis

Qian Peng and Peiwei Wu · December 29, 2026 · v1.0.2  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Concept DOI 10.5281/zenodo.25760405](https://doi.org/10.5281/zenodo.25760405) · [Read the paper](main.pdf) · [LaTeX source](main.tex) · [Python implementation](verify.py) · [Citation](CITATION.cff)

Given a quotient-closed Boolean algebra $\mathcal G$ of group languages, put
$B_0=\mathcal G$ and $B_n=\operatorname{Bool}(\operatorname{Pol}(B_{n-1}))$.
Theorem A gives a single algorithm taking a positive integer $n$ and finite
automata for $K,L_1,\ldots,L_d$. It asks whether a finite family of
$B_n$ languages covers $K$ with each member disjoint from at least one
$L_i$. A single obstacle gives separation. Taking the complement of $K$
as that obstacle gives membership.

The required procedure decides, for any auxiliary regular language $V$, whether
$1\in\eta(V)$ for every morphism into a finite group whose fibers
belong to $\mathcal G$. The search constructs its own trace automata,
so a list of kernel labels for the input recognizer alone does not
supply this procedure. The algorithm needs no group-size or grade bound.
Applications include all finite groups, finite $p$-groups, finite abelian
groups, modular length tests and explicitly presented finite group bases.

For **all finite solvable groups**, Theorem B shows that uniform covering,
uniform membership, first-level membership and the finite solvable
extension problem for partial injections are equivalent. The theorem
also identifies equivalent subgroup closure, density and neutral-element
problems. The unrestricted extension problem remains open here.

Our [companion paper on dot-depth and Straubing–Thérien](https://doi.org/10.5281/zenodo.25756217)
treats both hierarchies starting at level zero. Section 1 shows how a
finite transducer reduces covering for any supplied joint finite group
coordinate to Straubing–Thérien covering at the same level. Theorem A
also handles bases with no bound on the coordinates needed for a cover.
The usual dot-depth basis distinguishes the empty word and lies outside
the group hypothesis on a nonempty alphabet.

## Lean 4 verification

The companion proves all 22 numbered results. Theorem A assumes a correct
neutral test on every DFA over the alphabet. Its two searches terminate
without a supplied bound. Corollary 10.2 provides the tests for the five
families, including finite abelian groups. Theorem B proves eight reductions
among seven problems. It leaves unrestricted solvable decidability open.
The two undecidability proofs use program codes and pairwise coprime cyclic
moduli. Examples 1.1 and 11.2 and the implementation and experiments in
Section 13 are separate from the Lean proofs.

Place `GroupBasis-lean4-e2e-v102.tar.gz` beside `main.tex` and the other
release files. In a fresh directory, check the archived evidence with
Python 3 and its standard `lzma` module.

```sh
mkdir lean-bundle
tar -xzf GroupBasis-lean4-e2e-v102.tar.gz -C lean-bundle
(cd lean-bundle && python3 -I -B -W error check_scope.py ../main.tex)
```

The checker verifies the files, the two recorded runs, the statement
crosswalk and the compressed and expanded export. It accepts this release
and the original v1.0.1 manuscript. The bundle README explains how to
inspect the declarations and reproduce the kernel checks. Checking the
archived files alone does not rerun a proof kernel.

## Reproduce the checks

Run these commands in the directory containing the downloaded files,
before rebuilding the PDF. The checksums refer to the distributed bytes.
The verifier uses Python 3.8 or later and the standard library.

```sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 python3 -Bu -W error verify.py
```

The expected result is five matching checksums and 27 passing tests.
The tests compare the full-group kernel with weak conjugation on 51
transition systems and exercise 528 two-vertex signed graph and binary
group assignments. They also check explicit trace certificates through
level six, transfer and join conditions, small certificate enumeration,
finite grid identities, recursive signatures and finite prefixes of the
fixed-basis construction. The proposal tests cover one-shot iterators
and four independent insertion requirements — old-row neutrality,
branch splitting, the sandwich inclusion and label idempotence.

Section 13 explains the scope of these checks. The proofs of compactness,
well-quasi-ordering, enlargement and termination are in the paper.
The search can be impractical even for small inputs. No elementary
complexity bound is claimed.

## Try the unary example

Odd length is recognized by a length test modulo two. Over the basis of
finite 3-groups the supplied certificate witnesses a common class for
the odd and positive even labels at level five.

```python
from verify import Basis, member, parity_example

odd, mu, labels, proof = parity_example(5)
assert not member(Basis(1, "p", 3), 5, odd, proof)
assert member(Basis(1, "mod"), 5, odd)
```

A proposed certificate uses immutable data. Supply tuples for states,
rows, rule collections, individual rules, grades and permission lists.
Each set of permitted states must be a `frozenset`. The checker reads
rules twice, first for traces and then for neutral obligations. Direct
`check` raises `Invalid` on a one-shot collection. The public search
discards a rejected proposal and continues normally.

The public entry points are `coverable(basis, n, language, against, proposal=None)`
and `member(basis, n, language, proposal=None)`. Use a one-element list for `against`
to decide separation. A `DFA` takes a tuple of transition rows, a start
state and a frozen set of final states. States and input columns are
numbered from zero.

| Constructor | Meaning for an alphabet of size `a` |
| --- | --- |
| `Basis(a, "finite", table)` | A joint permutation action with one column per letter. The entire transformation is used. |
| `Basis(a, "mod")` | Length modulo arbitrary positive integers |
| `Basis(a, "p", p)` | All finite groups of order a power of the supplied prime |
| `Basis(a, "all")` | All finite groups |
| `KernelBasis(a, predicate)` | A user-supplied neutral-element decision procedure |

The callback receives an `NFA` with one start and one finish. In its
edge triples `(source, label, target)`, zero denotes an empty transition
and the letters are numbered from 1 through `a`. Section 10 gives the
abelian algorithm using integer lattices. The built-ins do not include
a dedicated all-abelian routine or an unrestricted solvable-group procedure.

## Build the manuscript

With the required packages cached, run
`tectonic --only-cached -Z deterministic-mode main.tex`. The source
includes the bibliography.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

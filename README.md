# Covering, Separation, and Membership at All Positive Integer Levels Over a Group Basis

Qian Peng and Peiwei Wu · December 29, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[LaTeX source](main.tex) · [Python implementation](verify.py) · [Citation](CITATION.cff) · [Proof archive](GroupBasis-lean4-source.tar.gz)

The [published preprint](https://doi.org/10.5281/zenodo.25770044) appeared as
*Covering, Separation, and Membership at All Integer Levels Over a Group Basis*.
The word *Positive* specifies the levels in Theorem A. The DOI identifies
the earlier text. This source package includes additional analytic
consequences and an abelian implementation.

Given a quotient-closed Boolean algebra $\mathcal G$ of group languages, put
$B_0=\mathcal G$ and $B_n=\operatorname{Bool}(\operatorname{Pol}(B_{n-1}))$.
Theorem A gives a single algorithm taking a positive integer $n$ and finite
automata for $K,L_1,\ldots,L_d$. It asks whether a finite family of
$B_n$ languages covers $K$ with each member disjoint from at least one
$L_i$. A single obstacle gives separation. Taking the complement of $K$
as that obstacle gives membership.

The required procedure decides, on every DFA over the given alphabet
with language $V$, whether
$1\in\eta(V)$ for every morphism into a finite group whose fibers
belong to $\mathcal G$. The search constructs its own trace automata,
so a list of kernel labels for the input recognizer alone does not
supply this procedure. Over a fixed unary alphabet even a program for
all positive integer levels of covering cannot uniformly recover this
test without a basis presentation. At the first positive half level,
failure to separate the empty word from $V$ gives the test directly.
The algorithm needs no group-size or grade bound.
Applications include all finite groups, finite $p$-groups, finite abelian
groups, modular length tests and explicitly presented finite group bases.

For **all finite solvable groups**, Theorem B shows that uniform covering,
uniform membership, first-level membership and the finite solvable
extension problem for partial injections are equivalent. The theorem
also identifies equivalent subgroup closure, density and neutral-element
problems. The unrestricted extension problem remains open here.

Our [companion paper on dot-depth and Straubing–Thérien](https://doi.org/10.5281/zenodo.25767332)
treats both hierarchies starting at level zero. Section 1 shows how a
finite transducer reduces covering for any supplied joint finite group
coordinate to Straubing–Thérien covering at the same level. Theorem A
also handles bases with no bound on the coordinates needed for a cover.
The usual dot-depth basis distinguishes the empty word and lies outside
the group hypothesis on a nonempty alphabet.

## Lean 4 verification

The companion proves the **22 numbered theorems, lemmas, propositions
and corollaries**. Theorem A assumes a correct neutral test on every
DFA over the given alphabet. Its two searches terminate without any
supplied bound. Corollary 10.2 provides the tests for all five families.
Theorem B gives eight effective reductions among seven problems.
It leaves unrestricted solvable decidability open.

The sharper stage bound in Section 5, the finite monoid and half-level
arguments and unary obstruction in Section 9.4, the binary and rank-two reductions in Section
11.4 and the prime-set characterization in Section 11.5 are proved on
paper. Examples 1.1 and 11.2, the Python implementation and experiments
in Section 13 are also outside the formal inventory.

The proof sources, both archived replay records and the compressed
export come from the published preprint. The statement locations,
source hashes and scope notes accompany the present TeX file. All
22 statement texts are unchanged. Inspect the extracted README and
SCOPE files for the correspondence and instructions for a fresh replay.

## Reproduction

The implementation uses Python 3.8 or later. The archive checker needs
Python 3.9 or later with the standard lzma module. From the source
directory, with a fresh extraction directory, run

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B -W error verify.py
mkdir lean-bundle
tar -xzf GroupBasis-lean4-source.tar.gz -C lean-bundle
(cd lean-bundle && python3 -I -B -W error check_scope.py ../main.tex)
```

The archive check compares files, statements, signature records and
the expanded export. A fresh kernel replay is a separate operation.
The finite tests compare kernels against independent finite computations
and exercise certificates, joins and transfer. In particular, reachability
modulo twelve is a comparison for a small collection of automata, with
no universal cutoff asserted. The exhaustive searches may be impractical
even for small inputs.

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
| `Basis(a, "abelian")` | All finite abelian groups, using integer lattices on component itineraries |
| `Basis(a, "all")` | All finite groups |
| `KernelBasis(a, predicate)` | A user-supplied neutral-element decision procedure |

The callback receives an `NFA` with one start and one finish. In its
edge triples `(source, label, target)`, zero denotes an empty transition
and the letters are numbered from 1 through `a`. The solvable case still requires an external
procedure. The finite-monoid enlargement and the prescribed-prime case
in the paper are mathematical consequences without dedicated Python
implementations.

## Build the manuscript

With the required packages cached, run
`tectonic --only-cached -Z deterministic-mode main.tex`. The source
includes the bibliography.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the framework and proof strategy, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

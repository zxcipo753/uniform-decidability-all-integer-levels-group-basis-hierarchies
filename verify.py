#!/usr/bin/env python3
"""Executable checks and a reference search for integer levels over group bases.

Python 3.8+, no dependencies. Run with python3 -B verify.py.
Finite grammar simulation, transfer, image construction, recursive signatures
and a sparse grid model are adapted from Qian Peng and Peiwei Wu's companion
to Uniform Decidability of All Integer Levels of the Dot-Depth and
Straubing-Therien Hierarchies. The regular row traces, group kernel algorithms,
neutral join checks and group examples here implement the group extension.
All tests are finite. No algorithm for the unrestricted solvable kernel is assumed.
"""
from dataclasses import dataclass, replace
from collections import deque, defaultdict
from functools import lru_cache
from itertools import count, product, permutations, repeat, combinations
from typing import Tuple, FrozenSet
from math import isqrt
import random
import unittest

@dataclass(frozen=True)
class Morphism:
    mul: Tuple[Tuple[int, ...], ...]
    unit: int
    letters: Tuple[int, ...]
    alph: Tuple[int, ...]   # bit masks of alphabets

    def validate(self):
        m = len(self.mul)
        ids = range(m)
        require(m and self.unit in ids and len(self.alph) == m, "bad monoid sizes")
        require(self.alph[self.unit] == 0, "bad alphabet at the identity")
        for a, x in enumerate(self.letters):
            require(x in ids and self.alph[x] == 1 << a, "bad letter image")
        for x, row in enumerate(self.mul):
            require(len(row) == m and all(y in ids for y in row), "bad table")
            require(row[self.unit] == x and self.mul[self.unit][x] == x, "bad unit")
            for y in ids:
                require(self.alph[row[y]] == self.alph[x] | self.alph[y],
                        "alphabet is not multiplicative")
        # Check associativity on generators on the right, plus generation.
        seen = {self.unit}
        agenda = [self.unit]
        while agenda:
            x = agenda.pop()
            for a in self.letters:
                y = self.mul[x][a]
                if y not in seen:
                    seen.add(y)
                    agenda.append(y)
        require(len(seen) == m, "input monoid must be the image")
        for x in ids:
            for y in ids:
                for a in self.letters:
                    require(self.mul[self.mul[x][y]][a] == self.mul[x][self.mul[y][a]],
                            "bad multiplication")

    def multiply(self, xs):
        value = self.unit
        for x in xs:
            value = self.mul[value][x]
        return value


@dataclass(frozen=True)
class Node:
    label: int
    grades: Tuple[int, ...]
    allow: Tuple[FrozenSet[int], ...]

    @property
    def sort(self):
        return len(self.allow) - len(self.grades)

    def at(self, level):
        return self.allow[level - 1]

    def padded(self):
        return (-1,) * self.sort + self.grades


@dataclass(frozen=True)
class Row:
    node: Node
    rules: tuple   # zero or more ("atom", c), ("promote", r), ("ins", r, i, Z)


@dataclass(frozen=True)
class Certificate:
    states: Tuple[Node, ...]
    rows: Tuple[Row, ...]
    query: int


class Invalid(ValueError):
    """A failed check of a finite proof object."""


def require(ok, message):
    if not ok:
        raise Invalid(message)


def maxima(a, b):
    return tuple(max(x, y) for x, y in zip(a, b))


def changed(a, b):
    """Largest grade index with a change. Zero means literal equality."""
    return max((i for i, (x, y) in enumerate(zip(a, b), 1) if x != y), default=0)


def safe_at(index, inmax, outmax, change):
    """Called after including all children of index >= index.

    The grade at 'index' occurs there only at the root. Larger raw grades
    have their subtree maxima in inmax and outmax.
    """
    if change <= index and outmax[index - 1] <= inmax[index - 1]:
        return True
    return outmax[index:][::-1] < inmax[index:][::-1]


class Transfers:
    """Exact inverse image under permitted branch transfer (Section 3).

    For each input tree with a fixed possible start state we collect
       (vector of grade maxima, set of (output state, output maxima, change)).
    Output options refer to that same input tree. Taking a union of options
    over different trees would not check universal inclusion.
    """

    def __init__(self, n, states):
        self.n, self.states = n, states
        self.data = [set() for _ in states]
        self.groups = [[] for _ in range(n + 1)]
        for q, a in enumerate(states):
            self.groups[a.sort].append(q)
        self.next_sort = n

    def leaf(self, s):
        a = self.states[s]
        original = a.padded()
        opts = []
        for t in self.groups[a.sort]:
            b = self.states[t]
            if a.label == b.label:
                y = b.padded()
                opts.append((t, y, changed(original, y)))
        return original, frozenset(opts)

    def append(self, parent, child, k):
        x, opts = parent
        y, children = child
        new = set()
        for t, om, cm in opts:
            allowed = self.states[t].at(k)
            for u, co, cc in children:
                if u in allowed:
                    new.add((t, maxima(om, co), max(cm, cc)))
        return maxima(x, y), frozenset(new)

    def initial_summaries(self, s):
        # Add arbitrary forests of strictly higher indices in descending
        # order. Apply the local comparison before processing a lower index.
        src = self.states[s]
        results = {self.leaf(s)}
        for k in range(self.n, src.sort, -1):
            children = {opt for u in src.at(k) for opt in self.data[u]}
            todo = list(results)
            while todo:
                val = todo.pop()
                for c in children:
                    nxt = self.append(val, c, k)
                    if nxt not in results:
                        results.add(nxt)
                        todo.append(nxt)
            results = {
                (x, frozenset((t, y, z) for t, y, z in options
                              if safe_at(k, x, y, z)))
                for x, options in results
            }
        return results

    def finish(self, j):
        while self.next_sort >= j:
            k = self.next_sort
            for s in self.groups[k]:
                self.data[s] = self.initial_summaries(s)
            # Least closure for edges at the same index. A subtree already
            # obeys the recursive test on all its local higher requests.
            while True:
                more = False
                for s in self.groups[k]:
                    for u in self.states[s].at(k):
                        old = self.data[s]
                        new = {self.append(p, c, k) for p in old for c in self.data[u]}
                        if not new <= old:
                            old.update(new)
                            more = True
                if not more:
                    break
            self.next_sort -= 1

    def includes(self, j, src, dst):
        self.finish(j)
        return all(any(t in dst for t, _, _ in opts)
                   for s in src for _, opts in self.data[s])


@dataclass(frozen=True)
class DFA:
    transitions: Tuple[Tuple[int, ...], ...]
    start: int
    final: FrozenSet[int]

    @classmethod
    def from_dict(cls, d):
        return cls(tuple(tuple(r) for r in d["transitions"]), d["start"], frozenset(d["final"]))

    def validate(self):
        q = len(self.transitions)
        require(q and self.start in range(q) and self.final <= set(range(q)), "bad DFA")
        k = len(self.transitions[0])
        for row in self.transitions:
            require(len(row) == k and all(x in range(q) for x in row), "bad transition")
        return k


def _compose(left, right):
    return (tuple(tuple(g[x] for x in f) for f, g in zip(left[0], right[0])),
            left[1] | right[1])


class _ActionRow:
    """One row of the action table, computed as entries are read."""
    def __init__(self, image, i):
        self.image, self.i = image, i

    def __len__(self):
        return len(self.image.actions)

    def __getitem__(self, j):
        return self.image.product(self.i, j)


class ActionImage:
    """A transformation monoid represented without a quadratic table.

    Every multiplication is simultaneous function composition and union
    of the masks. The constructor is used only for DFA input.
    """
    def __init__(self, actions, letters):
        self.actions = tuple(actions)
        self.index = {x: i for i, x in enumerate(self.actions)}
        self.unit = 0
        self.alph = tuple(x[1] for x in self.actions)
        self.letters = letters
        self.mul = tuple(_ActionRow(self, i) for i in range(len(actions)))

    def product(self, x, y):
        return self.index[_compose(self.actions[x], self.actions[y])]

    def multiply(self, xs):
        value = self.unit
        for x in xs:
            value = self.product(value, x)
        return value

    def validate(self):
        # Associativity and both identity laws hold for actions of these
        # dimensions. Closure under the generators and reachability imply
        # closure under every action.
        shapes = tuple(len(t) for t in self.actions[self.unit][0])
        require(self.actions[self.unit] == (tuple(tuple(range(n)) for n in shapes), 0),
                "bad identity action")
        require(self.alph == tuple(x[1] for x in self.actions)
                and len(self.index) == len(self.actions)
                and all(self.index[x] == i for i, x in enumerate(self.actions)),
                "bad action index")
        for k, i in enumerate(self.letters):
            maps, mask = self.actions[i]
            require(mask == 1 << k and len(maps) == len(shapes)
                    and all(len(f) == n and all(x in range(n) for x in f)
                            for f, n in zip(maps, shapes)), "bad generator action")
        todo = [self.unit]
        seen = {self.unit}
        for x in todo:
            for i in self.letters:
                y = self.product(x, i)
                if y not in seen:
                    todo.append(y)
                    seen.add(y)
        require(len(seen) == len(self.actions), "unreachable action")


def recognize(dfas, compressed=None):
    """Image monoid of the joint right action, including the letter-set mask.

    Returns the morphism and the accepting subset of labels for each DFA.
    """
    require(dfas, "need at least one automaton")
    k = dfas[0].validate()
    require(all(d.validate() == k for d in dfas), "alphabet sizes differ")
    identity = (tuple(tuple(range(len(d.transitions))) for d in dfas), 0)
    generators = [
        (tuple(tuple(row[a] for row in d.transitions) for d in dfas), 1 << a)
        for a in range(k)
    ]

    elements, index = [identity], {identity: 0}
    for x in elements:
        for a in generators:
            p = _compose(x, a)
            if p not in index:
                index[p] = len(elements)
                elements.append(p)
    letters = tuple(index[y] for y in generators)
    if compressed is None:
        compressed = len(elements) > 128
    if compressed:
        mu = ActionImage(elements, letters)
    else:
        mul = tuple(tuple(index[_compose(x, y)] for y in elements) for x in elements)
        mu = Morphism(mul, 0, letters, tuple(x[1] for x in elements))
    regions = tuple(frozenset(s for s, (maps, _) in enumerate(elements)
                              if maps[i][d.start] in d.final) for i, d in enumerate(dfas))
    return mu, regions



# Trace NFAs use 0 for epsilon, letters 1..a and free inverses -1..-a.
@dataclass(frozen=True)
class NFA:
    size: int
    start: int
    finish: int
    edges: tuple

    def trim(self):
        out, inc = defaultdict(set), defaultdict(set)
        for x, _, y in self.edges:
            out[x].add(y)
            inc[y].add(x)
        active = reach(out, [self.start]) & reach(inc, [self.finish])
        if not active:
            return NFA(2, 0, 1, ())
        ids = {v: i for i, v in enumerate(sorted(active))}
        return NFA(len(ids), ids[self.start], ids[self.finish],
                   tuple(sorted({(ids[x], a, ids[y]) for x, a, y in self.edges
                                 if x in active and y in active})))

    def nonempty(self):
        return bool(self.edges) or self.start == self.finish  # for trimmed NFAs


def reach(out, first):
    seen = set(first)
    queue = list(seen)
    for v in queue:
        for w in out[v]:
            if w not in seen:
                seen.add(w)
                queue.append(w)
    return seen


def one_word(word):
    return NFA(len(word)+1, 0, len(word), tuple((i, a, i+1) for i, a in enumerate(word)))


def finite_kernel(nfa, table):
    adj = defaultdict(list)
    for x, a, y in nfa.edges:
        adj[x].append((a, y))
    queue = [(nfa.start, 0)]
    seen = set(queue)
    for x, g in queue:
        if x == nfa.finish and not g:
            return True
        for a, y in adj[x]:
            dest = y, (g if a == 0 else table[g][a-1])
            if dest not in seen:
                seen.add(dest)
                queue.append(dest)
    return False


def mod_kernel(nfa):
    """Unary projection, including the length-zero singleton case."""
    eps, out = defaultdict(set), defaultdict(set)
    for x, a, y in nfa.edges:
        (out if a else eps)[x].add(y)
    current = frozenset(reach(eps, [nfa.start]))
    seen, accept = {}, []
    while current not in seen:
        seen[current] = len(accept)
        accept.append(nfa.finish in current)
        current = frozenset(reach(eps, (y for x in current for y in out[x])))
    first = seen[current]
    period = len(seen) - first
    return accept[0] or any(accept[t] and t % period == 0 for t in range(first, len(seen)))


def in_lattice(rows, target):
    """Membership in the integer row span by unimodular Euclidean steps."""
    def subtract(x, k, y):
        return tuple(u - k*v for u, v in zip(x, y))

    rows = list(rows)
    for j in range(len(target)):
        pivot = None
        rest = []
        for row in rows:
            if row[j] == 0:
                rest.append(row)
            elif pivot is None:
                pivot = row
            else:
                # Replace the pair by a gcd pivot and a row vanishing here.
                while row[j]:
                    pivot, row = row, subtract(pivot, pivot[j] // row[j], row)
                rest.append(row)
        if pivot is None:
            if target[j]:
                return False
        else:
            q, remainder = divmod(target[j], pivot[j])
            if remainder:
                return False
            target = subtract(target, q, pivot)
        rows = rest
    return True


def abelian_kernel(nfa, size):
    """Section 10: enumerate component itineraries and their lattice cosets."""
    nfa = nfa.trim()
    if not nfa.nonempty():
        return False
    zero = (0,) * size

    def plus(x, y, sign=1):
        return tuple(u + sign*v for u, v in zip(x, y))

    out, inc, edges = defaultdict(set), defaultdict(set), defaultdict(list)
    for x, a, y in nfa.edges:
        require(0 <= a <= size, "expected a positive automaton")
        out[x].add(y)
        inc[y].add(x)
        edges[x].append((tuple(int(a == i+1) for i in range(size)), y))

    # In each component choose one path from its anchor to every vertex.
    # An internal edge x -> y contributes path[x] + edge - path[y].
    path, anchor, loops, exits = {}, {}, defaultdict(set), defaultdict(list)
    for base in range(nfa.size):
        if base in anchor:
            continue
        part = reach(out, [base]) & reach(inc, [base])
        path[base] = zero
        queue = [base]
        for x in queue:
            anchor[x] = base
            for increment, y in edges[x]:
                step = plus(path[x], increment)
                if y not in part:
                    exits[base].append((step, y))
                elif y not in path:
                    path[y] = step
                    queue.append(y)
                else:
                    loops[base].add(plus(step, path[y], -1))
    # A path from entry to exit has offset path[exit] - path[entry].
    # Keep mutually exclusive itineraries separate, even at a common exit.
    stack = [(nfa.start, zero, frozenset())]
    while stack:
        entry, offset, rows = stack.pop()
        base = anchor[entry]
        shift = plus(offset, path[entry], -1)
        rows = rows.union(loops[base])
        if base == anchor[nfa.finish]:
            if in_lattice(rows, plus(shift, path[nfa.finish])):
                return True
        else:
            for step, dest in exits[base]:
                stack.append((dest, plus(shift, step), rows))
    return False


def abelian_table(size, modulus):
    """Right addition of each unit vector in (Z/modulus)^size, zero first."""
    require(modulus > 0, "invalid modulus")
    strides = tuple(modulus**j for j in range(size))
    return tuple(tuple(x + s if x//s % modulus + 1 < modulus
                       else x - (modulus-1)*s for s in strides)
                 for x in range(modulus**size))


def rank_mod_p(rows, cols, p):
    pivots = {}
    for row in rows:
        a = [x % p for x in row]
        for j in range(cols):
            if not a[j]:
                continue
            if j not in pivots:
                b = pow(a[j], -1, p)
                pivots[j] = [(x*b) % p for x in a]
                break
            a = [(x-a[j]*y) % p for x, y in zip(a, pivots[j])]
    return len(pivots)


def partitions(n):
    """Restricted-growth strings for all set partitions."""
    if not n:
        yield ()
        return
    a = [0] * n
    while True:
        yield tuple(a)
        for i in range(n-1, 0, -1):
            if a[i] < 1 + max(a[:i]):
                a[i] += 1
                a[i+1:] = [0] * (n-i-1)
                break
        else:
            return


def fold_graph(n, edges):
    """Inverse folding including epsilon identifications. Vertex 0 is the base."""
    parent = list(range(n))
    def root(x):
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    def merge(x, y):
        x, y = root(x), root(y)
        if x == y:
            return False
        parent[max(x, y)] = min(x, y)
        return True
    signed = set()
    for x, a, y in edges:
        if a:
            signed.update(((x, a, y), (y, -a, x)))
        else:
            merge(x, y)
    while True:
        changes = False
        dest = {}
        for x, a, y in signed:
            key = root(x), a
            if key in dest:
                changes |= merge(dest[key], y)
            else:
                dest[key] = y
        if not changes:
            ids = {x: i for i, x in enumerate(sorted({root(y) for y in range(n)}))}
            return len(ids), {(ids[root(x)], a): ids[root(y)] for x, a, y in signed}


def invword(word):
    return tuple(-a for a in reversed(word))


def cycles(n, graph):
    """Spanning-tree loop words and coordinates of oriented non-tree edges."""
    adj = defaultdict(list)
    for (x, a), y in sorted(graph.items()):
        adj[x].append((a, y))
    paths, tree, todo = {0: ()}, set(), [0]
    for x in todo:
        for a, y in adj[x]:
            if y not in paths:
                paths[y] = paths[x] + (a,)
                tree.update(((x, a), (y, -a)))
                todo.append(y)
    require(len(paths) == n, "disconnected component")
    words, coordinates = [], {}
    for (x, a), y in sorted(graph.items()):
        if a > 0 and (x, a) not in tree:
            i = len(words)
            words.append(paths[x] + (a,) + invword(paths[y]))
            coordinates[x, a] = i, 1
            coordinates[y, -a] = i, -1
    return words, coordinates


def p_closure_loops(n, edges, p):
    """All passing overgroups lie inside the closure, and one is the closure."""
    n, graph = fold_graph(n, edges)
    original, _ = cycles(n, graph)
    answer = set()
    for part in partitions(n):
        quotient = {}
        for (x, a), y in graph.items():
            if quotient.setdefault((part[x], a), part[y]) != part[y]:
                break
        else:
            basis, coords = cycles(max(part)+1, quotient)
            if len(basis) > len(original):
                continue
            rows = []
            for w in original:
                x, row = 0, [0] * len(basis)
                for a in w:
                    if (x, a) in coords:
                        index, sign = coords[x, a]
                        row[index] += sign
                    x = quotient[x, a]
                require(x == 0, "lost an original loop")
                rows.append(row)
            if rank_mod_p(rows, len(basis), p) == len(basis):
                answer.update(basis)
    return sorted(answer)


def free_identity(nfa):
    """Empty paths under free reduction via a work list of cancellation pairs."""
    prev, nxt = defaultdict(list), defaultdict(list)
    after, before = defaultdict(set), defaultdict(set)
    pending = deque()
    def add(x, y):
        if y not in after[x]:
            after[x].add(y)
            before[y].add(x)
            pending.append((x, y))
    for x in range(nfa.size):
        add(x, x)
    for x, a, y in nfa.edges:
        if a == 0:
            add(x, y)
        else:
            prev[y].append((x, a))
            nxt[x].append((a, y))
    while pending:
        x, y = pending.popleft()
        if (x, y) == (nfa.start, nfa.finish):
            return True
        for u in tuple(before[x]):
            add(u, y)
        for v in tuple(after[y]):
            add(x, v)
        for u, a in prev[x]:
            for b, v in nxt[y]:
                if a == -b:
                    add(u, v)
    return False


def group_kernel(nfa, p=None):
    """Section 10 for all groups or all p-groups.

    In each SCC add inverse internal edges. This has the same image in
    every finite group: return paths and powers of loops simulate inverses.
    For p-groups add bases of the p-closures at an anchor of each SCC.
    Changing the entry vertex conjugates the loop subgroup by a path.
    Thus each fixed component itinerary spells a product of closed subgroups
    with constants in the free group. Apply free cancellation.
    """
    nfa = nfa.trim()
    out, inc = defaultdict(set), defaultdict(set)
    for x, _, y in nfa.edges:
        out[x].add(y)
        inc[y].add(x)
    remaining = set(range(nfa.size))
    edges, total = set(nfa.edges), nfa.size
    while remaining:
        base = min(remaining)
        part = reach(out, [base]) & reach(inc, [base])
        remaining -= part
        ids = {v: i for i, v in enumerate(sorted(part))}
        internal = []
        for x, a, y in nfa.edges:
            if x in part and y in part:
                internal.append((ids[x], a, ids[y]))
                edges.add((y, -a, x))
        if p is not None and internal:
            for word in p_closure_loops(len(part), internal, p):
                x = base
                for j, a in enumerate(word):
                    if j+1 == len(word):
                        y = base
                    else:
                        y = total
                        total += 1
                    edges.update(((x, a, y), (y, -a, x)))
                    x = y
    return free_identity(NFA(total, nfa.start, nfa.finish, tuple(edges)))


def cyclic(k, *images):
    require(k >= 1, "invalid modulus")
    return tuple(tuple((x+a) % k for a in images) for x in range(k))


def power_of_p(k, p):
    while k > 1 and k % p == 0:
        k //= p
    return k == 1


def action_table(perms, degree):
    """Cayley automaton of a permutation group. Letter indices start at 0."""
    values = [tuple(range(degree))]
    ids, table = {values[0]: 0}, []
    for g in values:
        row = []
        for a in perms:
            h = tuple(a[x] for x in g)
            if h not in ids:
                ids[h] = len(values)
                values.append(h)
            row.append(ids[h])
        table.append(tuple(row))
    return tuple(table)


class Basis:
    """An explicit action, MOD, all abelian groups, all groups or all p-groups.

    User-supplied effective bases can provide the same kernel and coordinates
    methods. Each coordinate uses a transition table with identity state 0.
    """
    def __init__(self, size, kind, arg=None):
        require(isinstance(size, int) and size >= 0, "alphabet size")
        self.size, self.kind, self.arg = size, kind, arg
        if kind == "finite":
            require(arg and all(len(row) == size for row in arg), "bad action shape")
            require(all(sorted(col) == list(range(len(arg))) for col in zip(*arg)),
                    "each letter must act by a permutation")
            # Use the whole generated permutation group, even for a nonregular action.
            self.arg = action_table(tuple(zip(*arg)), len(arg))
        elif kind == "p":
            require(type(arg) is int and arg >= 2 and
                    all(arg % j for j in range(2, 1 + isqrt(arg))), "expected a prime")
        else:
            require(kind in ("mod", "all", "abelian"), "unsupported group basis")

    def kernel(self, nfa):
        if self.kind == "finite":
            return finite_kernel(nfa, self.arg)
        if self.kind == "mod":
            return mod_kernel(nfa)
        if self.kind == "abelian":
            return abelian_kernel(nfa, self.size)
        return group_kernel(nfa, self.arg if self.kind == "p" else None)

    def coordinates(self):
        if self.kind == "finite":
            yield from repeat(self.arg)
        elif self.kind == "abelian":
            for d in count(1):
                yield abelian_table(self.size, d)
        elif self.kind == "mod":
            for r in count(1):
                yield cyclic(r, *([1]*self.size))
        else:
            for d in count(1):
                for perms in product(permutations(range(d)), repeat=self.size):
                    table = action_table(perms, d)
                    if self.kind == "all" or power_of_p(len(table), self.arg):
                        yield table



class KernelBasis:
    """The single-oracle interface of Section 1. The predicate takes an NFA."""
    def __init__(self, size, predicate):
        require(type(size) is int and size >= 0 and callable(predicate), "invalid kernel")
        self.size, self.kernel = size, predicate

    def has_coordinate(self, table):
        # The final state is fresh. Reach it from any nonidentity element.
        target = len(table)
        edges = [(x, a+1, y) for x, row in enumerate(table) for a, y in enumerate(row)]
        edges.extend((x, 0, target) for x in range(1, target))
        return not self.kernel(NFA(target+1, 0, target, tuple(edges)))

    def coordinates(self):
        for table in Basis(self.size, "all").coordinates():
            if self.has_coordinate(table):
                yield table


class Checker:
    """Raises Invalid on a rejected certificate. No guessed semantic data."""

    def __init__(self, morphism, basis, level, cert):
        self.mu, self.basis, self.n = morphism, basis, level
        # Tags and neutral obligations are checked in separate passes.
        # Reject one-shot collections before either pass can consume them.
        require(type(cert) is Certificate, "expected a certificate")
        require(type(cert.states) is tuple, "states must be a tuple")
        require(type(cert.rows) is tuple, "rows must be a tuple")
        for row in cert.rows:
            require(type(row) is Row, "expected a row")
            require(type(row.rules) is tuple, "rules must be a tuple")
        # A permission can refer forward to a state whose sort we need now.
        for s in cert.states:
            require(type(s) is Node and type(s.grades) is tuple and type(s.allow) is tuple,
                    "expected a state with tuple permissions and grades")
        self.states, self.rows = list(cert.states), cert.rows
        self.query = cert.query
        require(basis.size == len(self.mu.letters) and level > 0, "bad hierarchy")
        for s in self.states:
            self._node(s, False)
        for row in self.rows:
            self._node(row.node, True)
        self.transfer = Transfers(level, cert.states)
        self.inclusion_cache = {}
        self.stats = {"simulations": 0, "transfers": 0, "joins": 0}

    def _language(self, states, j):
        require(type(states) is frozenset, "expected a finite state set")
        for q in states:
            require(type(q) is int and 0 <= q < len(self.states)
                    and self.states[q].sort == j, "bad state sort")

    def _node(self, a, root):
        require(type(a) is Node and type(a.allow) is tuple and type(a.grades) is tuple,
                "expected a node with tuple permissions and grades")
        require(len(a.allow) == self.n and 0 <= a.sort <= self.n
                and (a.sort == 0) == root, "malformed node")
        require(type(a.label) is int and 0 <= a.label < len(self.mu.mul),
                "invalid monoid label")
        require(all(type(x) is int and x >= 0 for x in a.grades), "invalid grade")
        for j in range(1, self.n + 1):
            require(j >= a.sort or not a.at(j), "decreasing edge")
            self._language(a.at(j), j)

    def products(self, pools):
        for ids in product(*pools):
            if all(self.states[x].grades == self.states[ids[0]].grades for x in ids[1:]):
                yield ids

    def includes(self, src, *dst):
        """L(src) subset of a synchronized product of target languages.

        For a fixed source state all its permitted children can coexist.
        Hence a finite union of alternatives covers it iff one alternative
        simulates it. If each failed, combine one witnessing child per
        alternative at that root. The same argument applies recursively.
        """
        if not src or len(dst) == 1 and src <= dst[0]:
            return True
        key = src, dst
        if key not in self.inclusion_cache:
            self.inclusion_cache[key] = self._simulate(src, dst)
        return self.inclusion_cache[key]

    def _simulate(self, src, dst):
        self.stats["simulations"] += 1
        pending, conditions = [], {}

        def alternatives(s, pools):
            a = self.states[s]
            options = set()
            for ids in self.products(pools):
                if self.states[ids[0]].grades != a.grades:
                    continue
                if self.mu.multiply(self.states[t].label for t in ids) != a.label:
                    continue
                pair = s, ids
                options.add(pair)
                if pair not in conditions:
                    conditions[pair] = []
                    pending.append(pair)
            return options

        initial = [alternatives(s, dst) for s in src]
        if not all(initial):
            return False
        while pending:
            pair = pending.pop()
            s, ids = pair
            a = self.states[s]
            for j in range(a.sort, self.n + 1):
                for u in a.at(j):
                    pools = tuple(self.states[t].at(j) for t in ids)
                    conditions[pair].append(alternatives(u, pools))
        live = set(conditions)
        while True:
            new = {p for p in live if all(not opts.isdisjoint(live)
                                          for opts in conditions[p])}
            if new == live:
                return all(not opts.isdisjoint(live) for opts in initial)
            live = new

    def transferred(self, j, src, dst):
        if self.includes(src, dst):
            return True
        self.stats["transfers"] += 1
        return self.transfer.includes(j, src, dst)

    def fits(self, src, dst, start):
        return all(self.includes(src.at(k), dst.at(k))
                   for k in range(start, self.n + 1))

    def joint(self, d, old, i):
        """One successful pair serves all forests of these fixed input roots.

        Otherwise for each possible pair take a child violating one of its
        conditions and request all of them together at their respective
        roots. Transfers are independent on the moved branches.
        """
        for irow in sorted(self.neutral):
            b = self.rows[irow].node
            if b.label != d.label or b.grades[i:] != d.grades or not self.fits(d, b, i):
                continue
            if i == 1:
                return True
            for widx in b.at(i - 1):
                self.stats["joins"] += 1
                w = self.states[widx]
                if w.label != old.label or w.grades != old.grades[i - 1:]:
                    continue
                if not self.fits(old, w, i - 1):
                    continue
                if all(self.transferred(j, old.at(j), b.at(j)) for j in range(1, i - 1)):
                    return True
        return False

    def constant(self, starts, m):
        todo = list(starts)
        visited = set(starts)
        while todo:
            q = self.states[todo.pop()]
            if q.label != m:
                return False
            for group in q.allow:
                for t in group - visited:
                    visited.add(t)
                    todo.append(t)
        return True

    def all_paths(self, initial, labels):
        """Universality on paths over the required set, by subset construction."""
        labels = tuple(labels)
        seen = {initial}
        todo = [initial]
        while todo:
            qs = todo.pop()
            for a in labels:
                choices = [self.states[q] for q in qs if self.states[q].label == a]
                if not choices:
                    return False
                more = frozenset(t for c in choices for t in c.at(self.n))
                if more not in seen:
                    seen.add(more)
                    todo.append(more)
        return True


    def tags(self, pos):
        row = self.rows[pos]
        a = row.node
        for rule in row.rules:
            require(type(rule) is tuple and len(rule) >= 2 and type(rule[0]) is str,
                    "malformed justification")
            op, k = rule[:2]
            if op == "atom":
                require(len(rule) == 2 and type(k) is int and -1 <= k < self.basis.size,
                        "bad atom")
                require(a.label == (self.mu.unit if k == -1 else self.mu.letters[k]),
                        "wrong atom label")
                require(all(self.constant(a.at(j), a.label) for j in range(2, self.n+1)),
                        "nonconstant higher atom branch")
                yield k+1
                continue
            require(type(k) is int and 0 <= k < len(self.rows), "missing premise")
            old = self.rows[k].node
            require(old.grades[::-1] < a.grades[::-1] and old.label == a.label,
                    "premise must have a strictly earlier grade vector and the same label")
            if op == "promote":
                require(len(rule) == 2 and self.fits(a, old, 1), "bad promotion")
                yield self.traces[k]
            elif op == "ins" and len(rule) == 4:
                i, z = rule[2:]
                require(type(i) is int and 1 <= i <= self.n, "bad insertion index")
                self._language(z, i)
                m = a.label
                require(self.mu.mul[m][m] == m and a.grades[i:] == old.grades[i:]
                        and a.grades[i-1] > old.grades[i-1], "bad insertion data")
                for j in range(1, self.n+1):
                    l = old.at(j)
                    require(self.includes(l, l, l), "cannot split old branches")
                    if i == j:
                        require(self.includes(a.at(j), l, z, l), "bad sandwich")
                    else:
                        require(self.includes(a.at(j), l), "cannot inherit branch")
                yield 0
            else:
                raise Invalid("unknown rule")

    def trace_languages(self):
        slices = defaultdict(list)
        for pos, row in enumerate(self.rows):
            slices[row.node.grades[::-1]].append(pos)
        self.traces = {}
        for v in sorted(slices):
            ids = slices[v]
            m = len(ids)
            start, size = m, m+1
            edges = []
            def link(x, tag, y):
                nonlocal size
                if isinstance(tag, int):
                    edges.append((x, tag, y))
                else:
                    # Each occurrence gets a fresh copy, with its own return edge.
                    edges.extend(((x, 0, size+tag.start), (size+tag.finish, 0, y)))
                    edges.extend((size+u, a, size+w) for u, a, w in tag.edges)
                    size += tag.size

            bucket = defaultdict(list)
            for i, x in enumerate(ids):
                bucket[self.rows[x].node.label].append(i)
            for j, b in enumerate(ids):
                bnode = self.rows[b].node
                for tag in self.tags(b):
                    link(start, tag, j)
                    for i, x in enumerate(ids):
                        left = self.rows[x].node
                        for k in bucket[self.mu.mul[left.label][bnode.label]]:
                            dest = self.rows[ids[k]].node
                            if all(self.includes(dest.at(h), left.at(h), bnode.at(h))
                                   for h in range(1, self.n+1)):
                                link(i, tag, k)
            for i, x in enumerate(ids):
                self.traces[x] = NFA(size, start, i, tuple(edges)).trim()

    def check(self, labels):
        labels = _freeze_labels(self.mu, labels)
        require(type(self.query) is int and 0 <= self.query < len(self.rows), "no query")
        require(self.all_paths(self.rows[self.query].node.at(self.n), labels),
                "missing path")
        self.trace_languages()
        require(self.traces[self.query].nonempty(), "unreachable query")
        self.neutral = {x for x, nfa in self.traces.items() if self.basis.kernel(nfa)}
        originals = tuple(self.states)
        # Add neutral row roots stripped of h_1 as new states of sort 1.
        starts = set()
        for x in sorted(self.neutral):
            b = self.rows[x].node
            starts.add(len(self.states))
            self.states.append(replace(b, grades=b.grades[1:]))
        u = frozenset(starts)
        constants = {}
        def constant_copy(label):
            # Every source shape/grade pattern can use its own constant copy.
            # Using just these patterns is exact for the middle factor in (4).
            if label not in constants:
                delta = len(self.states)
                constants[label] = frozenset(delta+i for i, b in enumerate(originals)
                                             if b.sort == 1)
                for b in originals:
                    children = tuple(frozenset(delta+x for x in group) for group in b.allow)
                    self.states.append(Node(label, b.grades, children))
            return constants[label]

        for row in self.rows:
            for op, k, *more in row.rules:
                if op == "atom":
                    a = row.node
                    if k == -1:
                        require(self.includes(a.at(1), u), "empty atom needs neutral branches")
                    else:
                        require(self.includes(a.at(1), u, constant_copy(a.label), u),
                                "letter needs two neutral flanks")
                elif op == "ins":
                    require(k in self.neutral, "old row lacks group identity")
                    i, z = more
                    if i == 1:
                        require(self.includes(z, u), "middle lacks neutral support")
                    else:
                        for q in z:
                            require(self.joint(self.states[q], self.rows[k].node, i),
                                    "no simultaneous neutral join")
        return True


def check(mu, basis, n, cert, labels):
    mu.validate()
    return Checker(mu, basis, n, cert).check(labels)



class Tests:
    """Interned signatures of all marked products with at most r markers
    per level, starting with the base. Signatures at positive levels consist
    of sets of tuples of lower state IDs alternating with marker indices.
    """
    def __init__(self, basis, n, r):
        require(basis and n >= 0 and r >= 0, "bad bounds")
        self.basis, self.n, self.r = basis, n, r
        initial = (frozenset({(0,)}),) + (frozenset(),) * r
        self.pool = [None] + [[initial] for _ in range(n)]
        self.ids = [None] + [{initial: 0} for _ in range(n)]
        self.delta = [{} for _ in range(n + 1)]

    def read(self, state, letter):
        # Dependency stack avoids recursion in the input level.
        stack = [(self.n, state)]
        while stack:
            i, q = stack[-1]
            key = q, letter
            if key in self.delta[i]:
                stack.pop()
                continue
            if i == 0:
                self.delta[0][key] = self.basis[q][letter]
                stack.pop()
                continue
            old = self.pool[i][q]
            lower = self.delta[i - 1]
            missing = {t[-1] for group in old for t in group if (t[-1], letter) not in lower}
            if missing:
                stack.extend((i - 1, m) for m in missing)
                continue
            new = []
            for ell, group in enumerate(old):
                endings = {t[:-1] + (lower[t[-1], letter],) for t in group}
                if ell:
                    endings.update(t + (letter, 0) for t in old[ell - 1])
                new.append(frozenset(endings))
            signature = tuple(new)
            if signature not in self.ids[i]:
                self.ids[i][signature] = len(self.pool[i])
                self.pool[i].append(signature)
            self.delta[i][key] = self.ids[i][signature]
            stack.pop()
        return self.delta[self.n][state, letter]

    def state(self, word):
        q = 0
        for a in word:
            q = self.read(q, a)
        return q


def _freeze_labels(mu, labels):
    """Materialize and validate a nonempty target set of in-range labels."""
    if isinstance(labels, (str, bytes)):
        raise TypeError("labels must be an iterable of integer monoid elements")
    frozen = frozenset(labels)
    if not frozen:
        raise ValueError("labels must be nonempty")
    size = len(mu.mul)
    for m in frozen:
        if isinstance(m, bool) or not isinstance(m, int) or m < 0 or m >= size:
            raise ValueError("label out of range: {!r}".format(m))
    return frozen


def finite_steps(mu, basis, n, r, labels):
    """Yield work units, then return True iff this rank has no common cell."""
    target = _freeze_labels(mu, labels)
    tests = Tests(basis, n, r)
    start = mu.unit, 0
    todo, seen = deque([start]), {start}
    contents = {}
    while todo:
        m, q = todo.popleft()
        if m in target:
            cell = contents.setdefault(q, set())
            cell.add(m)
            if target <= cell:
                return False
        for a, u in enumerate(mu.letters):
            nxt = mu.mul[m][u], tests.read(q, a)
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
        yield None
    return True


def separated(mu, basis, n, r, labels):
    """An obstruction at rank r. Failure to find one here is inconclusive."""
    target = _freeze_labels(mu, labels)
    gen = finite_steps(mu, basis, n, r, target)
    while True:
        try:
            next(gen)
        except StopIteration as answer:
            return answer.value


def _choices(ids, bits):
    return frozenset(x for i, x in enumerate(ids) if (bits >> i) & 1)


class GridCodes:
    """Mixed-radix bijection for a fixed list of grammar sorts and dimensions.

    This is an encoding of Section 3 certificates, independent of the
    semantic grids used in the existence proof.
    """

    def __init__(self, mu, n, sorts, rows, grade):
        self.mu, self.n, self.sorts, self.rows, self.grade = mu, n, sorts, rows, grade
        self.pools = [tuple(i for i, s in enumerate(sorts) if s == j)
                      for j in range(n + 1)]
        self.sizes = [1 << len(pool) for pool in self.pools]
        self.node_counts = [len(mu.mul) * (grade + 1) ** (n - j)
                            * (1 << sum(len(p) for p in self.pools[j:]))
                            for j in range(n + 1)]
        rules = [("atom", i) for i in range(-1, len(mu.letters))]
        for x in range(rows):
            rules.append(("promote", x))
            for j in range(1, n+1):
                for mask in range(self.sizes[j]):
                    rules.append(("ins", x, j, _choices(self.pools[j], mask)))
        self.rules = tuple(rules)
        self.rule_counts = [1 << len(rules)] * rows
        self.count = rows
        for s in sorts:
            self.count *= self.node_counts[s]
        for r in self.rule_counts:
            self.count *= self.node_counts[0] * r

    def node(self, s, code):
        code, label = divmod(code, len(self.mu.mul))
        h = []
        for _ in range(self.n - s):
            code, t = divmod(code, self.grade + 1)
            h.append(t)
        allow = []
        for k in range(1, self.n + 1):
            if k < s:
                allow.append(frozenset())
            else:
                code, bits = divmod(code, self.sizes[k])
                allow.append(_choices(self.pools[k], bits))
        return Node(label, tuple(h), tuple(allow))

    def rule(self, pos, bits):
        return tuple(r for i, r in enumerate(self.rules) if (bits >> i) & 1)

    def decode(self, code):
        if not 0 <= code < self.count:
            raise ValueError("out of range certificate code")
        code, query = divmod(code, self.rows)
        states, rows = [], []
        for j in self.sorts:
            code, x = divmod(code, self.node_counts[j])
            states.append(self.node(j, x))
        for i, r in enumerate(self.rule_counts):
            code, x = divmod(code, self.node_counts[0])
            code, y = divmod(code, r)
            rows.append(Row(self.node(0, x), self.rule(i, y)))
        return Certificate(tuple(states), tuple(rows), query)


def certificates(mu, n):
    """Exhaust all finite proof objects, in finite batches of increasing size."""
    for bound in count(2):
        for s in range(1, bound):
            for r in range(1, bound - s + 1):
                g = bound - s - r
                for sorts in product(range(1, n + 1), repeat=s):
                    if n not in sorts:    # the query requires a nonempty path
                        continue
                    codes = GridCodes(mu, n, sorts, r, g)
                    for number in range(codes.count):
                        yield codes.decode(number)



# Independent sparse model of nested carriers for finite tests

# Shapes are tuples of parents with the first entry -1. Different orders
# of incomparable siblings are harmless, since comparison uses weak maps.
@lru_cache(None)
def shapes(width):
    return tuple((-1,) + tail for n in range(1, width + 1)
                 for tail in product(*(range(i) for i in range(1, n))))


@lru_cache(None)
def maps(src, dst):
    ancestors = []
    for v, parent in enumerate(dst):
        ancestors.append({v} | (ancestors[parent] if parent >= 0 else set()))
    return tuple(f for f in product(range(len(dst)), repeat=len(src))
                 if all(f[src[i]] in ancestors[f[i]] for i in range(1, len(src))))


# Colors here are (label, all grades, tuple of generator families).
# A template is (shape, tuple of frozensets of colors).
@lru_cache(None)
def le_color(a, b):
    return a[:2] == b[:2] and all(le_down(x, y) for x, y in zip(a[2], b[2]))


@lru_cache(None)
def le_template(a, b):
    return any(all(all(any(le_color(x, y) for y in b[1][f[i]])
                       for x in profile) for i, profile in enumerate(a[1]))
               for f in maps(a[0], b[0]))


@lru_cache(None)
def le_down(a, b):
    return all(any(le_template(x, y) for y in b) for x in a)


def antichain(items, le):
    ans = []
    for x in items:
        if not any(le(x, y) for y in ans):
            ans = [y for y in ans if not le(y, x)] + [x]
    return frozenset(ans)


class Model:
    def __init__(self, widths, caps):
        self.widths = widths
        self.caps = caps
        self.n = len(widths)

    def allowed(self, color):
        return all(grade <= cap for grade, cap in
                   zip(color[1], self.caps[self.n - len(color[1]):]))

    @lru_cache(None)
    def times(self, a, b):
        if a[1] != b[1]:
            return None
        # Product in a two-element left zero semigroup with adjoined unit 0.
        m = a[0] or b[0]
        start = self.n - len(a[1])
        data = tuple(self.multiply(k, x, y)
                     for k, (x, y) in enumerate(zip(a[2], b[2]), start))
        return m, a[1], data

    @lru_cache(None)
    def multiply(self, k, left, right):
        def generate():
            for shape in shapes(self.widths[k]):
                for l, r in product(left, right):
                    for f, g in product(maps(shape, l[0]), maps(shape, r[0])):
                        entries = []
                        for i, j in zip(f, g):
                            outcomes = (self.times(x, y) for x in l[1][i] for y in r[1][j]
                                        if x[1] == y[1])
                            mark = antichain(outcomes, le_color)
                            if not mark:
                                break
                            entries.append(mark)
                        else:
                            yield shape, tuple(entries)
        return antichain(generate(), le_template)

    @lru_cache(None)
    def restrict(self, a):
        if not self.allowed(a):
            return None
        start = self.n - len(a[1])
        return (a[0], a[1], tuple(self.clip(k, entry)
                                   for k, entry in enumerate(a[2], start)))

    @lru_cache(None)
    def clip(self, k, family):
        def generate():
            for shape in shapes(self.widths[k]):
                for t in family:
                    for f in maps(shape, t[0]):
                        entries = []
                        for i in f:
                            mark = antichain((self.restrict(x) for x in t[1][i]
                                              if self.allowed(x)), le_color)
                            if not mark:
                                break
                            entries.append(mark)
                        else:
                            yield shape, tuple(entries)
        return antichain(generate(), le_template)

    def random_color(self, rng, start, force=None):
        label = rng.randrange(3)
        grades = force if force is not None else tuple(
            rng.randrange(h + 1) for h in self.caps[start:])
        families = []
        for k in range(start, self.n):
            templates = []
            for _ in range(rng.choice((0, 1, 1, 1, 2))):
                shape = rng.choice(shapes(self.widths[k]))
                tags = tuple(frozenset(self.random_color(rng, k + 1)
                                       for _ in range(rng.randint(1, 2))) for _ in shape)
                templates.append((shape, tags))
            families.append(frozenset(templates))
        return label, grades, tuple(families)

    @staticmethod
    def clear():
        for method in (le_template, le_color, le_down, Model.restrict, Model.clip,
                       Model.times, Model.multiply):
            method.cache_clear()


def check_nested(trials=50):
    """Check restrictions across simultaneous changes of widths and caps."""
    rng = random.Random(8192187)
    fine = Model((3, 2, 2), (1, 1, 1))
    mid = Model((2, 2, 1), (1, 0, 1))
    tiny = Model((1, 1, 1), (1, 0, 0))

    def equal(a, b):
        if not (le_color(a, b) and le_color(b, a)):
            raise AssertionError(("inequivalent colors", a, b))

    for _ in range(trials):
        g = (rng.randrange(2), 0, 0)
        x, y, z = (fine.random_color(rng, 0, g) for _ in range(3))
        w = mid.random_color(rng, 0, g)
        a, b, c = [mid.restrict(t) for t in (x, y, z)]
        equal(mid.restrict(w), w)
        equal(tiny.restrict(a), tiny.restrict(x))
        if le_color(w, x) != le_color(w, a) or not le_color(a, x):
            raise AssertionError("restriction failed the lift adjunction")
        ab = fine.times(x, y)
        equal(mid.restrict(ab), mid.times(a, b))
        equal(fine.times(ab, z), fine.times(x, fine.times(y, z)))
        equal(mid.times(mid.times(a, b), c), mid.times(a, mid.times(b, c)))
        # A smaller-grid generator also denotes its lift into the large grid.
        if not le_color(mid.times(a, b), fine.times(a, b)):
            raise AssertionError("multiplication of lifts lost a generator")
        # A fixed-vector idempotent has an idempotent lift after powering.
        # Here every label is idempotent, so inductively u <= u*u.
        # Powers increase, and u=x^k with u*x=u is already idempotent.
        u = x
        for k in range(1, 101):
            nxt = fine.times(u, x)
            if not le_color(u, nxt):
                raise AssertionError("powers decreased in the small model")
            if le_color(nxt, u):
                equal(mid.times(mid.restrict(u), mid.restrict(u)), mid.restrict(u))
                break
            u = nxt
        else:
            raise AssertionError("no idempotent power observed within test range")
        Model.clear()
    return trials



# The two searches. A coordinate is the action of right multiplication
# on the image of a finite group morphism, with identity state 0.
def negative_batches(mu, basis, n, labels):
    coords = []
    for k, coordinate in enumerate(basis.coordinates(), 1):
        coords.append(coordinate)
        for j in range(k):
            yield coords[j], k-j


def pointlike(mu, basis, n, labels, proposal=None):
    """Return a boolean. Exhaustive fallback is for computability, not speed."""
    mu.validate()
    require(n >= 1 and basis.size == len(mu.letters), "bad input")
    labels = _freeze_labels(mu, labels)
    if len(labels) == 1:
        return True
    if proposal is not None:
        try:
            return check(mu, basis, n, proposal, labels)
        except Invalid:
            pass
    positives = certificates(mu, n)
    for coord, bound in negative_batches(mu, basis, n, labels):
        work = finite_steps(mu, coord, n, bound, labels)
        while True:
            try:
                for _ in range(128):
                    next(work)
            except StopIteration as result:
                if result.value:
                    return False
                break
            try:
                if check(mu, basis, n, next(positives), labels):
                    return True
            except Invalid:
                pass
        # Also advance if a negative batch took fewer than 128 steps.
        try:
            if check(mu, basis, n, next(positives), labels):
                return True
        except Invalid:
            pass
    raise ValueError("coordinates must give an infinite stream (repeat finite ones)")


def coverable(basis, n, language, against, proposal=None):
    mu, regions = recognize((language,) + tuple(against))
    require(n >= 1 and basis.size == len(mu.letters), "bad input")
    seen = set()
    for selection in product(*regions):
        labels = frozenset(selection)
        if labels not in seen:
            if pointlike(mu, basis, n, labels, proposal):
                return False
            seen.add(labels)
    return True


def member(basis, n, language, proposal=None):
    complement = replace(language,
                         final=frozenset(range(len(language.transitions))) - language.final)
    return coverable(basis, n, language, [complement], proposal)


def parity_example(n, broad_atom=False):
    """Odd unary length. A finite certificate for bases allowing odd neutral limits.

    At each i the old row has both parity outcomes at lower indices.
    The new i-branches have arbitrary parity along the i-skeleton and
    constant higher subtrees at each occurrence.
    """
    dfa = DFA(((1,), (0,)), 0, frozenset([1]))
    mu, _ = recognize([dfa])
    odd, empty = mu.letters[0], mu.unit
    even = mu.mul[odd][odd]
    states, rows = [], []
    def add(m, vector, perms, *rules):
        rows.append(Row(Node(m, vector, tuple(perms)), tuple(rules)))
        return len(rows)-1
    const = {}
    all0 = (0,)*n
    for m in (empty, odd, even):
        offset = len(states)
        const[m] = tuple(frozenset({offset+i}) for i in range(n))
        for j in range(1, n+1):
            states.append(Node(m, (0,)*(n-j), (frozenset(),)*(j-1) + const[m][j-1:]))
    full = []
    for j in range(1, n+1):
        group = frozenset((len(states), len(states)+1))
        full.append(group)
        for m in (odd, even):
            states.append(Node(m, (0,)*(n-j), (frozenset(),)*(j-1)+(group,)+const[m][j:]))
    add(empty, all0, const[empty], ("atom", -1))
    a = add(odd, all0, const[odd], ("atom", 0))
    previous = add(even, all0, const[even])
    if broad_atom:
        add(odd, all0, (full[0],)+const[odd][1:], ("atom", 0))
    for j in range(1, n+1):
        vector = tuple(int(i == j) for i in range(1, n+1))
        previous = add(even, vector, tuple(full[:j])+const[even][j:],
                       ("ins", previous, j, full[j-1]))
        add(odd, vector, const[odd], ("promote", a))
        add(odd, vector, tuple(full[:j])+const[odd][j:])
    return dfa, mu, frozenset([odd, even]), Certificate(tuple(states), tuple(rows), previous)



def fork_certificate(block_reset=False, omit_flank=False):
    """An insertion at 4. The only possible joined row needs a transfer.

    The source 1-branch can have any number of two kinds of 2-children.
    One can carry arbitrary 3-chains and 4-chains. The other carries h4=2.
    Only when the latter occurs is a switch to h2=1 needed. It lowers
    the maximum h4, unless block_reset leaves another h4=2 at the root.
    """
    def groups(*sets):
        return tuple(frozenset(x) for x in sets)
    h = 2 if block_reset else 0
    states = (
        Node(0, (), groups([], [], [], [0])),            # 0 arbitrary 4-paths and forks
        Node(0, (0,), groups([], [], [1], [])),         # 1 long 3-branch
        Node(0, (0, 0), groups([], [], [1], [0])),      # 2 first kind
        Node(0, (0, 2), groups([], [], [], [])),        # 3 second kind
        Node(0, (0, 1), groups([], [], [], [])),        # 4 lowered second kind
        Node(0, (0, 0, h), groups([], [2, 3], [], [])), # 5 old branch
        Node(0, (0, 0, h), groups([], [2], [], [])),    # 6 no reset
        Node(0, (1, 0, h), groups([], [2, 4], [], [])), # 7 with reset
        Node(0, (0,), groups([], [], [], [] if omit_flank else [0])),  # 8 old word
    )
    old = Node(0, (0, 0, 0, 0), groups([5], [], [], [0]))
    middle = Node(0, (0, 0, 0, 0), groups([6, 7], [], [8], [0]))
    new = Node(0, (0, 0, 0, 1), groups([], [], [], [0]))
    rows = (Row(old, (("atom", -1),)), Row(middle, (("atom", -1),)),
            Row(new, (("ins", 0, 4, frozenset({0})),)))
    # Empty-atom cycles have to be witnessed in the neutral row language.
    for t in (5, 6, 7):
        b = states[t]
        rows += (Row(replace(b, grades=(0,)+b.grades), (("atom", -1),)),)
    return Certificate(states, rows, 2)


# Trees for checking the descent independently. A node is a pair of a grade
# vector (zero padding at missing indices) and (edge index, child) entries.
def skeleton(tree, j):
    yield tree
    for i, t in tree[1]:
        if i == j:
            yield from skeleton(t, j)


def raw_max(tree, low):
    g, edges = tree
    data = [g]
    data.extend(raw_max(t, low) for i, t in edges if i >= low)
    return tuple(map(max, zip(*data)))


def local(tree, j):
    return tree[0], tuple((i, t) for i, t in tree[1] if i >= j)


def weight(t, j):
    if j > len(t[0]):
        return ()
    def paths(u):
        w = weight(local(u, j + 1), j + 1)
        yield (w,)
        for k, v in u[1]:
            if k == j:
                for path in paths(v):
                    yield (w,) + path
    return (max(tuple(sorted(path, reverse=True)) for path in paths(t)),
            raw_max(t, j)[j:][::-1], t[0][j - 1])


def direct_safe(old, new, j):
    if j > len(old[0]):
        return True
    if not all(direct_safe(local(a, j + 1), local(b, j + 1), j + 1)
               for a, b in zip(skeleton(old, j), skeleton(new, j))):
        return False
    def grades(t):
        yield t[0][j:]
        for _, c in t[1]:
            yield from grades(c)
    same = list(grades(old)) == list(grades(new))
    return ((same and new[0][j - 1] <= old[0][j - 1]) or
            raw_max(new, j)[j:][::-1] < raw_max(old, j)[j:][::-1])


def branch_safe(old, new, j):
    return all(direct_safe(local(a, j + 1), local(b, j + 1), j + 1)
               for a, b in zip(skeleton(old, j), skeleton(new, j)))


def random_tree(rng, n, edge, budget):
    g = (0,) * edge + tuple(rng.randrange(4) for _ in range(edge, n))
    entries = []
    if budget:
        for _ in range(rng.randrange(3)):
            i = rng.randint(max(1, edge), n)
            entries.append((i, random_tree(rng, n, i, budget - 1)))
    return g, tuple(entries)


def backward_join(rng, tree, i, selected):
    # Selected is also retained as a flank. Duplicate every old forest.
    g, edges = tree
    n = len(g)
    if i == 1:
        return (rng.randrange(4),) + selected[0][1:], selected[1]
    w = ((0,) * (i - 1) + (g[i - 1] - 1,) + g[i:],
         tuple((k, t) for k, t in edges * 2 if k >= i - 1))
    bg = tuple(rng.randrange(4) for _ in range(i)) + selected[0][i:]
    return bg, (selected[1] + ((i - 1, w),)
                + tuple((k, t) for k, t in edges * 2 if k < i - 1))


class DescentTests(unittest.TestCase):
    def test_maximum_beyond_the_largest_path(self):
        leaf = (0, 0, 0, 0), ()
        longer = (0, 0, 0, 0), ((4, leaf),)
        def fork(h2, h4, also_at_root):
            short = (0, 0, 0, h4), ()
            return (0, h2, 0, also_at_root), ((2, longer), (2, short))

        for other in (0, 2):
            before, after = fork(0, 2, other), fork(1, 1, other)
            old, new = weight(before, 2), weight(after, 2)
            self.assertEqual(old[0], new[0])
            self.assertEqual(new[1] < old[1], other == 0)
            self.assertGreater(new[2], old[2])
            self.assertEqual(direct_safe(before, after, 2), other == 0)
            self.assertEqual(new < old, other == 0)

    def test_joined_multisets(self):
        rng = random.Random(184319)
        for n in range(1, 8):
            for _ in range(80):
                i = rng.randint(1, n)
                g, edges = random_tree(rng, n, 0, 4)
                g = g[:i - 1] + (1 + rng.randrange(3),) + g[i:]
                middle = random_tree(rng, n, i, 3)
                old = (g, edges + ((i, middle),))
                new = backward_join(rng, old, i, middle)
                self.assertLess(weight(new, 1), weight(old, 1))

    def test_transfer_summaries_against_literal_trees(self):
        # Small finite trees with all possible combinations of the two
        # child kinds. Output evaluation here uses the definition directly.
        for block in (False, True):
            states = fork_certificate(block_reset=block).states
            transfer = Transfers(4, states)
            for goals in (set(), {5}, {6}, {7}, {6, 7}):
                def tree(root, children):
                    return ((0,) + states[root].grades,
                            tuple((2, ((0, 0) + states[t].grades, ())) for t in children))
                ok = True
                for length in range(4):
                    for src_kids in product([2, 3], repeat=length):
                        old = tree(5, src_kids)
                        possible = False
                        for target in goals:
                            for kids in product(states[target].at(2), repeat=length):
                                new = tree(target, kids)
                                if branch_safe(old, new, 1):
                                    self.assertLessEqual(weight(new, 2), weight(old, 2))
                                    possible = True
                        ok &= possible
                self.assertEqual(transfer.includes(1, {5}, goals), ok)




def type_ii(mu):
    # Independent all-groups algorithm (weak conjugation in Ash's theorem).
    prod = mu.mul
    kernel = {x for x in range(len(prod)) if prod[x][x] == x}
    conjugate = [(x, y) for x, y in product(range(len(prod)), repeat=2)
                 if prod[prod[x][y]][x] == x or prod[prod[y][x]][y] == y]
    while True:
        prev = set(kernel)
        kernel.update(prod[x][y] for x, y in product(prev, repeat=2))
        kernel.update(prod[prod[x][z]][y] for z in prev for x, y in conjugate)
        if prev == kernel:
            return kernel


def transition_image(table):
    vals = [tuple(range(len(table)))]
    def times(f, g):
        return tuple(g[x] for x in f)
    for f in vals:
        for g in zip(*table):
            h = times(f, g)
            if h not in vals:
                vals.append(h)
    ids = {x: i for i, x in enumerate(vals)}
    return Morphism(tuple(tuple(ids[times(x, y)] for y in vals) for x in vals),
                    0, tuple(ids[t] for t in zip(*table)), (0,)*len(vals))


def fiber(mu, finish):
    return NFA(len(mu.mul), mu.unit, finish, tuple(
        (x, a+1, mu.mul[x][g]) for x in range(len(mu.mul)) for a, g in enumerate(mu.letters)))


def derived_subgroup(group):
    prod = group.mul
    inv = {x: next(y for y in range(len(prod)) if prod[x][y] == 0)
           for x in range(len(prod))}
    gens = {prod[prod[x][y]][prod[inv[x]][inv[y]]]
            for x, y in product(range(len(prod)), repeat=2)}
    return reach({x: {prod[x][y] for y in gens} for x in range(len(prod))}, [0])


def alt5():
    ps = [a for a in permutations(range(5))
          if sum(a[i] > a[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
    return transition_image(tuple(zip(*ps)))


def annotation(table, word):
    q, letters = 0, []
    for a in word:
        letters.append((q, a))
        q = table[q][a]
    return q, tuple(letters)


def subwords(word, rank):
    data = {()}
    for a in word:
        data |= {t+(a,) for t in data if len(t) < rank}
    return data


def annotated_pair(graph, table, k):
    """Check the inverse-automaton lemma for a fixed finite group coordinate.

    Return True for an embedding. In the other case construct a loop and
    a non-loop with identical annotated subwords through k, and check both.
    """
    arity = len(table[0])
    paths = {(0, 0): ()}
    queue = [(0, 0)]
    for x, g in queue:
        for a in range(arity):
            y = graph.get((x, a))
            if y is None:
                continue
            dest = y, table[g][a]
            if dest not in paths:
                queue.append(dest)
                paths[dest] = paths[x, g]+(a,)
    def finish(x, w):
        for a in w:
            x = graph.get((x, a))
        return x
    def back(w):
        return tuple(a ^ 1 for a in reversed(w))
    def fix(w):
        g = annotation(table, w)[0]
        for (x, h), t in paths.items():
            if x == 0 and annotation(table, w+t)[0] == 0:
                return w+t
        raise AssertionError(("no correcting loop", g))
    positions = defaultdict(set)
    for x, g in paths:
        positions[g].add(x)
    if all(len(xs) == 1 for xs in positions.values()):
        # Compare the prefix violation test with loop acceptance on all words.
        seen = {(0, 0, False)}
        agenda = list(seen)
        for x, g, bad in agenda:
            require((x == 0) == (not bad and positions[g] == {0}), "bad prefix criterion")
            for a in range(arity):
                good = any((z, a) in graph for z in positions[g])
                dest = graph.get((x, a)), table[g][a], bad or not good
                if dest not in seen:
                    agenda.append(dest)
                    seen.add(dest)
        return True
    g = next(h for h, states in positions.items() if len(states) > 1)
    q, r = sorted(positions[g])[:2]
    u, v = paths[q, g], paths[r, g]
    suffix = fix(u+back(v))
    block, covered = (), set()
    for (x, h), w in paths.items():
        for a in range(arity):
            if (x, a) not in graph or (h, a) in covered:
                continue
            z = w+(a,)
            loop = fix(z+back(z))
            require(finish(0, loop) == 0, "bad loop")
            block += loop
            covered.update(annotation(table, loop)[1])
    left = block*(k+1)
    right = left+suffix
    require(finish(0, left) == 0 and finish(0, right) != 0, "wrong verdicts")
    x, seq = annotation(table, left)
    y, more = annotation(table, right)
    require(x == y == 0 and subwords(seq, k) == subwords(more, k), "detectable collision")
    return False


class GroupTests(unittest.TestCase):
    def test_kernel_alone_recovers_base_coordinates(self):
        for first, second in product(range(3), repeat=2):
            prescribed = Basis(2, "finite", cyclic(3, first, second))
            k = KernelBasis(2, prescribed.kernel)
            for x, y in product(range(3), repeat=2):
                candidate = Basis(2, "finite", cyclic(3, x, y)).arg
                expected = any((i*first % 3, i*second % 3) == (x, y)
                               for i in range(3))
                self.assertEqual(k.has_coordinate(candidate), expected)
        self.assertTrue(KernelBasis(2, mod_kernel).has_coordinate(cyclic(4, 1, 1)))
        self.assertFalse(KernelBasis(2, mod_kernel).has_coordinate(cyclic(4, 1, 3)))
        odd, _, _, cert = parity_example(3)
        self.assertTrue(member(KernelBasis(1, mod_kernel), 3, odd))
        self.assertFalse(member(KernelBasis(1, Basis(1, "p", 3).kernel), 3, odd, cert))

    def test_abelian_lattice_and_components(self):
        self.assertFalse(in_lattice([(2, 0), (1, 2)], (0, 2)))
        self.assertTrue(in_lattice([(2, 0), (1, 2)], (0, -4)))
        self.assertFalse(in_lattice([(2, 4), (-3, -6)], (1, 3)))
        self.assertTrue(in_lattice([(2, 4), (-3, -6)], (1, 2)))
        ab = Basis(2, "abelian")
        # Disjoint alternatives a^(1+2i) and b^(1+3j). Each of the
        # moduli 2 and 3 accepts some alternative, but 6 excludes both.
        alt = NFA(7, 0, 6, ((0, 1, 1), (1, 1, 2), (2, 1, 1), (1, 0, 6),
                            (0, 2, 3), (3, 2, 4), (4, 2, 5), (5, 2, 3), (3, 0, 6)))
        for d in (2, 3, 6):
            self.assertEqual(finite_kernel(alt, abelian_table(2, d)), d != 6)
        self.assertFalse(ab.kernel(alt))
        # Signed cancellation is unavailable across these letters, but
        # their counts are in the loop lattice: (ab)*ba.
        aba = NFA(4, 0, 3, ((0, 1, 1), (1, 2, 0), (0, 2, 2), (2, 1, 3)))
        self.assertTrue(ab.kernel(aba))
        self.assertFalse(group_kernel(aba))
        # The entry of the second component differs from its chosen anchor.
        offset = NFA(3, 2, 0, ((2, 1, 1), (1, 2, 0), (0, 1, 1)))
        self.assertTrue(ab.kernel(offset))
        self.assertFalse(ab.kernel(replace(offset, finish=1)))

    def test_abelian_against_finite_quotient(self):
        # Direct product reachability, independently of the SCC algorithm.
        table = abelian_table(2, 12)
        edges = tuple(product(range(2), (1, 2), range(2)))
        for flags in product((False, True), repeat=len(edges)):
            nfa = NFA(2, 0, 1, tuple(e for e, take in zip(edges, flags) if take))
            self.assertEqual(abelian_kernel(nfa, 2), finite_kernel(nfa, table))
        for d in range(1, 10):
            for r in range(d):
                a = NFA(d, 0, r, tuple((i, 1, (i+1) % d) for i in range(d)))
                self.assertEqual(abelian_kernel(a, 1), mod_kernel(a))
        self.assertTrue(Basis(0, "abelian").kernel(one_word(())))
        self.assertFalse(Basis(0, "abelian").kernel(NFA(2, 0, 1, ())))
        odd, _, _, _ = parity_example(1)
        self.assertTrue(member(Basis(1, "abelian"), 1, odd))

    def test_mixed_primes_in_S3(self):
        # S3 maps onto C2 by sign and has no nontrivial 3-group quotient.
        group = transition_image(action_table(((1, 0, 2), (1, 2, 0)), 3))
        a, b = group.letters
        self.assertEqual(len(group.mul), 6)
        self.assertEqual(derived_subgroup(group), {0, b, group.mul[b][b]})
        self.assertNotIn(a, derived_subgroup(group))
        results = {p: {x for x in range(6) if group_kernel(fiber(group, x), p)}
                   for p in [2, 3]}
        self.assertEqual(results[2], derived_subgroup(group))
        self.assertEqual(results[3], set(range(6)))

    def test_all_groups_against_ash(self):
        rng = random.Random(4542)
        cases = [tuple(zip(a, b)) for a, b in product(product(range(2), repeat=2), repeat=2)]
        cases += [tuple(tuple(rng.randrange(3) for _ in range(2)) for _ in range(3))
                  for _ in range(35)]
        for table in cases:
            mu = transition_image(table)
            self.assertEqual({m for m in range(len(mu.mul)) if group_kernel(fiber(mu, m))},
                             type_ii(mu))

    def test_unary_all_residues(self):
        for d in range(1, 10):
            for residue in range(d):
                auto = NFA(d, 0, residue, tuple((i, 1, (i+1) % d) for i in range(d)))
                self.assertEqual(group_kernel(auto), residue == 0)
                self.assertEqual(mod_kernel(auto), residue == 0)
                for p in (2, 3, 5):
                    q = 1
                    while d % (q*p) == 0:
                        q *= p
                    self.assertEqual(group_kernel(auto, p), residue % q == 0)
        positive = NFA(2, 0, 1, ((0, 1, 1), (1, 1, 1)))
        for kind, arg in (("mod", None), ("p", 2), ("all", None)):
            b = Basis(1, kind, arg)
            self.assertTrue(b.kernel(positive))
            self.assertFalse(b.kernel(one_word((1,)*6)))
            self.assertTrue(b.kernel(one_word(())))
            self.assertFalse(b.kernel(NFA(2, 0, 1, ())))

    def test_distinct_components(self):
        # a^(1+2i) b^(1+3j). Test product closure with independent components.
        nfa = NFA(6, 0, 3, ((0, 1, 1), (1, 1, 2), (2, 1, 1),
                            (1, 2, 3), (3, 2, 4), (4, 2, 5), (5, 2, 3)))
        self.assertEqual([group_kernel(nfa, p) for p in (2, 3, 5, 7, None)],
                         [False, False, True, True, False])
        self.assertTrue(mod_kernel(nfa))
        # (ab)*aa distinguishes length tests and genuine group constraints.
        tilted = NFA(4, 0, 3, ((0, 1, 1), (1, 2, 0), (0, 1, 2), (2, 1, 3)))
        self.assertTrue(mod_kernel(tilted))
        self.assertFalse(group_kernel(tilted))
        self.assertFalse(group_kernel(tilted, 2))
        self.assertTrue(free_identity(one_word((1, 2, -2, -1))))
        self.assertFalse(free_identity(one_word((1, 2, -1, -2))))

    def test_nonabelian_p_group(self):
        # Generators r,s of D8. The commutator maps to r^2 though it
        # vanishes in every abelian group. Signed words are used internally.
        r, s = (1, 2, 3, 0), (0, 3, 2, 1)
        table = action_table((r, s), 4)
        self.assertEqual(len(table), 8)
        self.assertFalse(finite_kernel(one_word((1, 2, 1, 1, 1, 2)), table))
        self.assertFalse(group_kernel(one_word((1, 2, -1, -2)), 2))
        # A positive automaton with a constraint invisible on abelianization:
        # paths in D8 ending at the nonidentity commutator element.
        mu = transition_image(table)
        dest = mu.multiply([mu.letters[0]]*2)
        a = fiber(mu, dest)
        self.assertFalse(group_kernel(a, 2))
        self.assertTrue(abelian_kernel(a, 2))
        self.assertTrue(group_kernel(a, 3))
        for j in (2, 3, 4):
            for x, y in product(range(j), repeat=2):
                self.assertTrue(finite_kernel(a, cyclic(j, x, y)))

    def test_perfect_group(self):
        group = alt5()
        self.assertEqual(len(group.mul), 60)
        self.assertEqual(derived_subgroup(group), set(range(60)))
        self.assertEqual(type_ii(group), {group.unit})
        # A5 is not passed to a supposed solvable-kernel oracle.
        self.assertFalse(group_kernel(fiber(group, 1)))

    def test_inverse_automata(self):
        partial = [f for f in product((None, 0, 1), repeat=2)
                   if f[0] is None or f[0] != f[1]]
        counts = [0, 0]
        for f, h in product(partial, repeat=2):
            graph = {}
            for a, values in enumerate([f, h]):
                for i, j in enumerate(values):
                    if j is not None:
                        graph[i, 2*a] = j
                        graph[j, 2*a+1] = i
            if not any(i != j for (i, _), j in graph.items()):
                continue
            # The two inverse letters have independent group assignments.
            for values in product(range(2), repeat=4):
                counts[annotated_pair(graph, cyclic(2, *values), 2)] += 1
        self.assertTrue(all(counts))
        self.assertEqual(sum(counts), 528)
        graph = {(0, 0): 1, (1, 1): 0, (1, 2): 0, (0, 3): 1}
        self.assertTrue(annotated_pair(graph, cyclic(3, 1, -1, -1, 1), 3))
        self.assertFalse(annotated_pair(graph, cyclic(3, 1, 0, 1, 0), 3))



@lru_cache(None)
def literal_signature(table, n, rank, word):
    """Independent definition by all tuples of marked positions."""
    if n == 0:
        return annotation(table, word)[0]
    result = set()
    for size in range(rank+1):
        for indices in combinations(range(len(word)), size):
            t = []
            left = 0
            for j in indices:
                t += [literal_signature(table, n-1, rank, word[left:j]), word[j]]
                left = j+1
            t.append(literal_signature(table, n-1, rank, word[left:]))
            result.add(tuple(t))
    return frozenset(result)


def cycle_language(k):
    sink = k+1
    rows = tuple((x+1, sink) for x in range(k)) + ((sink, 0), (sink, sink))
    return DFA(rows, 0, frozenset({0}))


class TraceTests(unittest.TestCase):
    def test_signatures(self):
        # Compare equality of states with equality of independently constructed tests.
        for table in [cyclic(1, 0, 0), cyclic(3, 1, 2),
                      action_table(((1, 0, 2), (1, 2, 0)), 3)]:
            for depth in range(1, 4):
                for r in range(3):
                    tests = Tests(table, depth, r)
                    left, right = {}, {}
                    for length in range(6):
                        for w in product(range(2), repeat=length):
                            direct = literal_signature(table, depth, r, w)
                            state = tests.state(w)
                            self.assertEqual(left.setdefault(direct, state), state)
                            self.assertEqual(right.setdefault(state, direct), direct)
                    literal_signature.cache_clear()

    def test_neutral_traces_all_indices(self):
        for n in range(1, 7):
            dfa, mu, pair, cert = parity_example(n, broad_atom=True)
            for basis in (Basis(1, "finite", cyclic(3, 1)), Basis(1, "p", 3)):
                c = Checker(mu, basis, n, cert)
                self.assertTrue(c.check(iter(pair)))
                self.assertTrue(c.traces[1].nonempty())
                self.assertIn(1, c.neutral)
                self.assertGreaterEqual(c.stats["joins"], 2*(n-1))
                self.assertFalse(member(basis, n, dfa, cert))
            for basis in (Basis(1, "mod"), Basis(1, "all"), Basis(1, "p", 2),
                          Basis(1, "finite", cyclic(2, 1))):
                c = Checker(mu, basis, n, cert)
                with self.assertRaisesRegex(Invalid, "neutral flanks"):
                    c.check(pair)
                self.assertTrue(c.traces[1].nonempty())
                self.assertNotIn(1, c.neutral)

    def test_neutral_required_at_bottom(self):
        _, mu, labels, cert = parity_example(1)
        with self.assertRaisesRegex(Invalid, "middle lacks neutral"):
            check(mu, Basis(1, "mod"), 1, cert, labels)

    def test_one_shot_proposal(self):
        odd, mu, labels, cert = parity_example(1)
        basis = Basis(1, "mod")
        expected = member(basis, 1, odd)
        self.assertTrue(expected)  # odd length is itself a MOD language

        def bad_rules():
            rows = list(cert.rows)
            query = rows[cert.query]
            rows[cert.query] = replace(query, rules=iter(query.rules))
            return replace(cert, rows=tuple(rows))

        for field, proposal in (
            ("rules", bad_rules),
            ("rows", lambda: replace(cert, rows=iter(cert.rows))),
            ("states", lambda: replace(cert, states=iter(cert.states))),
        ):
            with self.subTest(field=field):
                with self.assertRaisesRegex(Invalid, "^" + field + " must be a tuple$"):
                    check(mu, basis, 1, proposal(), labels)
                # Use a fresh iterator so the direct check cannot mask a bypass.
                self.assertEqual(member(basis, 1, odd, proposal()), expected)

        # State zero may point to a later state before that state is validated.
        states = list(cert.states)
        states[0] = replace(states[0], allow=(frozenset({1}),))
        states[1] = replace(states[1], grades=iter(states[1].grades))
        with self.assertRaisesRegex(Invalid, "tuple permissions and grades"):
            check(mu, basis, 1, replace(cert, states=tuple(states)), labels)

    def test_insertion_requires_neutral_old_row(self):
        empty, start = frozenset(), frozenset({0})
        dfa = DFA(((1, 0), (0, 0)), 0, frozenset({1}))
        mu, _ = recognize([dfa])
        a, b = mu.letters
        ab = mu.mul[a][b]
        rows = (
            Row(Node(0, (0,), (start,)), (("atom", -1),)),
            Row(Node(a, (0,), (empty,)), (("atom", 0),)),
            Row(Node(b, (0,), (empty,)), (("atom", 1),)),
            Row(Node(ab, (0,), (empty,)), ()),
            Row(Node(ab, (1,), (empty,)), (("ins", 3, 1, empty),)),
        )
        # Every declared insertion is checked, even outside the query row.
        cert = Certificate((Node(0, (), (start,)),), rows, 0)
        with self.assertRaisesRegex(Invalid, "^old row lacks group identity$"):
            check(mu, Basis(2, "finite", cyclic(2, 1, 0)), 1, cert, [0])

    def test_insertion_requires_old_branch_splitting(self):
        _, mu, labels, cert = parity_example(1, broad_atom=True)
        rows = list(cert.rows)
        rows[2] = Row(replace(rows[2].node, allow=rows[1].node.allow), ())
        with self.assertRaisesRegex(Invalid, "^cannot split old branches$"):
            check(mu, Basis(1, "p", 3), 1, replace(cert, rows=tuple(rows)), labels)

    def test_insertion_requires_sandwich(self):
        _, mu, labels, cert = parity_example(1)
        rows = list(cert.rows)
        # An empty center would pass the neutral inclusion vacuously.
        rows[cert.query] = replace(rows[cert.query], rules=(("ins", 2, 1, frozenset()),))
        with self.assertRaisesRegex(Invalid, "^bad sandwich$"):
            check(mu, Basis(1, "mod"), 1, replace(cert, rows=tuple(rows)), labels)

    def test_insertion_requires_idempotent_label(self):
        _, mu, labels, cert = parity_example(1, broad_atom=True)
        old = cert.rows[3].node
        extra = Row(replace(old, grades=(1,)), (("ins", 3, 1, old.at(1)),))
        with self.assertRaisesRegex(Invalid, "^bad insertion data$"):
            check(mu, Basis(1, "p", 3), 1, replace(cert, rows=cert.rows+(extra,)), labels)

    def test_permuting_rows_preserves_justification(self):
        _, mu, pair, cert = parity_example(4)
        def rev(i):
            return len(cert.rows)-1-i
        def remap(rule):
            if rule[0] == "atom":
                return rule
            return (rule[0], rev(rule[1])) + rule[2:]
        rows = tuple(Row(r.node, tuple(map(remap, r.rules))) for r in reversed(cert.rows))
        self.assertTrue(check(mu, Basis(1, "p", 3), 4,
                              replace(cert, rows=rows, query=rev(cert.query)), pair))

    def test_predecessor_is_essential(self):
        for n in range(2, 6):
            _, mu, pair, cert = parity_example(n)
            rows = list(cert.rows)
            for x in (cert.query, cert.query+2):
                old = rows[x]
                new = old.node.allow[:n-2]+(frozenset(),)+old.node.allow[n-1:]
                rows[x] = replace(old, node=replace(old.node, allow=new))
            with self.assertRaisesRegex(Invalid, "simultaneous neutral join"):
                check(mu, Basis(1, "finite", cyclic(3, 1)), n, replace(cert, rows=tuple(rows)), pair)

    def test_transfer_in_a_neutral_join(self):
        mu = Morphism(((0,),), 0, (), (0,))
        c = Checker(mu, Basis(0, "mod"), 4, fork_certificate())
        self.assertTrue(c.check((0,)))
        self.assertGreater(c.stats["transfers"], 0)
        for bad in (fork_certificate(block_reset=True), fork_certificate(omit_flank=True)):
            with self.assertRaisesRegex(Invalid, "neutral join"):
                check(mu, Basis(0, "all"), 4, bad, [0])

    def test_unproductive_cycle_and_equal_grade(self):
        mu = Morphism(((0,),), 0, (), (0,))
        state = Node(0, (), (frozenset({0}),))
        node = Node(0, (0,), state.allow)
        for rules, msg in [((), "unreachable"), ((("promote", 0),), "earlier grade")]:
            cert = Certificate((state,), (Row(node, rules),), 0)
            with self.assertRaisesRegex(Invalid, msg):
                check(mu, Basis(0, "mod"), 1, cert, [0])

    def test_full_small_enumeration(self):
        mu = Morphism(((0,),), 0, (), (0,))
        codes = GridCodes(mu, 1, (1,), 1, 0)
        actual = set()
        accepted = 0
        for k in range(codes.count):
            proposal = codes.decode(k)
            actual.add(proposal)
            try:
                accepted += check(mu, Basis(0, "mod"), 1, proposal, (0,))
            except Invalid:
                pass
        self.assertEqual(len(actual), codes.count)
        self.assertEqual(accepted, 1)

    def test_covering_membership_and_empty_inputs(self):
        d = DFA(((),), 0, frozenset([0]))
        e = replace(d, final=frozenset())
        for typ in ("mod", "all"):
            b = Basis(0, typ)
            self.assertTrue(member(b, 3, d))
            self.assertTrue(coverable(b, 2, e, []))
            self.assertFalse(coverable(b, 2, d, []))
            self.assertTrue(coverable(b, 2, d, [d, e]))
            self.assertFalse(coverable(b, 2, d, [d, d]))
        for n in (1, 2, 3):
            odd, _, _, cert = parity_example(n)
            even = replace(odd, final=frozenset([0]))
            for b in (Basis(1, "mod"), Basis(1, "all"), Basis(1, "p", 2)):
                self.assertTrue(member(b, n, odd))
                self.assertTrue(coverable(b, n, odd, [even, odd]))
            for b in (Basis(1, "finite", cyclic(3, 1)), Basis(1, "p", 3)):
                self.assertFalse(coverable(b, n, odd, [even, odd], cert))
        for k in (1, 2, 3):
            self.assertTrue(member(Basis(2, "finite", cyclic(5, 1, -k)),
                                   1, cycle_language(k)))

    def test_fixed_basis_prefixes(self):
        # A finite simulation of the arithmetic in the fixed-basis construction.
        # Delayed discoveries, several in one stage, and gaps are intentional.
        schedule = {0: (0,), 3: (2, 1), 4: (4,), 7: (5,), 9: (6, 9)}
        ks, assigned = [], {}
        for s in range(12):
            k = ks[-1]+1 if ks else 1
            while any((k-ks[i]) % p == 0 for i, p in assigned.items()):
                k += 1
            ks.append(k)
            for i in schedule.get(s, ()):
                p = max(2, s, k)+1
                while p in assigned.values() or any(p % d == 0 for d in range(2, isqrt(p)+1)):
                    p += 1
                assigned[i] = p
            for e in range(s+1):
                killing = [i for i, p in assigned.items() if (ks[e]-ks[i]) % p == 0]
                self.assertEqual(killing, [e] if e in assigned else [])
        # The two words of the proof for an unassigned index, on two coordinates.
        i, j = 0, 2
        p, q = assigned[i], assigned[j]
        u = (0,)*ks[3]+(1,)
        block = u*(p*q)
        def read(w):
            x, y, seen = 0, 0, set()
            for a in w:
                seen.add((x, y, a))
                x = (x+(-ks[i] if a else 1)) % p
                y = (y+(-ks[j] if a else 1)) % q
            return x, y, len(seen)
        self.assertEqual(read(block), (0, 0, 2*p*q))
        self.assertEqual(read(block+(0,)*(p*q)), read(block))

    def test_sparse_grid(self):
        self.assertEqual(check_nested(40), 40)


if __name__ == "__main__":
    unittest.main(verbosity=2)

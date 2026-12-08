# Analytic transport theorem for local certificates

[Landing page](README.md) · [Written proof](PROOF.md) · [Independent audit](AUDIT.md) · [Lean 4 receipt](FORMALIZATION.md) · [Original Portuguese text](review/TRANSPORTE.md)

Consider two physical Hamiltonian cycles $H, C$, their maximal common blocks, and a specified set $L$ of auxiliary edges. The **support** of a certificate is $S = H \cup C \cup L$. Every degree-$2$ hypothesis below refers to **this entire support $S$**; the ambient graph $G \supseteq S$ may have arbitrary extra edges. Any positive witness in $S$ holds in every ambient graph containing $S$.

---

## 1. Elementary operations at a degree-$2$ separator

**Contraction.** Let $z$ be a common interior vertex of degree $2$ in $S$ with distinct neighbors $a, b$ ($az, zb \in H \cap C$). Deleting $z$ from any vertex list defines the contraction map; in the support, delete $z$ and insert $ab$. Any Hamiltonian path containing $z$ internally contains $azb$ (or $bza$); if $z$ is an endpoint, deleting $z$ leaves a spanning simple path. Every Hamiltonian cycle must contain $azb$. We apply contraction only when the resulting cycles still have at least $3$ vertices.

Write a backbite as reversing the prefix before the pivot. If $z$ is outside the three affected incidences, deletion commutes with the reversal. If $z$ is the active endpoint, the inserted edge must go to its unused neighbor in $S$, so after contraction its old neighbor becomes the active endpoint and the projected move is either a legal backbite or a prefix-$1$ identity. If $z$ is the pivot, it must be the opposite endpoint (internally both its incidences are already used), so contraction merely reverses the same path. If $z$ is the new endpoint, apply the argument to the inverse backbite. Openings and their closing cycles project together.

**Subdivision.** To grow a block, subdivide $ab \in H \cap C$ by a new vertex $z$, assuming **before** subdivision that $a$ already has degree $2$ in $S$. If a path uses $ab$, insert $z$ inside that edge. Otherwise, $a$ must be an endpoint of the path; attach $z$ at $a$. When the path has endpoints $a, b$, attaching $z$ at $b$ is also valid, and the two lifts are joined by one backbite at the opposite endpoint (activating $b$ with pivot $z$ from the $a$-attachment).

Any backbite preserving $ab$ lifts inside that edge; any backbite omitting $ab$ on both sides leaves $a$ as an inactive endpoint and lifts by attaching $z$ at $a$. When $ab$ enters, if $a$ is active then activate $z$ at pivot $b$; if $b$ is active with pivot $a$, the endpoints were $a, b$, so switch to the $b$-attachment and activate $z$ at pivot $a$. Removal of $ab$ uses the inverse step. Whenever two consecutive lifts disagree on the attachment side, insert the fiber backbite between attachments. Openings lift uniformly to openings of the unique subdivided cycle.

---

## 2. Bridge costs in both directions

Under subdivision of $ab$ (with $d_S(a) = 2$), lift every path omitting $ab$ uniformly by attaching $z$ at $a$. Two paths using $ab$ replace one common edge by two; two paths omitting $ab$ gain $az$ in common; if only one uses $ab$, the other gains $az$, which is shared with the first. Every path gains exactly one edge, so

```math
|E(A^+) \setminus E(B^+)| \le |E(A) \setminus E(B)|.
```

The same inequality holds for path-vs-cycle costs $b_H, b_C$, and no fiber move is needed for bridges since bridge states are compared purely by edge sets.

Under contraction at $z$, count shared incidences at $z$: two shared incidences become the common edge $ab$; at most one shared incidence loses at most one common edge. Each path loses one edge, so bridge jumps and terminal costs never increase. Since all modified segments lie in $H \cap C$ and all seams remain distinct, $\beta(H, C)$ is preserved identically.

---

## 3. Product of independent block lengths

Mark all block endpoints, all auxiliary endpoints, and all prescribed positions (first, last, or consecutive interior marks). Partition the remaining interiors into **gaps between consecutive marks**. The finite base model places a single degree-$2$ separator inside every free gap. Any target length $q \ge 0$ in a free gap is realized by:
- $q = 0$: contracting the single separator,
- $q = 1$: keeping the separator,
- $q \ge 2$: subdividing repeatedly adjacent to the separator (each new interior vertex also has degree $2$).

Because distinct gaps have disjoint interiors, edits in different gaps commute and preserve anchor names and separators in all other gaps. Induction on the finite number of edits yields arbitrary independent length vectors $(p_0, \ldots, p_{k-1})$. Singleton blocks ($p_i = 1$) are already separated by mask in the census and remain fixed.

---

## 4. Two-Star counting in the real Dirac graph $G$

Fix a domain with minimum lengths $\ell_i$ and free coordinates. There are $n_0 = \sum \ell_i$ distinct anchors, including two distinct centers $s \ne t$. Every realization inserts an ordered list of $q \ge 0$ new vertices into each free gap; positions outside these gaps are the anchors. Each candidate specifies one auxiliary edge $su$ or $tv$, or a pair $\{su, tv\}$, backed by a verified route or bridge model.

Assuming **no** positive candidate is completely present in $G$, each candidate charges a **missing incidence** (an ordered pair `(center, neighbor)` absent from $G$). Disjoint families of candidates charge disjoint missing incidences. Across a free gap of $q$ new vertices, three growth rules apply:
1. One favorable arm at every vertex charges $q$ distinct missing incidences.
2. A favorable pair $\{sv, tv\}$ at every vertex misses at least one arm per position, charging $q$ missing incidences.
3. Uniformly oriented consecutive pairs across adjacent positions charge $\max(q - 1, 0)$ disjoint missing incidences; for $q > 0$, the first position remains free at one center and the last position remains free at the other.

Let $L$ be the total number of new vertices ($n = n_0 + L$) and $a$ the number of occupied Type-3 gaps ($q > 0$). Growth rules already charge $L - a$ missing incidences. For **each occupancy mask** of the Type-3 gaps, the certificate selects $c$ additional disjoint candidates on the anchors and still-free gap endpoints (excluding loops, collisions at the same center, and incompatible first/last marks in the same gap; the edge $st$ may be charged once at $s$ and once at $t$ since $(s, t)$ and $(t, s)$ contribute to separate star deficits). The certified inequality is

```math
c \ge n_0 - 1 + a.
```

Then at least $L - a + c \ge n - 1$ incidences would be missing from the two stars. Yet in any Dirac graph $G$,

```math
(n - 1 - d_G(s)) + (n - 1 - d_G(t)) \le 2(n - 1 - \lceil n/2 \rceil) = n - 2 - (n \bmod 2) \le n - 2,
```

a contradiction. Hence at least one candidate is completely present in the real graph $G$, and no compressed representative ever needs to satisfy Dirac’s condition.

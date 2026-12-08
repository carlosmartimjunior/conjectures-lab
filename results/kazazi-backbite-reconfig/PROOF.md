# Connectivity of Hamiltonian paths under Dirac’s condition

[Landing page](README.md) · [Transport theorem](TRANSPORT.md) · [Independent audit](AUDIT.md) · [Lean 4 receipt](FORMALIZATION.md) · [Original Portuguese manuscript](review/MANUSCRITO.md)

**Theorem (Kazazi Conjecture 7.8).** In any finite simple graph $G$ of positive order $n$ and minimum degree $\delta(G) \ge \lceil n/2 \rceil$, any two undirected Hamiltonian paths are connected by backbite moves; equivalently, the backbite reconfiguration graph $R(G)$ is connected.

The global part of the proof (Sections 1–5) is a self-contained analytic reduction — **fully verified in Lean 4** as `Kazazi.kazazi_conjecture_7_8_of_local` — from arbitrary Dirac graphs to the local $10$-switch theorem (**Theorem A**). Theorem A is established by an analytic transport theorem ([TRANSPORT.md](TRANSPORT.md)) combined with a doubly audited finite census and certificate suite ([AUDIT.md](AUDIT.md)).

---

## 1. States, moves, and the local hypothesis

A state is an undirected Hamiltonian path, identified with its vertex list up to reversal or, equivalently, with its edge set. For a vertex list $p_1, \ldots, p_n$, a **backbite** at the active endpoint $p_1$ chooses an index $3 \le j \le n$ with $p_1 p_j \in E(G)$, inserts $p_1 p_j$, and deletes $p_{j-1} p_j$; the resulting path starts with $p_{j-1}, \ldots, p_1, p_j$. The opposite endpoint is activated by reversing the list. The pivot $p_n$ is permitted, and the inverse move uses the same pivot. These are the exact conventions of [Kazazi (`arXiv:2610.05068v1`, §§1 and 7)](https://arxiv.org/html/2610.05068v1). For integer minimum degree, the condition $\delta(G) \ge n/2$ coincides with $\delta(G) \ge \lceil n/2 \rceil$.

A **$2$-factor** is a spanning $2$-regular subgraph of $G$. For two $2$-factors $S, T$, set

```math
\beta(S, T) = |E(S) \setminus E(T)|.
```

Since every $2$-factor has $n$ edges, $\beta$ is symmetric and satisfies the triangle inequality. For a Hamiltonian path $A$, write $b_T(A) = |E(A) \setminus E(T)|$. Deleting one edge from a Hamiltonian cycle produces an **opening** of that cycle.

**Lemma B1.** *All openings of the same Hamiltonian cycle lie in the same component of $R(G)$.*

*Proof.* In the opening omitting edge $xy$, activate $x$ at pivot $y$. This inserts $xy$ and removes the other cycle edge incident to $y$, shifting the omitted edge by one position along the cycle. Iterating reaches every opening. $\square$

**Lemma B2.** *For $n \ge 3$ and $\delta(G) \ge \lceil n/2 \rceil$, every Hamiltonian path $A = p_1 \ldots p_n$ reaches in at most one backbite an opening of a Hamiltonian cycle $K$ satisfying $|K \setminus A| \le 2$ and $|A \setminus K| \le 1$ (identifying paths and cycles with their edge sets).*

*Proof.* If $p_1 p_n \in E(G)$, close directly. Otherwise, across the $n - 1$ indices $i \in \{2, \ldots, n\}$, the conditions $p_1 p_i \in E(G)$ and $p_{i-1} p_n \in E(G)$ contribute $d(p_1) + d(p_n) \ge n$ incidences, so some $i$ satisfies both. The boundary indices $i = 2$ and $i = n$ would require $p_1 p_n \in E(G)$, so $3 \le i \le n - 1$ is a legal pivot. After the backbite at $p_i$, the new endpoints $p_{i-1}$ and $p_n$ are adjacent, closing into a Hamiltonian cycle $K$ with $|K \setminus A| = 2$ and $|A \setminus K| = 1$. $\square$

**Theorem A (Local $10$-switch base, computer-assisted).** *For $n \ge 3$, $\delta(G) \ge \lceil n/2 \rceil$, and any two Hamiltonian cycles $H, C \subseteq G$ with $\beta(H, C) \le 10$, any prescribed opening of $H$ lies in the same component of $R(G)$ as any prescribed opening of $C$.*

Sections 2–5 prove that Theorem A implies Kazazi Conjecture 7.8 for all $n \ge 1$ and both parities.

---

## 2. Extracting a gaining modification

Let $k = \beta(H, C) > 10$. Color $H \setminus C$ **red** and $C \setminus H$ **blue**. Every vertex has equal red and blue degrees in $H \triangle C$. Pairing red and blue incidences at each vertex decomposes $E(H \triangle C)$ into edge-disjoint closed alternating trails.

- **Short alternating closed trail ($s \in \{2, 3\}$):** If some closed alternating trail has $4$ or $6$ distinct edges, swap its $s$ red edges for its $s$ blue edges in $H$. Every vertex retains degree $2$ (even if visited twice by the trail), giving a $2$-factor $T$ with $\beta(H, T) = s$ and target gain $g = k - \beta(T, C) = s$. Deleting $s$ edges from the Hamiltonian cycle $H$ leaves $s$ paths (counting isolated vertices), so $T$ has $t \le s$ components.

- **Admissible $5$-edge window:** Otherwise, every closed alternating trail has at least $8$ edges (a $2$-edge alternating closed trail would force the same physical edge in both colors). Read $7$ distinct consecutive edges starting with a red edge, with vertex sequence $v_1, \ldots, v_8$. Look for a $5$-edge alternating window starting at $v_1$ or $v_3$ with distinct endpoints. If $v_1 = v_6$ and $v_3 = v_8$, reverse the $5$-edge closed subtrail from $v_1$ to $v_6$: colors continue to alternate, and the third vertex becomes $v_4 \ne v_3 = v_8$. Either way, we obtain an alternating $5$-edge window $u, v, w, x, y, z$ ($uv, wx, yz \in H \setminus C$; $vw, xy \in C \setminus H$) with $u \ne z$. Internal vertex repetitions are allowed.

Form the spanning subgraph

```math
D = H - \{uv, wx, yz\} + \{vw, xy\}.
```

Each internal occurrence in the window loses one incidence and gains one, leaving $d_D(u) = d_D(z) = 1$ and $d_D(a) = 2$ for all $a \notin \{u, z\}$. Thus $D$ consists of a simple path $L$ from $z$ to $u$ together with companion cycles. Since deleting $3$ edges from $H$ creates $3$ components before the two insertions, $D$ has at most $3$ components, preserves all of $H \cap C$, and adds $2$ blue edges.

---

## 3. Closure into a $2$-factor, including the single-edge tail

**Case 3a ($|V(L)| \ge 3$).** If $uz \in E(G)$, insert $uz$ directly to obtain a $2$-factor $T$ with $r = \beta(H, T) \le 3$, $t \le 3$, and $g \ge 2$. Otherwise, orient $L$ from $z$ to $u$, add the **virtual** successor $\sigma(u) = z$, and orient each companion cycle. For the resulting bijection $\sigma$,

```math
|N(u) \cap \sigma^{-1}(N(z))| \ge d(u) + d(z) - (n - 1) \ge 1,
```

since $u$ is absent from both sets (as $uu, zz \notin E(G)$). Pick $j \in N(u) \cap \sigma^{-1}(N(z))$ and let $\ell = \sigma(j)$. Since $uz \notin E(G)$, we have $j \ne z$ and $\ell \ne u$; irreflexivity excludes $j = u$ and $\ell = z$. Hence $j\ell$ is a physical edge of $D$. Deleting $j\ell$ and inserting $uj, z\ell$ yields a $2$-factor $T$: if $j\ell \in L$, the remaining arcs $z \ldots j$ and $\ell \ldots u$ close together; if $j\ell$ lies on a companion cycle, the path $\ell \ldots j$ closes through $L$. Neither inserted edge can already belong to $D$ (in $L$ that would force $\ell = u$ or $j = z$; across distinct components both are new). Thus $T$ is a $2$-factor with $r \le 4$, $t \le 3$, and at most one target edge ($j\ell$) lost, so $g \ge 1$.

**Case 3b ($|V(L)| = 2$, i.e. $L = zu$).** Since $C$ is connected and $|V(L)| = 2 < n$, choose an edge $sh \in E(C)$ with $s \in \{u, z\}$ and $h$ in a companion cycle $Q$ of $D$. At $h$, some edge $hb \in E(Q) \setminus E(C)$ exists because $C$ already uses $sh$. Replacing $hb$ by $sh$ merges $L$ and $Q$ into a simple path $L'$ of order $2 + |V(Q)| \ge 5$, reduces the component count to at most $2$, and adds a third blue edge ($sh \in C \setminus H$ since $D$ already contained $H \cap C$ and $s$ has no $H$-edge to $Q$) without losing any edge of $C$. Applying Case 3a to $L'$ produces a $2$-factor $T$ with $r \le 4$ (direct) or $r \le 5$ (re-gluing), $t \le 2$, and $g \ge 3$ or $g \ge 2$ respectively.

---

## 4. Reconnection under the exact Dirac condition

Fix the target cycle $C$. Let $T$ be a $2$-factor of $G$ with $t \ge 2$ components. Choose $vw \in E(C)$ joining two distinct cycles $P, Q$ of $T$, and choose edges $va \in E(P) \setminus E(C)$ and $wb \in E(Q) \setminus E(C)$ (existing since $C$ uses $vw$). Orient the cycles of $T$ so that its successor permutation $\rho$ satisfies $\rho(a) = v$ and $\rho(w) = b$. Set $Y = \rho(N(a)) \cap N(b)$. For any $y \in Y$, write $x = \rho^{-1}(y)$, so $ax, by \in E(G)$ and $xy \in E(T)$. This sharpens Lemma 3 of [Kleer–Patel–Stroh (*EJC* 27(4), 2020, pp. 7–9)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p29/pdf/#page=7) down to exact $\delta(G) \ge \lceil n/2 \rceil$ by resolving the empty-intersection equality case $Y = \varnothing$:

| Case | Remove from $T$ | Insert into $T$ | Drop in cycle count |
| --- | --- | --- | ---: |
| $y = \rho(v)$ | $vy, wb$ | $yb, vw$ | $1$ |
| $y = w$ | $av, xw$ | $ax, vw$ | $1$ |
| $y = a$ or $y = \rho(b)$ | $av, wb$ | $ab, vw$ | $1$ |
| Other $y \in P \cup Q$ | $av, wb, xy$ | $vw, ax, by$ | $1$ |
| $y$ in a third cycle $R$ | $av, wb, xy$ | $vw, ax, by$ | $2$ |
| $Y = \varnothing$ | $av, wb$ | $aw, bv$ | $1$ |

In the first five rows, $vw \in E(C) \setminus E(T)$ is inserted and at most one edge of $C$ (possibly $xy$ or $vy$ or $xw$) is removed, while $av, wb \notin E(C)$; hence $\beta(T', C) \le \beta(T, C)$.

When $Y = \varnothing$, we have $d(a) + d(b) \le n$. Dirac’s bound forces $n$ even, $d(a) = d(b) = n/2$, and complementarity:

```math
\mathbf{1}_{aj \in E(G)} + \mathbf{1}_{b\rho(j) \in E(G)} = 1 \qquad \text{for every } j \in V(G).
```

Evaluating at $j = a$ (where $aa \notin E(G)$) gives $bv \in E(G)$; evaluating at $j = w$ (where $b\rho(w) = bb \notin E(G)$) gives $aw \in E(G)$. Both edges cross between $P$ and $Q$, merging them into a single cycle with $\beta(T, T') = 2$; since $av, wb \notin E(C)$, we again have $\beta(T', C) \le \beta(T, C)$.

Iterating at most $t - 1$ times reaches a Hamiltonian cycle $J$ with $\beta(T, J) \le 3(t - 1)$ and $\beta(J, C) \le \beta(T, C)$.

---

## 5. Budget table and global induction

Let $T$ be the $2$-factor before reconnection, with $r = \beta(H, T)$, $t$ components, and net target gain $g = k - \beta(T, C)$.

| Branch | $r$ | $t$ | $g$ | $r + 3(t - 1)$ |
| --- | ---: | ---: | ---: | ---: |
| Short alternating trail ($s \in \{2, 3\}$) | $s$ | $\le s$ | $s$ | $\le 5$ ($s=2$), $\le 9$ ($s=3$) |
| Window, direct closure | $\le 3$ | $\le 3$ | $\ge 2$ | $\le 9$ |
| Window, re-gluing closure | $\le 4$ | $\le 3$ | $\ge 1$ | $\le 10$ |
| Elongation ($L = zu$), direct closure | $\le 4$ | $\le 2$ | $\ge 3$ | $\le 7$ |
| Elongation ($L = zu$), re-gluing closure | $\le 5$ | $\le 2$ | $\ge 2$ | $\le 8$ |

In every case $\beta(H, J) \le \beta(H, T) + \beta(T, J) \le r + 3(t - 1) \le 10$ and $\beta(J, C) \le k - g \lt k$.

By strong induction on $k = \beta(H, C)$: for $k \le 10$, Theorem A connects any prescribed openings of $H$ and $C$. For $k > 10$, fix an opening of $J$; Theorem A connects the prescribed opening of $H$ to that opening of $J$, and the induction hypothesis on $\beta(J, C) \lt k$ connects **that same opening of $J$** to the prescribed opening of $C$. For arbitrary Hamiltonian paths $p, q$, apply Lemma B2 to each and invert the final backbite after connecting their cycle openings.

For small orders: $n = 1$ has a unique path; $n = 2$ forces $K_2$ (unique undirected path); $n = 3$ forces $K_3$, where B1 and B2 already apply.

---

## 6. Closure of the local hypothesis (Theorem A)

Removing $H \setminus C$ from $H$ decomposes $H \cap C$ into $k$ maximal common paths (blocks) of independent lengths $p_0, \ldots, p_{k-1} \ge 1$, with $C \setminus H$ matching their $2k$ physical degree slots. For $k = 0$, Lemma B1 connects all openings; $k = 1$ is impossible in a simple graph. For $2 \le k \le 10$, the doubly audited census ([AUDIT.md](AUDIT.md)) and analytic transport theorem ([TRANSPORT.md](TRANSPORT.md)) resolve every physical pair across all $206$ $D_k$-canonical masks and all $(p_0, \ldots, p_{k-1}) \in \mathbb{Z}_{\ge 1}^k$ via:
- Stage 1 seam-pair filters (monotone $2$-step or $1$-step closure),
- Stage (c) simple alternating $2r$-circuits ($2 \le r \le k - 4$, $\le 2$ components),
- pure-support routes and bridges ($m \le 2$), and
- $56$ Two-Star Dirac counting domains ($14{,}451$ occupancy masks),

each reducing strictly to $\beta' \lt k$, so the finite induction $k = 0 \to 2 \to \cdots \to 10$ terminates before any call to global descent. $\blacksquare$

# Kazazi’s backbite reconfiguration conjecture (Conjecture 7.8)

**Proved with exact computational certificates and partial Lean 4 formalization.** In every finite simple graph $G$ on $n \ge 1$ vertices satisfying Dirac’s minimum-degree condition $\delta(G) \ge \lceil n/2 \rceil$, any two undirected Hamiltonian paths are connected by backbite moves; equivalently, the backbite reconfiguration graph $R(G)$ is connected. This resolves Conjecture 7.8 of [Albi Kazazi (`arXiv:2610.05068v1`, §§1 and 7)](https://arxiv.org/html/2610.05068v1).

The proof splits cleanly into two acyclic parts:
1. **Analytic global descent ($\beta > 10$, written and 100% Lean-verified):** reduces connectivity of $R(G)$ for arbitrary finite simple Dirac graphs (both parities, under exact $\delta(G) \ge \lceil n/2 \rceil$) to the local $10$-switch theorem ($\beta(H, C) \le 10$), via a $5$-edge alternating window, virtual-successor closure with blue-seam elongation for single-edge tails, and a sharpened Kleer–Patel–Stroh reconnection lemma covering the empty-intersection equality case $Y = \varnothing$.
2. **Computer-assisted local base ($\beta \le 10$, doubly audited):** covers all $4{,}051{,}960{,}819$ physical seam pairs across all $206$ $D_k$-canonical singleton-mask classes for $2 \le k \le 10$, lifted to arbitrary independent block lengths $(p_0, \dots, p_{k-1}) \in \mathbb{Z}_{\ge 1}^k$ by an analytic degree-$2$ separator transport theorem and $56$ Two-Star Dirac counting domains ($14{,}451$ occupancy masks).

**Lean status (`🟢` Partial — computer-assisted proof).** Across $28$ strict Lean 4 (`v4.35.0` + Mathlib) modules with zero `sorry`, zero custom axioms, zero `native_decide`, and only `[propext, Classical.choice, Quot.sound]`, Lean unconditionally proves:
- the complete global descent `Kazazi.kazazi_conjecture_7_8_of_local : LocalTheorem10 → ∀ G, IsDirac G → Connected (R(G))` (including trivial orders $n \le 3$, Lemmas B1–B2, $2$-factor decomposition, alternating windows, closure, and sharpened KPS reconnection);
- the full local analytic machinery: base cases $\beta \in \{0, 1\}$, route/bridge inductive descent, block decomposition and $D_k \times \{H \leftrightarrow C\}$ symmetry, degree-$2$ contraction and subdivision transport across marked gaps, Stage 1 (`localCertificate_of_sufficientPair`) and Stage (c) (`stage_c_alternating_circuit`) filters, and end-to-end Two-Star physical realization (`exists_realized_candidate_with_layout`);
- the complete kernel-verified closure of Two-Star Domain 0 (`localCertificate_of_twoStarDomainZero`, all $28$ model payloads checked by `rfl`), the $4$-switch finite archive and squares (`KazaziFourSwitch`), and an executable Lean check accepting all $56$ Two-Star domains and $14{,}451$ occupancy masks.

Full kernel dispatch of `LocalTheorem10` across all remaining finite certificates for $2 \le k \le 10$ remains open in Lean and is actively tracked on `research`.

- [Written proof (global descent §§1–6)](PROOF.md) · [Original Portuguese manuscript](review/MANUSCRITO.md)
- [Analytic transport theorem & Two-Star counting](TRANSPORT.md) · [Original Portuguese text](review/TRANSPORTE.md)
- [Independent computational audit & reproducibility](AUDIT.md) · [Original Portuguese audit](review/AUDITORIA_LOCAL.md)
- [Lean 4 formalization scope and receipt](FORMALIZATION.md) · [Lean status log](lean/LEAN_STATUS.md)
- [Reproducible review suite](review/) · [Lean 4 modules](lean/)

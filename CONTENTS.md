# Mathematical conjectures: catalogue of results

[Home](README.md) · [Lean status](docs/lean-status.md) · [Rigor & methodology](METHODOLOGY.md) · [History](HISTORY.md)

Each entry links to the mathematical argument and its accompanying checks. Claims below retain the exact scope stated in their notes; formalization status is tracked separately in [docs/lean-status.md](docs/lean-status.md).

---

## Resolved conjectures

- **Kazazi’s backbite reconfiguration conjecture (Conjecture 7.8, `arXiv:2610.05068v1`).** In every finite simple graph $G$ on $n \ge 1$ vertices with minimum degree $\delta(G) \ge \lceil n/2 \rceil$, any two undirected Hamiltonian paths are connected by backbite moves (equivalently, $R(G)$ is connected). The proof combines an analytic global descent ($\beta > 10$, **100% Lean-verified** as `Kazazi.kazazi_conjecture_7_8_of_local`) with an analytic degree-$2$ separator transport theorem and a doubly audited finite census covering all $4{,}051{,}960{,}819$ physical seam pairs across $206$ $D_k$-canonical masks for $2 \le k \le 10$ and $56$ Two-Star Dirac counting domains ($14{,}451$ occupancy masks). Lean 4 (`v4.35.0` + Mathlib, $28$ modules, zero `sorry`/custom axioms/`native_decide`) verifies the complete global descent, the full local analytic reduction (blocks, $D_k$ symmetry, contraction/subdivision transport, Stage 1 & Stage (c) filters, Two-Star physical realization), Two-Star Domain 0 (`localCertificate_of_twoStarDomainZero`), and the $4$-switch finite archive (`KazaziFourSwitch`); full kernel dispatch of `LocalTheorem10` across all remaining $k \le 10$ certificates remains open. [Landing page](results/kazazi-backbite-reconfig/) · [Written proof](results/kazazi-backbite-reconfig/PROOF.md) · [Transport](results/kazazi-backbite-reconfig/TRANSPORT.md) · [Audit](results/kazazi-backbite-reconfig/AUDIT.md) · [Lean receipt](results/kazazi-backbite-reconfig/FORMALIZATION.md).

---

## Partial results on open problems

- **Erdős #287 (Egyptian fractions with gaps $\le 2$).** Open. Establishes the exact window $(b+1)/e^2 \lt a \lt b/e + 1$, unconditional boundary shrinking, small-prime impossibility, and a conditional reduction to `LinearPrimeCollisionHyp`. Exact Rust `u128` verification finds $0$ counterexamples for all $b \le 10^8$ (`0.61 s`), and Lean 4 verifies the equivalence, sharpness $\{2, 3, 6\}$, $\max\text{-gap} \ge 2$, general $p$-adic engine, certificate up to $b \le 20{,}000$, and conditional reduction. [Landing page](problems/erdos-287/README.md) · [Lean status](problems/erdos-287/LEAN.md).

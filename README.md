# Conjectures Lab

Mathematical proofs, partial results, reproducible computational audits, and Lean 4 formalizations for open mathematical conjectures in combinatorics, graph theory, and number theory.

**Language:** **English** · [Português](pt/README.md)

[Full catalogue](CONTENTS.md) · [Lean status](docs/lean-status.md) · [Rigor & methodology](METHODOLOGY.md) · [History](HISTORY.md)

## Results

| Problem | Lean verification status | Problem | Lean verification status |
| :--- | :---: | :--- | :---: |
| **1.** [Kazazi’s backbite reconfiguration conjecture (Conjecture 7.8)](results/kazazi-backbite-reconfig/) | 🟢 | | |

**Verification status legend (aligned with `solved-conjectures`):**
- `✅` Full Lean 4 verification (zero `sorry`, zero custom axioms, zero `native_decide`).
- `🟢` Partial Lean 4 verification with a doubly audited computer-assisted proof.
- `🟡` Partial Lean 4 verification of a written proof.
- `⬜` Written proof / reproducible checks without Lean 4 verification.

## Partial results on open problems

| Problem | Status | Scope & verification | Page |
| :--- | :---: | :--- | :--- |
| **Erdős #287** *(Egyptian fractions with gaps $\le 2$)* | 🟡 *(Open — conditional reduction + partial results)* | Exact window, unconditional boundary shrinking, small-prime impossibility, `LinearPrimeCollisionHyp` reduction, exact Rust `u128` verification up to $b \le 10^8$, and Lean 4 formalization up to $b \le 20{,}000$ | [Erdős #287](problems/erdos-287/README.md) |

## Collection layout

- **`results/<slug>/`** — Complete or computer-assisted resolutions with `README.md`, `PROOF.md`, `AUDIT.md`, `FORMALIZATION.md`, reproducible verification scripts, and Lean 4 modules.
- **`problems/<slug>/`** — Open-problem investigations and partial results (with Portuguese mirrors under `pt/`).
- **`docs/lean-status.md`** — Authoritative Lean 4 verification status and axiom-audit summary.
- **`CONTENTS.md`** — Full catalogue of results and exact scopes.
- **`HISTORY.md`** — Chronological log of collection updates.

## License

Code and documentation are released under the [MIT License](LICENSE).

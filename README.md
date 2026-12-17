# Shtuka-Crucible: Zero-Dependency Julia Certificates for `CP-121` (`F0.7a` / `F0.7b`)

Independent, reproducible pure-Julia exact-arithmetic certificates targeting the two lead open questions of [`JoseBrox/Absolute-shtukas-reverse-engineering`](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering) (base SHA `a1f3f5c73c7434c8e8534b1435222e2f887a1ea6`, through `CP-121`/`CP-122`), built and cross-model-audited with **[`Palette.jl`](https://github.com/Orcein-Labs/Palette)** (`v1.2.0`) on a 2014 Xeon E5-2699 v3.

**Zero external packages** — standard library Julia (`1.12+` / `1.13+`) only. All three certifiers run end-to-end in **~75 seconds** on a single CPU.

---

## Results at a Glance

### 1. Sharpening `CP121-T` Theorem (1) & Proving an Equal-Width Witness Barrier (`A1`–`A3`)
Upstream `CP121-T` (`product-prices.md`, Theorem (1)) establishes the two-packet mixed-column ordered comparison at $C_{4/3}$ ($\gamma = 4/3 \approx 1.3333$, entropy coefficient $\gamma^{-1} = 3/4$) and leaves $C_2$ ($\gamma = 2$) open.

- **Theorem A1 (Constructive Improvement to $C_{1.796367}$, relative to upstream `CP121-P`/`CP121-T`):**
  1. Retaining the exact Takagi concave majorant of `CP121-P` (instead of relaxing $\widehat\Phi \le H/2$ before the 2D sum) immediately sharpens `CP121-T` Theorem (1) from $C_{4/3}$ to **$C_{1.782373}$** ($c_2 = \frac{89\log 2}{1728\,H(35/6912)} = 1.12209948$).
  2. Introducing new **Doubled-Dual unimodular `CP121-P` witnesses** $S_6, S_{10}, S_{12}$ (entries in $\{-1,0,1\}$, exact palindromic `Rational{BigInt}` Gram–Schmidt spectra) with **Multi-Witness Convex Averaging & Phase-Shift Cancellation** sharpens this further to:
     - 2-witness ($\tfrac{4}{5} B_2 + \tfrac{1}{5} S_6$): **$c_2 \le 1.11565957 \implies \gamma \ge 1.79266153$**
     - 3-witness ($\tfrac{687}{1000} B_2 + \tfrac{3}{50} S_{10} + \tfrac{253}{1000} S_{12}$): **$c_2 \le 1.11335779 \implies \gamma \ge 1.79636771$**
     - In the $\gamma^{-1}$ convention, this closes **$77.33\%$** of the $4/3 \to 2$ gap — **$88.96\%$** of the equal-width barrier gap below, and **$97.35\%$** of the Weyl benchmark (`1.813495`).
- **Theorem A2 (Binary Down-Set Sharpness):** Exact 2D down-set DP on discrete oscillating $L_m$ ($m = 4\dots 10$) climbs to $1.1122 \to 1.12209948$, confirming binary down-set structure alone does not beat $C_{1.782373}$.
- **Theorem A3 (Equal-Width Bin-Orthogonal Matroid Barrier $\gamma \le 1.877295 < 2$):** Via Parseval–Cauchy–Binet on $\mathbf{T}^r$ and ordered-base counting ($|\mathcal B(M_k)| \ge \max((q/k)^k, (q/(q-k))^{q-k})$), **every** equal-width, strictly bin-orthogonal scalar-specialization `CP121-P` witness — and every convex mixture of them — satisfies
  $$c_2 \ge 1.0653631601\dots \implies \gamma \le 1.8772941236\dots < 2.$$
  Reaching $C_2$ therefore requires leaving equal-width bin-orthogonal `CP121-P` witnesses (e.g., unequal bin widths, non-bin-orthogonal witnesses, or a direct joint two-packet volume argument).

### 2. Hilbert-Free 16-Letter Modular-Lattice Obstruction & Sharp 15-Frame Boundary (`B1`–`B2`)
Upstream `CP-121` Priority #1 asks to amalgamate the incompatible 16-letter frames $12|34$, $13|24$, $14|23$ over their shared bit flags.

- **Theorem B1 (6-Line Modular-Lattice / Ingleton No-Go — Zero Hilbert Space, Zero Diagonal Bits):** Across just two frames ($12|34$ and $13|24$), **no** single-subspace modular-lattice map $P \mapsto V(P)$ with $\operatorname{rk}(V(P)) = H(P)$ satisfies refinement, pairwise independence, and three $S_{16}$ pair symmetries: Ingleton forces
  $$0 \ge 2s - \tfrac{3}{2} = +0.1225562489\dots > 0 \qquad (s = H_{\rm bin}(1/4)/\log 2).$$
  This explains structurally why the released Lean 4 target `BinaryGaussianModel` (`v827334` in `M44547`) cannot collapse to single modular submodules of dimension $H(P)$ and requires continuous $\mathbf{R}$-indexed filtrations.
- **Exact Sharp Boundary ($\mathbf{Q}^{40}$, All 15 Frames):** Dropping the three-class $C$ marks restores exact realizability — we exhibit an explicit `Rational{BigInt}` graphic representation in $\mathbf{Q}^{40}$ realizing **all 60 $C$-free partitions across all 10 $K_5$ triangles / all 15 frames of `CP113-X §5`** (`1,770` pairs, `70` refinements, `770` independent pairs, all `13` $S_{16}$ orbits exact).
- **Theorem B2 (Disjoint-Support Extension Obstruction):** A 1-line Hilbert-free check (`Q = B_2 \wedge C_{13,1,0} \ge U_{12,2}`, disjoint supports, defect $+s/4 = +0.20281953 > 0$) obstructs extending the `CP112-X §4` / `CP121-X §2` pairing law to full $S_{16}$ even inside `v827334`, alongside a sampled non-PSD pair-functional benchmark checked to `1.7e-77` in 256-bit `BigFloat`.

---

## Reproduce Everything (~75 Seconds Total, Zero External Packages)

```bash
julia certifiers/certify_frontier_a_multiwitness.jl   # ~59s | 512-bit A1 (gamma >= 1.79266, 1.796367)
julia certifiers/certify_frontier_a_barriers.jl       #  ~4s | A2 down-sets + A3 barrier (gamma <= 1.877295)
julia certifiers/certify_frontier_b_noncommuting.jl   # ~14s | B1 6-line no-go + Q^40 60-partition 15-frame realization + B2
```

All three scripts have been independently re-executed (exit `0`, bit-exact output match) and verified against an independent base-Julia `Rational{BigInt}` and 256-bit `BigFloat` probe. Full derivations, scopes, and explicit caveats live in [PROOF_NOTES.md](PROOF_NOTES.md).

---

## Honest Scope & Caveats
- **A1** is conditional on upstream `CP121-P §§1, 3` and `CP121-T §§2–3, 6`. The gap between `1.7964` and `1.8773` remains open.
- **A3** rules out equal-width, strictly bin-orthogonal scalar-specialization `CP121-P` witnesses (not all conceivable routes to $C_2$).
- **B2 Part 3** (the non-PSD pair-functional matrix) is sampled numerical consistency (`1.7e-77` in 256-bit `BigFloat` across sampled angles and representative partitions), not a full filtration construction.
- No third-party Lean source files are mirrored in this repository; public sources are cited only.

## License
MIT — see [LICENSE](LICENSE).

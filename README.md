# Mehler–Hardy Domain Obstruction for the Null-Cone Gravitational Clock

Companion note and verification scripts for Venkatesa Chandrasekaran, *An algebraic quantization of gravity from the null cone* (`arXiv:2611.34924`).

- Author: Igor M. Zhuk ([ORCID 0009-0003-1670-8388](https://orcid.org/0009-0003-1670-8388))
- Hexagon: [hexagon:2611.01362v1](https://hexagonmath.org/abs/2611.01362v1) ([PDF](https://hexagonmath.org/pdf/2611.01362v1))
- Zenodo: [doi:10.5281/zenodo.24653684](https://doi.org/10.5281/zenodo.24653684)
- Related Theoretical Monographs (`DOT`): [Part I — hexagon:2612.00140v1](https://hexagonmath.org/abs/2612.00140v1) ([PDF](https://hexagonmath.org/pdf/2612.00140v1)) · [Part II — hexagon:2612.00141v1](https://hexagonmath.org/abs/2612.00141v1) ([PDF](https://hexagonmath.org/pdf/2612.00141v1)) · [DOTheory](https://github.com/Nondual-Observer/DOTheory)
- License: CC BY 4.0

## Summary

1. **Domain collapse of eq. (4.68).** From eq. (A.14), $\varrho_S^2$ Poisson-commutes with all $\lambda$-independent observables, so the noncommutativity in eq. (4.68) lies between $\widehat{\Xi}_y(v_1)$ and $\widehat{\Xi}_y(v_2)$ at distinct radial cuts $v_1 < v_2$. At any fixed finite mode resolution $K$, Mehler's kernel combined with $U(1)^K$ metaplectic Fresnel reduction and Hardy's uncertainty principle yields a threshold $\Delta_K^{\mathrm{Fresnel}}(\theta_1,\theta_2) > 1$ implying $\mathrm{Dom}(e^{\widehat{\Xi}_1/2}) \cap \mathrm{Dom}(e^{\widehat{\Xi}_2/2}) = \{0\}$, hence $M = \overline{\mathrm{Dom}(Q)} = \{0\}$ and $\Psi_L = 0$. On the unmodified radial sine basis of `arXiv:2611.34924` (eqs. (4.66), (A.26), (D.88)), 256-bit arithmetic gives $\Delta_K^{\mathrm{Fresnel}} > 1$ for any fixed angular cell area once sufficiently high radial modes are included (and at $K = 1$ for $s_{\mathrm{cell}} \le 2$).
2. **Log-Berezin–Toeplitz regularization.** Replacing the radial integral of exponentials by a single Berezin–Toeplitz generator $\widehat{G}_a \ge 0$ per angular cell restores $M = \mathcal{K}_{\mathscr A}$, preserves the classical limit $O(\hbar)$ and the Raychaudhuri bound eq. (5.2c), and keeps the hypotheses of Section 5.1 intact at fixed cutoff $K_a \ll s$. Continuum zero-point renormalization ($K_a \to \infty$) remains open.
3. **Boost-extension invariance.** By a multiplicative-domain argument, every state extension $\omega$ of $\omega_{\mathscr A}$ satisfies $\omega(\alpha_\eta(X)) = \omega(X)$, confining potential Kadison–Singer non-uniqueness to the boost fixed-point subalgebra $\mathcal{A}^\alpha$.

## Files

- `null_cone_clock_hardy_obstruction.pdf` — 12-page preprint.
- `null_cone_clock_hardy_obstruction.tex` — LaTeX source.
- `verification/160_lab_second_red_audit_multimode_hardy_and_berezin_toeplitz.jl` — 256-bit `BigFloat` sine-basis $\Delta_K^{\mathrm{Fresnel}}$ tables, Berezin–Toeplitz positivity and $\hbar \to 0$ checks, discrete area bound, and anomaly arithmetic (Julia stdlib only).
- `verification/159_lab_mehler_hardy_footnote16_and_footnote17_exact_audit.jl` — 1-mode Mehler–Hardy phase boundary and $2\times 2$ boost-extension illustration.
- `verification/OurQG_V1_NullCone_Gravity_And_Matter.lean` — zero-import Lean 4.36.0 file checking 13 finite arithmetic/inductive identities (functional analysis is proved in the PDF, not formalized in Lean).

## Reproduce

```bash
cd verification
lean OurQG_V1_NullCone_Gravity_And_Matter.lean
julia 159_lab_mehler_hardy_footnote16_and_footnote17_exact_audit.jl
julia 160_lab_second_red_audit_multimode_hardy_and_berezin_toeplitz.jl
```

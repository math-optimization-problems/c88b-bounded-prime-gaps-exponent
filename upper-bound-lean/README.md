# PrimeGapsC88b: Certified Upper Bound `3807236/1000000 = 3.807236` on the Bounded Prime-Gap Exponent (`C_88b`)

This directory contains a self-contained Lean 4.36.0 (+ Mathlib v4.36.0) formalization proving `solution`: all exact rational parameter inequalities required by the Baker–Irving, Polymath8a, and Stadlmann Harman-sieve prime-minorant construction at `ω = 632911/50000000`, `θ = 13132911/25000000`, together with exact closed-form 4-dimensional Lebesgue integral upper bounds over the two Buchstab remainder polytopes (`Region11` and `Region13Exact`), certifying

$$\frac{2}{\theta (1 - c_1)} < \frac{3807236}{1000000} < \frac{38075}{10000}.$$

The formalization uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Statement

At the rational parameter tuple
- `ω = 632911 / 50000000`, `θ = 1/2 + 2ω = 13132911 / 25000000`, `η = 8749 / 625000`,
- `ξ₁ = 846519 / 2500000`, `ξ₂ = 4050631 / 10000000`, `ξ₃ = 506329 / 1250000`,
- `λ = 1 - 2ξ₂ = 949369 / 5000000`, `ζ = 1 - ξ₁ - ξ₂ = 2563293 / 10000000`,

let `coord5 x : Fin 5 → ℝ` extend `x : Fin 4 → ℝ` by `x₄ = 1 - ∑_{i < 4} x_i`, and let `integrand5 x = ENNReal.ofReal (1 / ∏_{i : Fin 5} coord5 x i)`.

The theorem `solution` in `Solution.lean` establishes:
1. All strict rational inequalities of Baker–Irving (2017) Lemma 5, Stadlmann (2025) Proposition 1, Polymath8a (2014) Theorem 2.8(v), the continuity matching `ξ₂ ≤ ξ₃`, and all Buchstab decomposition conditions of Stadlmann (2025) Lemmas 7, 10, 11, and 13.
2. Finiteness of the 4-dimensional Lebesgue integrals `I₁₁ = ∫⁻ x in Region11, integrand5 x` and `I₁₃ = ∫⁻ x in Region13Exact, integrand5 x`, together with `c₁ = I₁₁.toReal + I₁₃.toReal < 1` and
   $$\frac{2}{\theta (1 - c_1)} < \frac{3807236}{1000000} < \frac{38075}{10000}.$$

## Proof Architecture

`Solution.lean` does not import `Challenge.lean` and assembles three modules:

1. **Canonical Definitions (`C88b.Defs`)**: Mirrors `Challenge.lean` verbatim (`omegaCert`, `thetaCert`, ..., `coord5`, `integrand5`, `Region11`, `Region13Exact`, `HypothesesStatement`, `TargetStatement`).
2. **Rational Parameter Verification (`C88b.Hypotheses`)**: Proves `hypotheses_hold` over `ℝ`.
3. **Closed-Form Polytope Measure Proof (`C88b.PolytopeVolume`, `Solution`)**:
   - Proves the exact algebraic denominator lower bound `λ⁴(1 - 4λ) ≤ ∏_{i : Fin 5} a_i` on `{a_i ≥ λ, ∑ a_i = 1}`.
   - Rescales `a_i = λ + s u_i` (`s = 1 - 5λ`), mapping `a_i + a_j < ξ₂` identically to `u_i + u_j < 1/2` with Jacobian `s⁴`.
   - Decomposes the rescaled `Region11` and `Region13Exact` into `4` and `20` unimodular simplex-permutation images (`|det| = 1`) of the sorted fundamental cell `Cell0 = {v₀ ≥ v₁ ≥ v₂ ≥ v₃ ≥ v₄ ≥ 0, v₀ + v₁ < 1/2}`.
   - Proves `volume Cell0 ≤ ENNReal.ofReal (1 / 276480)` via a unimodular difference-coordinate map and exact 4-piece polynomial Fubini integration, yielding `c₁ < 1.825 × 10⁻⁶` and `2 / (θ (1 - c₁)) < 3807236 / 1000000`.

## Scope & Limitations

- All parameter inequalities, denominator bounds, unimodular change-of-variables lemmas, and 4D Lebesgue integral upper bounds are verified unconditionally inside Lean 4.36.0 under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The analytic number theory equidistribution theorems (Type I, II, III) and Maynard–Tao sieve reduction to bounded gaps between `m` primes are cited peer-reviewed literature context and are not re-proved in Lean.
- The upper bound $C_{88b} < 3.807236$ does not determine the exact infimum exponent.
- Machine-checked by Lean 4.36.0 and independent kernels (`lake comparator`, `con-ron`, `nanoda_bin`).

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).

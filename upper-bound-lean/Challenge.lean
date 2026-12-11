module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
Canonical definitions for the bounded prime-gap exponent upper-bound certificate
(`C_88b < 3807236/1000000 = 3.807236`) over Mathlib `ℝ` and `MeasureTheory.volume`.
-/

namespace PrimeGapsC88b

open MeasureTheory

noncomputable section

/-- Smooth-moduli equidistribution shift `ω = 632911 / 50000000 < 1 / 79`. -/
def omegaCert : ℝ := (632911 : ℝ) / 50000000

/-- Exponent of distribution `θ = 1 / 2 + 2 * ω = 13132911 / 25000000`. -/
def thetaCert : ℝ := (1 : ℝ) / 2 + 2 * omegaCert

/-- Baker-Irving Type I auxiliary parameter `η = (1200 * ω - 14) / 85 = 8749 / 625000`. -/
def etaCert : ℝ := (1200 * omegaCert - 14) / 85

/-- Type I exponent cutoff `ξ₁ = 846519 / 2500000`. -/
def xi1Cert : ℝ := (846519 : ℝ) / 2500000

/-- Type II lower exponent cutoff `ξ₂ = 4050631 / 10000000`. -/
def xi2Cert : ℝ := (4050631 : ℝ) / 10000000

/-- Type III upper exponent cutoff `ξ₃ = 506329 / 1250000`. -/
def xi3Cert : ℝ := (506329 : ℝ) / 1250000

/-- Harman sieve lower factor cutoff `λ = 1 - 2 * ξ₂ = 949369 / 5000000`. -/
def lamCert : ℝ := 1 - 2 * xi2Cert

/-- Harman sieve auxiliary cutoff `ζ = 1 - ξ₁ - ξ₂ = 2563293 / 10000000`. -/
def zetaCert : ℝ := 1 - xi1Cert - xi2Cert

/-- Target upper bound `3807236 / 1000000 = 3.807236`. -/
def boundCert : ℝ := (3807236 : ℝ) / 1000000

/-- Reference upper bound `38075 / 10000 = 3.8075`. -/
def priorBound : ℝ := (38075 : ℝ) / 10000

/-- Five-coordinate simplex completion `(x₀, x₁, x₂, x₃, 1 - ∑ xᵢ)` of `x : Fin 4 → ℝ`. -/
def coord5 (x : Fin 4 → ℝ) : Fin 5 → ℝ :=
  fun i => if h : i.1 < 4 then x ⟨i.1, h⟩ else 1 - ∑ j : Fin 4, x j

/-- Five-variable Harman sieve integrand `1 / ∏_{i : Fin 5} a_i` as an `ENNReal`. -/
def integrand5 (x : Fin 4 → ℝ) : ENNReal :=
  ENNReal.ofReal (1 / ∏ i : Fin 5, coord5 x i)

/-- Four-dimensional remainder region of Stadlmann (2025) Lemma 11 (`5`-prime Buchstab loss). -/
def Region11 : Set (Fin 4 → ℝ) :=
  {x |
    let a := coord5 x
    lamCert ≤ a 3 ∧ a 3 < a 2 ∧ a 2 < a 1 ∧ a 1 < a 0 ∧
    a 0 + a 1 < xi2Cert ∧ a 1 + a 2 + a 3 > 1 - xi2Cert ∧ a 3 < a 4}

/-- Four-dimensional remainder region `Υ₃*` of Stadlmann (2025) Lemma 13 (`all subset sums ∉ [ξ₂, 1 - ξ₂]`). -/
def Region13Exact : Set (Fin 4 → ℝ) :=
  {x |
    let a := coord5 x
    (∀ i : Fin 5, lamCert ≤ a i) ∧
    a 1 < a 0 ∧ a 1 < a 2 ∧ a 3 ≤ a 4 ∧
    ∀ S : Finset (Fin 5), (∑ i ∈ S, a i) ∉ Set.Icc xi2Cert (1 - xi2Cert)}

/-- Complete system of exact rational parameter inequalities for `[BI17]`, `[Pol14a]`, and `[Sta25]`. -/
def HypothesesStatement : Prop :=
  0 < omegaCert ∧ 79 * omegaCert < 1 ∧ 72 * omegaCert < 1 ∧
  (1 : ℝ) / 2 + (7 : ℝ) / 300 + (17 : ℝ) / 120 * etaCert = thetaCert ∧
  0 < etaCert ∧ etaCert < (2 : ℝ) / 95 ∧
  (199 : ℝ) / 600 + (119 : ℝ) / 240 * etaCert < xi1Cert ∧
  (1 : ℝ) / 4 + 12 * omegaCert < xi2Cert ∧ 32 * omegaCert < xi2Cert ∧
  xi3Cert < (4 : ℝ) / 9 - (28 : ℝ) / 9 * omegaCert ∧
  xi2Cert ≤ xi3Cert ∧
  xi2Cert / 2 < zetaCert ∧
  1 < 4 * zetaCert ∧
  xi2Cert < 1 - xi1Cert - xi2Cert / 2 ∧
  (1 : ℝ) / 10 < lamCert ∧
  1 - 4 * lamCert < zetaCert ∧
  xi2Cert < 3 * lamCert ∧
  1 < (4 : ℝ) / 3 * (1 - xi2Cert) + 2 * lamCert ∧
  1 < (1 - xi2Cert) + 3 * lamCert ∧
  1 - 3 * lamCert < 1 - xi2Cert ∧
  1 < 6 * lamCert ∧
  2 * (1 - 4 * lamCert) < 1 - xi2Cert ∧
  2 * xi1Cert + 3 * xi2Cert < 2 ∧
  xi1Cert + 9 * xi2Cert < 4 ∧
  1 < 2 * xi1Cert + xi2Cert ∧
  17 * xi2Cert < 7

/-- Complete formal specification of the `C_88b < 3807236/1000000` certificate over Mathlib `ℝ`. -/
def TargetStatement : Prop :=
  HypothesesStatement ∧
  (∫⁻ x in Region11, integrand5 x) ≠ ⊤ ∧
  (∫⁻ x in Region13Exact, integrand5 x) ≠ ⊤ ∧
  (let c1 : ℝ :=
     (∫⁻ x in Region11, integrand5 x).toReal +
     (∫⁻ x in Region13Exact, integrand5 x).toReal
   0 ≤ c1 ∧ c1 < 1 ∧ 2 / (thetaCert * (1 - c1)) < boundCert ∧ boundCert < priorBound)

end

end PrimeGapsC88b

/-- Target theorem for the `C_88b` bounded prime-gap exponent certificate. -/
theorem solution : PrimeGapsC88b.TargetStatement := by
  sorry

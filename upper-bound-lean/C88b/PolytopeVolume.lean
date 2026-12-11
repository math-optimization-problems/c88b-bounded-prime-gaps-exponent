module

public import C88b.Defs
public import C88b.Hypotheses
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
Closed-form 4-dimensional Lebesgue measure bounds for the Buchstab remainder
regions `Region11` and `Region13Exact` of `C_88b`:

1. Exact algebraic denominator lower bound `λ⁴ (1 - 4λ) ≤ ∏_{i : Fin 5} a_i`
   on `{a_i ≥ λ, ∑ a_i = 1}`.
2. Affine rescaling `a_i = λ + s u_i` (`s = 1 - 5λ = 10ξ₂ - 4`), mapping
   `a_i + a_j < ξ₂` identically to `u_i + u_j < 1/2` with Jacobian `s⁴`.
3. Unimodular simplex-permutation decomposition (`|det| = 1` via integer matrix
   inverses) covering the rescaled `Region11` by `4` copies and the rescaled
   `Region13Exact` by `20` copies of the sorted fundamental cell
   `Cell0 = {v₀ ≥ v₁ ≥ v₂ ≥ v₃ ≥ v₄ ≥ 0, v₀ + v₁ < 1/2}`.
4. Unimodular difference-coordinate map and 4-piece piecewise-polynomial Fubini
   integration proving `volume Cell0 ≤ ENNReal.ofReal (1 / 276480)`.
5. Assembly into `2 / (thetaCert * (1 - c₁)) < 3807236 / 1000000 < 38075 / 10000`.
-/

namespace PrimeGapsC88b

open MeasureTheory
open scoped Pointwise

noncomputable section

/-- Simplex rescaling factor `s = 1 - 5λ = 50631 / 1000000`. -/
private def sCert : ℝ := 1 - 5 * lamCert

/-- Denominator lower bound `λ⁴ (1 - 4λ)` on `{a_i ≥ λ, ∑ a_i = 1}`. -/
private def denomLB : ℝ := lamCert ^ 4 * (1 - 4 * lamCert)

private lemma sCert_pos : 0 < sCert := by
  unfold sCert lamCert xi2Cert; norm_num

private lemma lamCert_pos : 0 < lamCert := by
  unfold lamCert xi2Cert; norm_num

private lemma denomLB_pos : 0 < denomLB := by
  unfold denomLB lamCert xi2Cert; norm_num

/-- Sum of the five coordinates `coord5 x` is identically `1`. -/
private lemma coord5_sum (x : Fin 4 → ℝ) : ∑ i : Fin 5, coord5 x i = 1 := by
  rw [Fin.sum_univ_five]
  have h0 : coord5 x 0 = x 0 := rfl
  have h1 : coord5 x 1 = x 1 := rfl
  have h2 : coord5 x 2 = x 2 := rfl
  have h3 : coord5 x 3 = x 3 := rfl
  have h4 : coord5 x 4 = 1 - (x 0 + x 1 + x 2 + x 3) := by
    simp only [coord5, show ¬((4 : Fin 5).1 < 4) by decide, ↓reduceDIte, Fin.sum_univ_four]
  rw [h0, h1, h2, h3, h4]; ring

/-- Algebraic lower bound `λ⁴ (1 - 4λ) ≤ ∏_{i : Fin 5} a_i` for `a_i ≥ λ`, `∑ a_i = 1`. -/
private lemma prod_five_ge {a : Fin 5 → ℝ}
    (hge : ∀ i : Fin 5, lamCert ≤ a i) (hsum : ∑ i : Fin 5, a i = 1) :
    denomLB ≤ ∏ i : Fin 5, a i := by
  have hL : 0 ≤ lamCert := le_of_lt lamCert_pos
  have hd : ∀ i : Fin 5, 0 ≤ a i - lamCert := fun i => sub_nonneg.mpr (hge i)
  set d0 := a 0 - lamCert
  set d1 := a 1 - lamCert
  set d2 := a 2 - lamCert
  set d3 := a 3 - lamCert
  set d4 := a 4 - lamCert
  have hd0 : 0 ≤ d0 := hd 0
  have hd1 : 0 ≤ d1 := hd 1
  have hd2 : 0 ≤ d2 := hd 2
  have hd3 : 0 ≤ d3 := hd 3
  have hd4 : 0 ≤ d4 := hd 4
  have hds : d0 + d1 + d2 + d3 + d4 = 1 - 5 * lamCert := by
    have hs5 : a 0 + a 1 + a 2 + a 3 + a 4 = 1 := by
      simpa [Fin.sum_univ_five] using hsum
    dsimp only [d0, d1, d2, d3, d4]
    linarith
  have hprod : ∏ i : Fin 5, a i =
      (lamCert + d0) * (lamCert + d1) * (lamCert + d2) * (lamCert + d3) * (lamCert + d4) := by
    rw [Fin.prod_univ_five]
    dsimp only [d0, d1, d2, d3, d4]
    ring
  rw [hprod]
  have hdecomp :
      (lamCert + d0) * (lamCert + d1) * (lamCert + d2) * (lamCert + d3) * (lamCert + d4) -
        denomLB =
      lamCert ^ 3 * (d0*d1 + d0*d2 + d0*d3 + d0*d4 + d1*d2 + d1*d3 + d1*d4 + d2*d3 + d2*d4 + d3*d4) +
      lamCert ^ 2 * (d0*d1*d2 + d0*d1*d3 + d0*d1*d4 + d0*d2*d3 + d0*d2*d4 + d0*d3*d4 +
        d1*d2*d3 + d1*d2*d4 + d1*d3*d4 + d2*d3*d4) +
      lamCert * (d0*d1*d2*d3 + d0*d1*d2*d4 + d0*d1*d3*d4 + d0*d2*d3*d4 + d1*d2*d3*d4) +
      d0*d1*d2*d3*d4 := by
    unfold denomLB
    have h1 : lamCert ^ 4 * (1 - 4 * lamCert) = lamCert ^ 5 + lamCert ^ 4 * (d0 + d1 + d2 + d3 + d4) := by
      rw [hds]; ring
    rw [h1]; ring
  have hnn : 0 ≤ (lamCert + d0) * (lamCert + d1) * (lamCert + d2) * (lamCert + d3) * (lamCert + d4) - denomLB := by
    rw [hdecomp]
    positivity
  linarith

/-- Sorted fundamental cell `Cell0 = {v₀ ≥ v₁ ≥ v₂ ≥ v₃ ≥ v₄ ≥ 0, v₀ + v₁ < 1/2}` in `Fin 4 → ℝ`. -/
private def Cell0 : Set (Fin 4 → ℝ) :=
  {v |
    let c := coord5 v
    c 1 ≤ c 0 ∧ c 2 ≤ c 1 ∧ c 3 ≤ c 2 ∧ c 4 ≤ c 3 ∧ 0 ≤ c 4 ∧ c 0 + c 1 < (1 : ℝ) / 2}

/-- Rescaled Lemma 11 polytope in `u`-coordinates (`a_i = λ + s u_i`). -/
private def P11 : Set (Fin 4 → ℝ) :=
  {u |
    let c := coord5 u
    0 ≤ c 3 ∧ c 3 < c 2 ∧ c 2 < c 1 ∧ c 1 < c 0 ∧
    c 0 + c 1 < (1 : ℝ) / 2 ∧ c 0 + c 4 < (1 : ℝ) / 2 ∧ c 3 < c 4}

/-- Rescaled Lemma 13 polytope in `u`-coordinates (`all 10 pairs u_i + u_j < 1/2`). -/
private def P13 : Set (Fin 4 → ℝ) :=
  {u |
    let c := coord5 u
    (∀ i : Fin 5, 0 ≤ c i) ∧
    c 1 < c 0 ∧ c 1 < c 2 ∧ c 3 ≤ c 4 ∧
    ∀ i j : Fin 5, i ≠ j → c i + c j < (1 : ℝ) / 2}

/-- Zero-sum 5-vector extension `(x₀, x₁, x₂, x₃, -∑ xᵢ)` over `ℤ`. -/
private def extZeroZ (x : Fin 4 → ℤ) : Fin 5 → ℤ :=
  fun i => if h : i.1 < 4 then x ⟨i.1, h⟩ else -(∑ j : Fin 4, x j)

/-- Zero-sum 5-vector extension `(x₀, x₁, x₂, x₃, -∑ xᵢ)` over `ℝ`. -/
private def extZeroR (x : Fin 4 → ℝ) : Fin 5 → ℝ :=
  fun i => if h : i.1 < 4 then x ⟨i.1, h⟩ else -(∑ j : Fin 4, x j)

private lemma extZeroZ_sum (x : Fin 4 → ℤ) : ∑ i : Fin 5, extZeroZ x i = 0 := by
  rw [Fin.sum_univ_five]
  have h0 : extZeroZ x 0 = x 0 := rfl
  have h1 : extZeroZ x 1 = x 1 := rfl
  have h2 : extZeroZ x 2 = x 2 := rfl
  have h3 : extZeroZ x 3 = x 3 := rfl
  have h4 : extZeroZ x 4 = -(x 0 + x 1 + x 2 + x 3) := by
    simp only [extZeroZ, show ¬((4 : Fin 5).1 < 4) by decide, ↓reduceDIte, Fin.sum_univ_four]
  rw [h0, h1, h2, h3, h4]; ring

private lemma extZeroR_sum (x : Fin 4 → ℝ) : ∑ i : Fin 5, extZeroR x i = 0 := by
  rw [Fin.sum_univ_five]
  have h0 : extZeroR x 0 = x 0 := rfl
  have h1 : extZeroR x 1 = x 1 := rfl
  have h2 : extZeroR x 2 = x 2 := rfl
  have h3 : extZeroR x 3 = x 3 := rfl
  have h4 : extZeroR x 4 = -(x 0 + x 1 + x 2 + x 3) := by
    simp only [extZeroR, show ¬((4 : Fin 5).1 < 4) by decide, ↓reduceDIte, Fin.sum_univ_four]
  rw [h0, h1, h2, h3, h4]; ring

/-- Integer `4 × 4` matrix representing a simplex coordinate permutation `σ ∈ S₅`. -/
private def simplexPermMat (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => extZeroZ (Pi.single j 1) (σ i.castSucc)

private lemma simplexPermMat_mulVec (σ : Equiv.Perm (Fin 5)) (x : Fin 4 → ℤ) (i : Fin 4) :
    (simplexPermMat σ).mulVec x i = extZeroZ x (σ i.castSucc) := by
  simp only [Matrix.mulVec, dotProduct, simplexPermMat, extZeroZ]
  split_ifs with h
  · generalize (⟨(σ i.castSucc).1, h⟩ : Fin 4) = k
    rw [Fin.sum_univ_four]
    fin_cases k <;> simp
  · simp [Fin.sum_univ_four, Pi.single_apply]

private lemma simplexPermMat_mul_inv (σ : Equiv.Perm (Fin 5)) :
    simplexPermMat σ * simplexPermMat σ⁻¹ = 1 := by
  ext i j
  have h1 : (simplexPermMat σ * simplexPermMat σ⁻¹).mulVec (Pi.single j 1) i =
      (simplexPermMat σ * simplexPermMat σ⁻¹) i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← h1, ← Matrix.mulVec_mulVec, simplexPermMat_mulVec]
  have hinner : extZeroZ ((simplexPermMat σ⁻¹).mulVec (Pi.single j 1)) =
      fun k => extZeroZ (Pi.single j 1) (σ⁻¹ k) := by
    ext k
    by_cases hk : k.1 < 4
    · have hk' : k = (⟨k.1, hk⟩ : Fin 4).castSucc := by ext; rfl
      rw [hk']
      simp only [extZeroZ, Fin.val_castSucc, hk, ↓reduceDIte]
      exact simplexPermMat_mulVec σ⁻¹ (Pi.single j 1) ⟨k.1, hk⟩
    · have hk4 : k = 4 := by omega
      subst hk4
      simp only [extZeroZ, show ¬((4 : Fin 5).1 < 4) by decide, ↓reduceDIte]
      have hsum0 : ∑ m : Fin 5, extZeroZ (Pi.single j 1) (σ⁻¹ m) = 0 := by
        rw [Equiv.sum_comp σ⁻¹ (extZeroZ (Pi.single j 1))]
        exact extZeroZ_sum _
      rw [Fin.sum_univ_five] at hsum0
      have hsub : ∑ m : Fin 4, (simplexPermMat σ⁻¹).mulVec (Pi.single j 1) m =
          extZeroZ (Pi.single j 1) (σ⁻¹ 0) + extZeroZ (Pi.single j 1) (σ⁻¹ 1) +
          extZeroZ (Pi.single j 1) (σ⁻¹ 2) + extZeroZ (Pi.single j 1) (σ⁻¹ 3) := by
        rw [Fin.sum_univ_four]
        simp only [simplexPermMat_mulVec]; rfl
      rw [hsub]
      change -(extZeroZ (Pi.single j 1) (σ⁻¹ 0) + extZeroZ (Pi.single j 1) (σ⁻¹ 1) +
        extZeroZ (Pi.single j 1) (σ⁻¹ 2) + extZeroZ (Pi.single j 1) (σ⁻¹ 3)) =
        extZeroZ (Pi.single j 1) (σ⁻¹ 4)
      linarith
  rw [hinner]
  dsimp only
  have hinv_app : σ⁻¹ (σ i.castSucc) = i.castSucc := σ.symm_apply_apply i.castSucc
  rw [hinv_app, Matrix.one_apply]
  have h0 : extZeroZ (Pi.single j (1 : ℤ)) i.castSucc = (Pi.single j (1 : ℤ) : Fin 4 → ℤ) i := by
    simp only [extZeroZ, Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rw [h0, Pi.single_apply]

private lemma abs_det_simplexPermMat (σ : Equiv.Perm (Fin 5)) :
    |((simplexPermMat σ).map (Int.cast : ℤ → ℝ)).det| = 1 := by
  have hmul : (simplexPermMat σ).det * (simplexPermMat σ⁻¹).det = 1 := by
    rw [← Matrix.det_mul, simplexPermMat_mul_inv, Matrix.det_one]
  have hd : (simplexPermMat σ).det = 1 ∨ (simplexPermMat σ).det = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one hmul
  have hmap : ((simplexPermMat σ).map (Int.cast : ℤ → ℝ)).det = ((simplexPermMat σ).det : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det (simplexPermMat σ)).symm
  rw [hmap]
  rcases hd with h | h <;> simp [h]

/-- Linear part of the simplex permutation `σ ∈ S₅` on `Fin 4 → ℝ`. -/
private def simplexPermLin (σ : Equiv.Perm (Fin 5)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  Matrix.toLin' ((simplexPermMat σ).map (Int.cast : ℤ → ℝ))

/-- Affine simplex permutation `x ↦ (coord5 x (σ 0), ..., coord5 x (σ 3))`. -/
private def simplexPermAff (σ : Equiv.Perm (Fin 5)) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => coord5 x (σ i.castSucc)

/-- Constant offset of `simplexPermAff σ`. -/
private def simplexPermShift (σ : Equiv.Perm (Fin 5)) : Fin 4 → ℝ :=
  fun i => if (σ i.castSucc).1 < 4 then 0 else 1

private lemma simplexPermAff_eq (σ : Equiv.Perm (Fin 5)) (x : Fin 4 → ℝ) :
    simplexPermAff σ x = simplexPermLin σ x + simplexPermShift σ := by
  ext i
  simp only [simplexPermAff, simplexPermLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, simplexPermMat, simplexPermShift, Pi.add_apply, coord5, extZeroZ]
  split_ifs with h
  · generalize (⟨(σ i.castSucc).1, h⟩ : Fin 4) = k
    rw [Fin.sum_univ_four]
    simp only [Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, add_zero]
    fin_cases k <;> simp
  · simp [Fin.sum_univ_four, Pi.single_apply]
    ring

private lemma volume_preimage_simplexPermAff (σ : Equiv.Perm (Fin 5)) (S : Set (Fin 4 → ℝ)) :
    volume (simplexPermAff σ ⁻¹' S) = volume S := by
  have hdet : LinearMap.det (simplexPermLin σ) ≠ 0 := by
    rw [simplexPermLin, LinearMap.det_toLin']
    have habs := abs_det_simplexPermMat σ
    intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have hpre : simplexPermAff σ ⁻¹' S =
      (simplexPermLin σ) ⁻¹' ((fun y => y + simplexPermShift σ) ⁻¹' S) := by
    ext x; simp [simplexPermAff_eq]
  rw [hpre, Measure.addHaar_preimage_linearMap volume hdet]
  rw [simplexPermLin, LinearMap.det_toLin']
  have habs := abs_det_simplexPermMat σ
  have hinv : |((simplexPermMat σ).map (Int.cast : ℤ → ℝ)).det⁻¹| = 1 := by
    rw [abs_inv, habs, inv_one]
  rw [hinv, ENNReal.ofReal_one, one_mul, measure_preimage_add_right]

/-- Unimodular integer matrix mapping difference coordinates `(t₄, t₃, t₂, t₁)` to `(v₀, v₁, v₂, v₃)`. -/
private def diffMatZ : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-4, -3, -2, -1],
    ![ 1,  1,  1,  1],
    ![ 1,  1,  1,  0],
    ![ 1,  1,  0,  0]]

/-- Exact integer inverse of `diffMatZ`. -/
private def diffMatInvZ : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, -1, -1, -1],
    ![ 1,  1,  1,  2],
    ![ 0,  0,  1, -1],
    ![ 0,  1, -1,  0]]

private lemma diffMatZ_mul_inv : diffMatZ * diffMatInvZ = 1 := by decide

private lemma abs_det_diffMatZ : |(diffMatZ.map (Int.cast : ℤ → ℝ)).det| = 1 := by
  have hmul : diffMatZ.det * diffMatInvZ.det = 1 := by
    rw [← Matrix.det_mul, diffMatZ_mul_inv, Matrix.det_one]
  have hd : diffMatZ.det = 1 ∨ diffMatZ.det = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one hmul
  have hmap : (diffMatZ.map (Int.cast : ℤ → ℝ)).det = (diffMatZ.det : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det diffMatZ).symm
  rw [hmap]
  rcases hd with h | h <;> simp [h]

/-- Difference-coordinate linear map `Fin 4 → ℝ` to `Fin 4 → ℝ`. -/
private def diffLin : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  Matrix.toLin' (diffMatZ.map (Int.cast : ℤ → ℝ))

/-- Constant translation `(1, 0, 0, 0)` of the difference-coordinate map. -/
private def diffShift : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Difference-coordinate polytope `T` in `Fin 4 → ℝ` (`x = (t₄, t₃, t₂, t₁)`). -/
private def TCell : Set (Fin 4 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧
    5 * x 0 + 4 * x 1 + 3 * x 2 + 2 * x 3 ≤ 1 ∧
    (1 : ℝ) / 2 ≤ 3 * x 0 + 2 * x 1 + x 2}

private lemma volume_image_add_right (S : Set (Fin 4 → ℝ)) (c : Fin 4 → ℝ) :
    volume ((fun y => y + c) '' S) = volume S := by
  have heq : (fun y => y + c) '' S = (fun y => y + (-c)) ⁻¹' S := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hz; exact ⟨z + (-c), hz, by simp⟩
  rw [heq, measure_preimage_add_right]

private lemma Cell0_subset_diffImage :
    Cell0 ⊆ (fun x => diffLin x + diffShift) '' TCell := by
  intro v hv
  simp only [Cell0, Set.mem_ofPred_eq] at hv
  have hv4 : coord5 v 4 = 1 - (v 0 + v 1 + v 2 + v 3) := by
    simp only [coord5, show ¬((4 : Fin 5).1 < 4) by decide, ↓reduceDIte, Fin.sum_univ_four]
  have hv0 : coord5 v 0 = v 0 := rfl
  have hv1 : coord5 v 1 = v 1 := rfl
  have hv2 : coord5 v 2 = v 2 := rfl
  have hv3 : coord5 v 3 = v 3 := rfl
  rw [hv0, hv1, hv2, hv3, hv4] at hv
  rcases hv with ⟨h10, h21, h32, h43, h40, hsum01⟩
  refine ⟨![1 - (v 0 + v 1 + v 2 + v 3), v 3 - (1 - (v 0 + v 1 + v 2 + v 3)), v 2 - v 3, v 1 - v 2], ?_, ?_⟩
  · change 0 ≤ 1 - (v 0 + v 1 + v 2 + v 3) ∧
      0 ≤ v 3 - (1 - (v 0 + v 1 + v 2 + v 3)) ∧
      0 ≤ v 2 - v 3 ∧ 0 ≤ v 1 - v 2 ∧
      5 * (1 - (v 0 + v 1 + v 2 + v 3)) + 4 * (v 3 - (1 - (v 0 + v 1 + v 2 + v 3))) +
        3 * (v 2 - v 3) + 2 * (v 1 - v 2) ≤ 1 ∧
      (1 : ℝ) / 2 ≤ 3 * (1 - (v 0 + v 1 + v 2 + v 3)) + 2 * (v 3 - (1 - (v 0 + v 1 + v 2 + v 3))) +
        (v 2 - v 3)
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · ext i
    have hM : ∀ a b : Fin 4, (diffMatZ.map (Int.cast : ℤ → ℝ)) a b = (diffMatZ a b : ℝ) :=
      fun _ _ => rfl
    have hvals :
        (diffMatZ 0 0 : ℝ) = -4 ∧ (diffMatZ 0 1 : ℝ) = -3 ∧ (diffMatZ 0 2 : ℝ) = -2 ∧ (diffMatZ 0 3 : ℝ) = -1 ∧
        (diffMatZ 1 0 : ℝ) = 1 ∧ (diffMatZ 1 1 : ℝ) = 1 ∧ (diffMatZ 1 2 : ℝ) = 1 ∧ (diffMatZ 1 3 : ℝ) = 1 ∧
        (diffMatZ 2 0 : ℝ) = 1 ∧ (diffMatZ 2 1 : ℝ) = 1 ∧ (diffMatZ 2 2 : ℝ) = 1 ∧ (diffMatZ 2 3 : ℝ) = 0 ∧
        (diffMatZ 3 0 : ℝ) = 1 ∧ (diffMatZ 3 1 : ℝ) = 1 ∧ (diffMatZ 3 2 : ℝ) = 0 ∧ (diffMatZ 3 3 : ℝ) = 0 := by
      norm_num [diffMatZ]
    have hsh : diffShift 0 = 1 ∧ diffShift 1 = 0 ∧ diffShift 2 = 0 ∧ diffShift 3 = 0 := by
      norm_num [diffShift]
    let w : Fin 4 → ℝ :=
      ![1 - (v 0 + v 1 + v 2 + v 3), v 3 - (1 - (v 0 + v 1 + v 2 + v 3)), v 2 - v 3, v 1 - v 2]
    have hw : w 0 = 1 - (v 0 + v 1 + v 2 + v 3) ∧
        w 1 = v 3 - (1 - (v 0 + v 1 + v 2 + v 3)) ∧
        w 2 = v 2 - v 3 ∧ w 3 = v 1 - v 2 := ⟨rfl, rfl, rfl, rfl⟩
    have hall : (diffLin w + diffShift) 0 = v 0 ∧ (diffLin w + diffShift) 1 = v 1 ∧
        (diffLin w + diffShift) 2 = v 2 ∧ (diffLin w + diffShift) 3 = v 3 := by
      simp only [diffLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Pi.add_apply, hM, hvals, hsh, hw]
      exact ⟨by ring, by ring, by ring, by ring⟩
    change (diffLin w + diffShift) i = v i
    fin_cases i
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2.1
    · exact hall.2.2.2

private lemma volume_Cell0_le_volume_TCell : volume Cell0 ≤ volume TCell := by
  calc volume Cell0
      ≤ volume ((fun x => diffLin x + diffShift) '' TCell) := measure_mono Cell0_subset_diffImage
    _ = volume ((fun y => y + diffShift) '' (diffLin '' TCell)) := by
        rw [Set.image_image]
    _ = volume (diffLin '' TCell) := volume_image_add_right _ _
    _ = ENNReal.ofReal |LinearMap.det diffLin| * volume TCell :=
        Measure.addHaar_image_linearMap volume diffLin TCell
    _ = volume TCell := by
        rw [diffLin, LinearMap.det_toLin', abs_det_diffMatZ, ENNReal.ofReal_one, one_mul]

/-- Measure-preserving equivalence `ℝ × ℝ × ℝ × ℝ ≃ᵐ (Fin 4 → ℝ)`. -/
private def prod4EquivFin4 : (ℝ × ℝ × ℝ × ℝ) ≃ᵐ (Fin 4 → ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
        |>.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm)
      |>.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm)
    |>.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm)

private lemma measurePreserving_prod4EquivFin4 :
    MeasurePreserving prod4EquivFin4 volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
      volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
  have h3 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h4 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
      volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  exact h4.comp ((MeasurePreserving.id volume).prod
    (h3.comp ((MeasurePreserving.id volume).prod
      (h2.comp ((MeasurePreserving.id volume).prod h1)))))

private lemma prod4EquivFin4_apply (t4 t3 t2 t1 : ℝ) :
    prod4EquivFin4 (t4, t3, t2, t1) = ![t4, t3, t2, t1] := by
  ext i
  fin_cases i <;> rfl

/-- Fundamental theorem of calculus for `∫⁻` of a nonnegative continuous function on `Icc a b`. -/
private lemma lintegral_Icc_ofReal_eq {a b : ℝ} (hab : a ≤ b)
    {f F : ℝ → ℝ}
    (hf_nn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (f x) x) :
    ∫⁻ x in Set.Icc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (F b - F a) := by
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    hf_cont.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc hf_nn)]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hF x (by rwa [Set.uIcc_of_le hab] at hx))
    (hf_cont.intervalIntegrable_of_Icc hab)

private lemma lintegral_eq_setLIntegral_Icc {a b : ℝ} {g : ℝ → ENNReal}
    (h0 : ∀ x, x ∉ Set.Icc a b → g x = 0) :
    ∫⁻ x, g x = ∫⁻ x in Set.Icc a b, g x := by
  rw [← lintegral_indicator measurableSet_Icc]
  congr 1
  ext x
  by_cases hx : x ∈ Set.Icc a b
  · simp [hx]
  · simp [hx, h0 x hx]

/-- Generic 4-level iterated closed-interval volume evaluator via Fubini and FTC. -/
private lemma volume_iterated_box
    (a4 b4 : ℝ) (ha4b4 : a4 ≤ b4)
    (a3 b3 : ℝ → ℝ) (ha3_c : Continuous a3) (hb3_c : Continuous b3)
    (ha3b3 : ∀ t4 ∈ Set.Icc a4 b4, a3 t4 ≤ b3 t4)
    (a2 b2 : ℝ → ℝ → ℝ) (ha2_c : Continuous (fun p : ℝ × ℝ => a2 p.1 p.2))
    (hb2_c : Continuous (fun p : ℝ × ℝ => b2 p.1 p.2))
    (ha2b2 : ∀ t4 ∈ Set.Icc a4 b4, ∀ t3 ∈ Set.Icc (a3 t4) (b3 t4), a2 t4 t3 ≤ b2 t4 t3)
    (b1 : ℝ → ℝ → ℝ → ℝ)
    (hb1_c : Continuous (fun p : ℝ × ℝ × ℝ => b1 p.1 p.2.1 p.2.2))
    (hb1_nn : ∀ t4 ∈ Set.Icc a4 b4, ∀ t3 ∈ Set.Icc (a3 t4) (b3 t4),
      ∀ t2 ∈ Set.Icc (a2 t4 t3) (b2 t4 t3), 0 ≤ b1 t4 t3 t2)
    (F2 : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hF2_d : ∀ t4 ∈ Set.Icc a4 b4, ∀ t3 ∈ Set.Icc (a3 t4) (b3 t4),
      ∀ t2 ∈ Set.Icc (a2 t4 t3) (b2 t4 t3), HasDerivAt (F2 t4 t3) (b1 t4 t3 t2) t2)
    (hg_eq : ∀ t4 ∈ Set.Icc a4 b4, ∀ t3 ∈ Set.Icc (a3 t4) (b3 t4),
      F2 t4 t3 (b2 t4 t3) - F2 t4 t3 (a2 t4 t3) = g t4 t3)
    (hg_nn : ∀ t4 ∈ Set.Icc a4 b4, ∀ t3 ∈ Set.Icc (a3 t4) (b3 t4), 0 ≤ g t4 t3)
    (hg_c : ∀ t4 ∈ Set.Icc a4 b4, ContinuousOn (g t4) (Set.Icc (a3 t4) (b3 t4)))
    (G3 : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (hG3_d : ∀ t4 ∈ Set.Icc a4 b4, ∀ t3 ∈ Set.Icc (a3 t4) (b3 t4),
      HasDerivAt (G3 t4) (g t4 t3) t3)
    (hh_eq : ∀ t4 ∈ Set.Icc a4 b4, G3 t4 (b3 t4) - G3 t4 (a3 t4) = h t4)
    (hh_nn : ∀ t4 ∈ Set.Icc a4 b4, 0 ≤ h t4)
    (hh_c : ContinuousOn h (Set.Icc a4 b4))
    (H4 : ℝ → ℝ) (V : ℝ)
    (hH4_d : ∀ t4 ∈ Set.Icc a4 b4, HasDerivAt H4 (h t4) t4)
    (hV : H4 b4 - H4 a4 = V) :
    volume {p : ℝ × ℝ × ℝ × ℝ |
      p.1 ∈ Set.Icc a4 b4 ∧
      p.2.1 ∈ Set.Icc (a3 p.1) (b3 p.1) ∧
      p.2.2.1 ∈ Set.Icc (a2 p.1 p.2.1) (b2 p.1 p.2.1) ∧
      p.2.2.2 ∈ Set.Icc 0 (b1 p.1 p.2.1 p.2.2.1)} = ENNReal.ofReal V := by
  let S : Set (ℝ × ℝ × ℝ × ℝ) := {p |
    p.1 ∈ Set.Icc a4 b4 ∧
    p.2.1 ∈ Set.Icc (a3 p.1) (b3 p.1) ∧
    p.2.2.1 ∈ Set.Icc (a2 p.1 p.2.1) (b2 p.1 p.2.1) ∧
    p.2.2.2 ∈ Set.Icc 0 (b1 p.1 p.2.1 p.2.2.1)}
  have hS_meas : MeasurableSet S := by
    have h1 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | a4 ≤ p.1} := isClosed_le (by fun_prop) (by fun_prop)
    have h2 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | p.1 ≤ b4} := isClosed_le (by fun_prop) (by fun_prop)
    have h3 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | a3 p.1 ≤ p.2.1} :=
      isClosed_le (ha3_c.comp (by fun_prop)) (by fun_prop)
    have h4 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | p.2.1 ≤ b3 p.1} :=
      isClosed_le (by fun_prop) (hb3_c.comp (by fun_prop))
    have h12 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1)) := by fun_prop
    have h5 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | a2 p.1 p.2.1 ≤ p.2.2.1} :=
      isClosed_le (ha2_c.comp h12) (by fun_prop)
    have h6 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | p.2.2.1 ≤ b2 p.1 p.2.1} :=
      isClosed_le (by fun_prop) (hb2_c.comp h12)
    have h123 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.1)) := by fun_prop
    have h7 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | (0 : ℝ) ≤ p.2.2.2} := isClosed_le (by fun_prop) (by fun_prop)
    have h8 : IsClosed {p : ℝ × ℝ × ℝ × ℝ | p.2.2.2 ≤ b1 p.1 p.2.1 p.2.2.1} :=
      isClosed_le (by fun_prop) (hb1_c.comp h123)
    exact ((h1.inter h2).inter ((h3.inter h4).inter ((h5.inter h6).inter (h7.inter h8)))).measurableSet
  change (volume.prod volume) S = ENNReal.ofReal V
  rw [Measure.prod_apply hS_meas]
  rw [lintegral_eq_setLIntegral_Icc (a := a4) (b := b4)]
  swap
  · intro t4 ht4
    have hemp : Prod.mk t4 ⁻¹' S = ∅ := by
      ext q
      constructor
      · intro h; exact ht4 h.1
      · intro h; exact h.elim
    rw [hemp, measure_empty]
  have hstep4 : ∀ t4 ∈ Set.Icc a4 b4,
      volume (Prod.mk t4 ⁻¹' S) = ENNReal.ofReal (h t4) := by
    intro t4 ht4
    let S3 : Set (ℝ × ℝ × ℝ) := {q |
      q.1 ∈ Set.Icc (a3 t4) (b3 t4) ∧
      q.2.1 ∈ Set.Icc (a2 t4 q.1) (b2 t4 q.1) ∧
      q.2.2 ∈ Set.Icc 0 (b1 t4 q.1 q.2.1)}
    have hpre3 : Prod.mk t4 ⁻¹' S = S3 := by
      ext q
      constructor
      · intro hq; exact hq.2
      · intro hq; exact ⟨ht4, hq⟩
    have hS3_meas : MeasurableSet S3 := by
      rw [← hpre3]; exact hS_meas.preimage (measurable_prodMk_left)
    rw [hpre3]
    change (volume.prod volume) S3 = ENNReal.ofReal (h t4)
    rw [Measure.prod_apply hS3_meas]
    rw [lintegral_eq_setLIntegral_Icc (a := a3 t4) (b := b3 t4)]
    swap
    · intro t3 ht3
      have hemp : Prod.mk t3 ⁻¹' S3 = ∅ := by
        ext r
        constructor
        · intro hr; exact ht3 hr.1
        · intro hr; exact hr.elim
      rw [hemp, measure_empty]
    have hstep3 : ∀ t3 ∈ Set.Icc (a3 t4) (b3 t4),
        volume (Prod.mk t3 ⁻¹' S3) = ENNReal.ofReal (g t4 t3) := by
      intro t3 ht3
      let S2 : Set (ℝ × ℝ) := {r |
        r.1 ∈ Set.Icc (a2 t4 t3) (b2 t4 t3) ∧
        r.2 ∈ Set.Icc 0 (b1 t4 t3 r.1)}
      have hpre2 : Prod.mk t3 ⁻¹' S3 = S2 := by
        ext r
        constructor
        · intro hr; exact hr.2
        · intro hr; exact ⟨ht3, hr⟩
      have hS2_meas : MeasurableSet S2 := by
        rw [← hpre2]; exact hS3_meas.preimage measurable_prodMk_left
      rw [hpre2]
      change (volume.prod volume) S2 = ENNReal.ofReal (g t4 t3)
      rw [Measure.prod_apply hS2_meas]
      rw [lintegral_eq_setLIntegral_Icc (a := a2 t4 t3) (b := b2 t4 t3)]
      swap
      · intro t2 ht2
        have hemp : Prod.mk t2 ⁻¹' S2 = ∅ := by
          ext t1
          constructor
          · intro ht; exact ht2 ht.1
          · intro ht; exact ht.elim
        rw [hemp, measure_empty]
      have hstep2 : ∀ t2 ∈ Set.Icc (a2 t4 t3) (b2 t4 t3),
          volume (Prod.mk t2 ⁻¹' S2) = ENNReal.ofReal (b1 t4 t3 t2) := by
        intro t2 ht2
        have hpre1 : Prod.mk t2 ⁻¹' S2 = Set.Icc 0 (b1 t4 t3 t2) := by
          ext t1
          constructor
          · intro ht; exact ht.2
          · intro ht; exact ⟨ht2, ht⟩
        rw [hpre1, Real.volume_Icc, sub_zero]
      rw [setLIntegral_congr_fun measurableSet_Icc hstep2]
      have hb1_c2 : ContinuousOn (fun t2 => b1 t4 t3 t2) (Set.Icc (a2 t4 t3) (b2 t4 t3)) :=
        (hb1_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
      rw [lintegral_Icc_ofReal_eq (ha2b2 t4 ht4 t3 ht3) (hb1_nn t4 ht4 t3 ht3) hb1_c2 (hF2_d t4 ht4 t3 ht3),
        hg_eq t4 ht4 t3 ht3]
    rw [setLIntegral_congr_fun measurableSet_Icc hstep3]
    rw [lintegral_Icc_ofReal_eq (ha3b3 t4 ht4) (hg_nn t4 ht4) (hg_c t4 ht4) (hG3_d t4 ht4),
      hh_eq t4 ht4]
  rw [setLIntegral_congr_fun measurableSet_Icc hstep4]
  rw [lintegral_Icc_ofReal_eq ha4b4 hh_nn hh_c hH4_d, hV]

/-- Derivative of an affine function `u ↦ a * u + b`. -/
private lemma hasDerivAt_aff (a b x : ℝ) :
    HasDerivAt (fun u => a * u + b) a x := by
  have h1 : HasDerivAt (fun u : ℝ => a * u) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  exact h1.add_const b

/-- Exact derivative of the inner `t₂` antiderivative `-(1 - 5t₄ - 4t₃ - 3t₂)² / 12`. -/
private lemma hasDerivAt_F2 (t4 t3 t2 : ℝ) :
    HasDerivAt (fun u => -((1 - 5 * t4 - 4 * t3 - 3 * u) ^ 2) / 12)
      ((1 - 5 * t4 - 4 * t3 - 3 * t2) / 2) t2 := by
  have hlin : HasDerivAt (fun u => 1 - 5 * t4 - 4 * t3 - 3 * u) (-3) t2 := by
    convert hasDerivAt_aff (-3) (1 - 5 * t4 - 4 * t3) t2 using 1
    ext u; ring
  have hsq : HasDerivAt (fun u => (1 - 5 * t4 - 4 * t3 - 3 * u) ^ 2)
      (2 * (1 - 5 * t4 - 4 * t3 - 3 * t2) ^ 1 * (-3)) t2 :=
    hlin.pow 2
  have hneg := (hsq.neg).div_const (12 : ℝ)
  convert hneg using 1
  ring

/-- Piece A1 volume `= 1 / 3732480`. -/
private lemma volume_A1 :
    volume {p : ℝ × ℝ × ℝ × ℝ |
      p.1 ∈ Set.Icc ((1 : ℝ) / 6) ((1 : ℝ) / 5) ∧
      p.2.1 ∈ Set.Icc 0 ((1 - 5 * p.1) / 4) ∧
      p.2.2.1 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1) / 3) ∧
      p.2.2.2 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1 - 3 * p.2.2.1) / 2)} =
    ENNReal.ofReal ((1 : ℝ) / 3732480) := by
  refine volume_iterated_box
    ((1 : ℝ) / 6) ((1 : ℝ) / 5) (by norm_num)
    (fun _ => 0) (fun t4 => (1 - 5 * t4) / 4) continuous_const (by fun_prop)
    (fun t4 ht4 => by linarith [ht4.1, ht4.2])
    (fun _ _ => 0) (fun t4 t3 => (1 - 5 * t4 - 4 * t3) / 3) continuous_const (by fun_prop)
    (fun t4 ht4 t3 ht3 => by linarith [ht3.1, ht3.2])
    (fun t4 t3 t2 => (1 - 5 * t4 - 4 * t3 - 3 * t2) / 2) (by fun_prop)
    (fun t4 ht4 t3 ht3 t2 ht2 => by linarith [ht2.1, ht2.2])
    (fun t4 t3 u => -((1 - 5 * t4 - 4 * t3 - 3 * u) ^ 2) / 12)
    (fun t4 t3 => (1 - 5 * t4 - 4 * t3) ^ 2 / 12)
    (fun t4 _ t3 _ t2 _ => hasDerivAt_F2 t4 t3 t2)
    (fun t4 _ t3 _ => by ring)
    (fun _ _ _ _ => by positivity)
    (fun t4 _ => by fun_prop)
    (fun t4 u => -((1 - 5 * t4 - 4 * u) ^ 3) / 144)
    (fun t4 => (1 - 5 * t4) ^ 3 / 144)
    (fun t4 _ t3 _ => by
      have hlin : HasDerivAt (fun u => 1 - 5 * t4 - 4 * u) (-4) t3 := by
        convert hasDerivAt_aff (-4) (1 - 5 * t4) t3 using 1; ext u; ring
      have hcu := ((hlin.pow 3).neg).div_const (144 : ℝ)
      convert hcu using 1; ring)
    (fun t4 _ => by ring)
    (fun t4 ht4 => by
      have hnn : 0 ≤ 1 - 5 * t4 := by linarith [ht4.2]
      positivity)
    (by fun_prop)
    (fun u => -((1 - 5 * u) ^ 4) / 2880)
    ((1 : ℝ) / 3732480)
    (fun t4 _ => by
      have hlin : HasDerivAt (fun u => 1 - 5 * u) (-5) t4 := by
        convert hasDerivAt_aff (-5) 1 t4 using 1; ext u; ring
      have hq := ((hlin.pow 4).neg).div_const (2880 : ℝ)
      convert hq using 1; ring)
    (by norm_num)

/-- Piece A2 volume `= 1 / 746496`. -/
private lemma volume_A2 :
    volume {p : ℝ × ℝ × ℝ × ℝ |
      p.1 ∈ Set.Icc (0 : ℝ) ((1 : ℝ) / 6) ∧
      p.2.1 ∈ Set.Icc (((1 : ℝ) / 2 - 3 * p.1) / 2) ((1 - 5 * p.1) / 4) ∧
      p.2.2.1 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1) / 3) ∧
      p.2.2.2 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1 - 3 * p.2.2.1) / 2)} =
    ENNReal.ofReal ((1 : ℝ) / 746496) := by
  refine volume_iterated_box
    (0 : ℝ) ((1 : ℝ) / 6) (by norm_num)
    (fun t4 => ((1 : ℝ) / 2 - 3 * t4) / 2) (fun t4 => (1 - 5 * t4) / 4) (by fun_prop) (by fun_prop)
    (fun t4 ht4 => by linarith [ht4.1, ht4.2])
    (fun _ _ => 0) (fun t4 t3 => (1 - 5 * t4 - 4 * t3) / 3) continuous_const (by fun_prop)
    (fun t4 ht4 t3 ht3 => by linarith [ht3.1, ht3.2])
    (fun t4 t3 t2 => (1 - 5 * t4 - 4 * t3 - 3 * t2) / 2) (by fun_prop)
    (fun t4 ht4 t3 ht3 t2 ht2 => by linarith [ht2.1, ht2.2])
    (fun t4 t3 u => -((1 - 5 * t4 - 4 * t3 - 3 * u) ^ 2) / 12)
    (fun t4 t3 => (1 - 5 * t4 - 4 * t3) ^ 2 / 12)
    (fun t4 _ t3 _ t2 _ => hasDerivAt_F2 t4 t3 t2)
    (fun t4 _ t3 _ => by ring)
    (fun _ _ _ _ => by positivity)
    (fun t4 _ => by fun_prop)
    (fun t4 u => -((1 - 5 * t4 - 4 * u) ^ 3) / 144)
    (fun t4 => t4 ^ 3 / 144)
    (fun t4 _ t3 _ => by
      have hlin : HasDerivAt (fun u => 1 - 5 * t4 - 4 * u) (-4) t3 := by
        convert hasDerivAt_aff (-4) (1 - 5 * t4) t3 using 1; ext u; ring
      have hcu := ((hlin.pow 3).neg).div_const (144 : ℝ)
      convert hcu using 1; ring)
    (fun t4 _ => by ring)
    (fun t4 ht4 => by have := ht4.1; positivity)
    (by fun_prop)
    (fun u => u ^ 4 / 576)
    ((1 : ℝ) / 746496)
    (fun t4 _ => by
      have hq := ((hasDerivAt_id' t4).pow 4).div_const (576 : ℝ)
      convert hq using 1; ring)
    (by norm_num)

/-- Piece B1 volume `= 1 / 1179648`. -/
private lemma volume_B1 :
    volume {p : ℝ × ℝ × ℝ × ℝ |
      p.1 ∈ Set.Icc (0 : ℝ) ((1 : ℝ) / 8) ∧
      p.2.1 ∈ Set.Icc ((1 : ℝ) / 4 - 2 * p.1) (((1 : ℝ) / 2 - 3 * p.1) / 2) ∧
      p.2.2.1 ∈ Set.Icc ((1 : ℝ) / 2 - 3 * p.1 - 2 * p.2.1) ((1 - 5 * p.1 - 4 * p.2.1) / 3) ∧
      p.2.2.2 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1 - 3 * p.2.2.1) / 2)} =
    ENNReal.ofReal ((1 : ℝ) / 1179648) := by
  refine volume_iterated_box
    (0 : ℝ) ((1 : ℝ) / 8) (by norm_num)
    (fun t4 => (1 : ℝ) / 4 - 2 * t4) (fun t4 => ((1 : ℝ) / 2 - 3 * t4) / 2) (by fun_prop) (by fun_prop)
    (fun t4 ht4 => by linarith [ht4.1, ht4.2])
    (fun t4 t3 => (1 : ℝ) / 2 - 3 * t4 - 2 * t3) (fun t4 t3 => (1 - 5 * t4 - 4 * t3) / 3)
    (by fun_prop) (by fun_prop)
    (fun t4 ht4 t3 ht3 => by linarith [ht3.1, ht3.2])
    (fun t4 t3 t2 => (1 - 5 * t4 - 4 * t3 - 3 * t2) / 2) (by fun_prop)
    (fun t4 ht4 t3 ht3 t2 ht2 => by linarith [ht2.1, ht2.2])
    (fun t4 t3 u => -((1 - 5 * t4 - 4 * t3 - 3 * u) ^ 2) / 12)
    (fun t4 t3 => (4 * t3 + 8 * t4 - 1) ^ 2 / 48)
    (fun t4 _ t3 _ t2 _ => hasDerivAt_F2 t4 t3 t2)
    (fun t4 _ t3 _ => by ring)
    (fun _ _ _ _ => by positivity)
    (fun t4 _ => by fun_prop)
    (fun t4 u => (4 * u + 8 * t4 - 1) ^ 3 / 576)
    (fun t4 => t4 ^ 3 / 72)
    (fun t4 _ t3 _ => by
      have hlin : HasDerivAt (fun u => 4 * u + 8 * t4 - 1) 4 t3 := by
        convert hasDerivAt_aff 4 (8 * t4 - 1) t3 using 1; ext u; ring
      have hcu := (hlin.pow 3).div_const (576 : ℝ)
      convert hcu using 1; ring)
    (fun t4 _ => by ring)
    (fun t4 ht4 => by have := ht4.1; positivity)
    (by fun_prop)
    (fun u => u ^ 4 / 288)
    ((1 : ℝ) / 1179648)
    (fun t4 _ => by
      have hq := ((hasDerivAt_id' t4).pow 4).div_const (288 : ℝ)
      convert hq using 1; ring)
    (by norm_num)

/-- Piece B2 volume `= 37 / 31850496`. -/
private lemma volume_B2 :
    volume {p : ℝ × ℝ × ℝ × ℝ |
      p.1 ∈ Set.Icc ((1 : ℝ) / 8) ((1 : ℝ) / 6) ∧
      p.2.1 ∈ Set.Icc 0 (((1 : ℝ) / 2 - 3 * p.1) / 2) ∧
      p.2.2.1 ∈ Set.Icc ((1 : ℝ) / 2 - 3 * p.1 - 2 * p.2.1) ((1 - 5 * p.1 - 4 * p.2.1) / 3) ∧
      p.2.2.2 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1 - 3 * p.2.2.1) / 2)} =
    ENNReal.ofReal ((37 : ℝ) / 31850496) := by
  refine volume_iterated_box
    ((1 : ℝ) / 8) ((1 : ℝ) / 6) (by norm_num)
    (fun _ => 0) (fun t4 => ((1 : ℝ) / 2 - 3 * t4) / 2) continuous_const (by fun_prop)
    (fun t4 ht4 => by linarith [ht4.1, ht4.2])
    (fun t4 t3 => (1 : ℝ) / 2 - 3 * t4 - 2 * t3) (fun t4 t3 => (1 - 5 * t4 - 4 * t3) / 3)
    (by fun_prop) (by fun_prop)
    (fun t4 ht4 t3 ht3 => by linarith [ht4.1, ht3.1, ht3.2])
    (fun t4 t3 t2 => (1 - 5 * t4 - 4 * t3 - 3 * t2) / 2) (by fun_prop)
    (fun t4 ht4 t3 ht3 t2 ht2 => by linarith [ht2.1, ht2.2])
    (fun t4 t3 u => -((1 - 5 * t4 - 4 * t3 - 3 * u) ^ 2) / 12)
    (fun t4 t3 => (4 * t3 + 8 * t4 - 1) ^ 2 / 48)
    (fun t4 _ t3 _ t2 _ => hasDerivAt_F2 t4 t3 t2)
    (fun t4 _ t3 _ => by ring)
    (fun _ _ _ _ => by positivity)
    (fun t4 _ => by fun_prop)
    (fun t4 u => (4 * u + 8 * t4 - 1) ^ 3 / 576)
    (fun t4 => ((2 * t4) ^ 3 - (8 * t4 - 1) ^ 3) / 576)
    (fun t4 _ t3 _ => by
      have hlin : HasDerivAt (fun u => 4 * u + 8 * t4 - 1) 4 t3 := by
        convert hasDerivAt_aff 4 (8 * t4 - 1) t3 using 1; ext u; ring
      have hcu := (hlin.pow 3).div_const (576 : ℝ)
      convert hcu using 1; ring)
    (fun t4 _ => by ring)
    (fun t4 ht4 => by
      have h1 : 8 * t4 - 1 ≤ 2 * t4 := by linarith [ht4.2]
      have h2 : 0 ≤ 8 * t4 - 1 := by linarith [ht4.1]
      have h3 : (8 * t4 - 1) ^ 3 ≤ (2 * t4) ^ 3 :=
        pow_le_pow_left₀ h2 h1 3
      linarith)
    (by fun_prop)
    (fun u => u ^ 4 / 288 - (8 * u - 1) ^ 4 / 18432)
    ((37 : ℝ) / 31850496)
    (fun t4 _ => by
      have h1 : HasDerivAt (fun u => u ^ 4 / 288) (4 * t4 ^ 3 / 288) t4 := by
        have hq := ((hasDerivAt_id' t4).pow 4).div_const (288 : ℝ)
        convert hq using 1; ring
      have hlin : HasDerivAt (fun u => 8 * u - 1) 8 t4 :=
        hasDerivAt_aff 8 (-1) t4
      have h2 := (hlin.pow 4).div_const (18432 : ℝ)
      convert h1.sub h2 using 1; ring)
    (by norm_num)

/-- Exact closed-form volume bound `volume Cell0 ≤ ENNReal.ofReal (1 / 276480)`. -/
private lemma volume_Cell0_le : volume Cell0 ≤ ENNReal.ofReal ((1 : ℝ) / 276480) := by
  let A1 : Set (ℝ × ℝ × ℝ × ℝ) := {p |
    p.1 ∈ Set.Icc ((1 : ℝ) / 6) ((1 : ℝ) / 5) ∧
    p.2.1 ∈ Set.Icc 0 ((1 - 5 * p.1) / 4) ∧
    p.2.2.1 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1) / 3) ∧
    p.2.2.2 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1 - 3 * p.2.2.1) / 2)}
  let A2 : Set (ℝ × ℝ × ℝ × ℝ) := {p |
    p.1 ∈ Set.Icc (0 : ℝ) ((1 : ℝ) / 6) ∧
    p.2.1 ∈ Set.Icc (((1 : ℝ) / 2 - 3 * p.1) / 2) ((1 - 5 * p.1) / 4) ∧
    p.2.2.1 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1) / 3) ∧
    p.2.2.2 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1 - 3 * p.2.2.1) / 2)}
  let B1 : Set (ℝ × ℝ × ℝ × ℝ) := {p |
    p.1 ∈ Set.Icc (0 : ℝ) ((1 : ℝ) / 8) ∧
    p.2.1 ∈ Set.Icc ((1 : ℝ) / 4 - 2 * p.1) (((1 : ℝ) / 2 - 3 * p.1) / 2) ∧
    p.2.2.1 ∈ Set.Icc ((1 : ℝ) / 2 - 3 * p.1 - 2 * p.2.1) ((1 - 5 * p.1 - 4 * p.2.1) / 3) ∧
    p.2.2.2 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1 - 3 * p.2.2.1) / 2)}
  let B2 : Set (ℝ × ℝ × ℝ × ℝ) := {p |
    p.1 ∈ Set.Icc ((1 : ℝ) / 8) ((1 : ℝ) / 6) ∧
    p.2.1 ∈ Set.Icc 0 (((1 : ℝ) / 2 - 3 * p.1) / 2) ∧
    p.2.2.1 ∈ Set.Icc ((1 : ℝ) / 2 - 3 * p.1 - 2 * p.2.1) ((1 - 5 * p.1 - 4 * p.2.1) / 3) ∧
    p.2.2.2 ∈ Set.Icc 0 ((1 - 5 * p.1 - 4 * p.2.1 - 3 * p.2.2.1) / 2)}
  have hcov : prod4EquivFin4 ⁻¹' TCell ⊆ ((A1 ∪ A2) ∪ B1) ∪ B2 := by
    intro ⟨t4, t3, t2, t1⟩ hmem
    rw [Set.mem_preimage, prod4EquivFin4_apply] at hmem
    change 0 ≤ t4 ∧ 0 ≤ t3 ∧ 0 ≤ t2 ∧ 0 ≤ t1 ∧
      5 * t4 + 4 * t3 + 3 * t2 + 2 * t1 ≤ 1 ∧ (1 : ℝ) / 2 ≤ 3 * t4 + 2 * t3 + t2 at hmem
    rcases hmem with ⟨ht4, ht3, ht2, ht1, hle1, hgehalf⟩
    by_cases h16 : (1 : ℝ) / 6 ≤ t4
    · left; left; left
      show t4 ∈ Set.Icc _ _ ∧ t3 ∈ Set.Icc _ _ ∧ t2 ∈ Set.Icc _ _ ∧ t1 ∈ Set.Icc _ _
      exact ⟨⟨h16, by linarith⟩, ⟨ht3, by linarith⟩, ⟨ht2, by linarith⟩, ⟨ht1, by linarith⟩⟩
    · by_cases hA : (1 : ℝ) / 2 ≤ 3 * t4 + 2 * t3
      · left; left; right
        show t4 ∈ Set.Icc _ _ ∧ t3 ∈ Set.Icc _ _ ∧ t2 ∈ Set.Icc _ _ ∧ t1 ∈ Set.Icc _ _
        exact ⟨⟨ht4, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨ht2, by linarith⟩, ⟨ht1, by linarith⟩⟩
      · by_cases h18 : t4 ≤ (1 : ℝ) / 8
        · left; right
          show t4 ∈ Set.Icc _ _ ∧ t3 ∈ Set.Icc _ _ ∧ t2 ∈ Set.Icc _ _ ∧ t1 ∈ Set.Icc _ _
          exact ⟨⟨ht4, h18⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨ht1, by linarith⟩⟩
        · right
          show t4 ∈ Set.Icc _ _ ∧ t3 ∈ Set.Icc _ _ ∧ t2 ∈ Set.Icc _ _ ∧ t1 ∈ Set.Icc _ _
          exact ⟨⟨by linarith, by linarith⟩, ⟨ht3, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨ht1, by linarith⟩⟩
  have hvolT : volume TCell ≤ ENNReal.ofReal ((1 : ℝ) / 276480) := by
    rw [← measurePreserving_prod4EquivFin4.measure_preimage_equiv]
    calc volume (prod4EquivFin4 ⁻¹' TCell)
        ≤ volume (((A1 ∪ A2) ∪ B1) ∪ B2) := measure_mono hcov
      _ ≤ volume ((A1 ∪ A2) ∪ B1) + volume B2 := measure_union_le _ _
      _ ≤ (volume (A1 ∪ A2) + volume B1) + volume B2 :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ((volume A1 + volume A2) + volume B1) + volume B2 :=
          add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
      _ = ENNReal.ofReal ((1 : ℝ) / 3732480) + ENNReal.ofReal ((1 : ℝ) / 746496) +
          ENNReal.ofReal ((1 : ℝ) / 1179648) + ENNReal.ofReal ((37 : ℝ) / 31850496) := by
          rw [volume_A1, volume_A2, volume_B1, volume_B2]
      _ = ENNReal.ofReal ((1 : ℝ) / 276480) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          congr 1; norm_num
  exact volume_Cell0_le_volume_TCell.trans hvolT

/-- The 4 valid permutations covering `P11` (corresponding to insertion positions of `u₄ > u₃`). -/
private def validPerms11 : Finset (Equiv.Perm (Fin 5)) :=
  Finset.univ.filter fun σ =>
    σ.symm 0 < σ.symm 1 ∧ σ.symm 1 < σ.symm 2 ∧ σ.symm 2 < σ.symm 3 ∧ σ.symm 4 < σ.symm 3

/-- The 20 valid permutations covering `P13` (`u₀ > u₁`, `u₂ > u₁`, `u₄ ≥ u₃`). -/
private def validPerms13 : Finset (Equiv.Perm (Fin 5)) :=
  Finset.univ.filter fun σ =>
    σ.symm 0 < σ.symm 1 ∧ σ.symm 2 < σ.symm 1 ∧ σ.symm 4 < σ.symm 3

private lemma validPerms11_card : validPerms11.card = 4 := by decide
private lemma validPerms13_card : validPerms13.card = 20 := by decide

private lemma coord5_simplexPermAff (σ : Equiv.Perm (Fin 5)) (u : Fin 4 → ℝ) (k : Fin 5) :
    coord5 (simplexPermAff σ u) k = coord5 u (σ k) := by
  by_cases hk : k.1 < 4
  · have hk' : k = (⟨k.1, hk⟩ : Fin 4).castSucc := by ext; rfl
    rw [hk']
    simp only [coord5, simplexPermAff, Fin.val_castSucc, hk, ↓reduceDIte]
  · have hk4 : k = 4 := by omega
    subst hk4
    change 1 - ∑ j : Fin 4, simplexPermAff σ u j = coord5 u (σ 4)
    have hsum1 : ∑ i : Fin 5, coord5 u (σ i) = 1 := by
      rw [Equiv.sum_comp σ (coord5 u)]
      exact coord5_sum u
    rw [Fin.sum_univ_five] at hsum1
    have h4 : ∑ j : Fin 4, simplexPermAff σ u j =
        coord5 u (σ 0) + coord5 u (σ 1) + coord5 u (σ 2) + coord5 u (σ 3) := by
      rw [Fin.sum_univ_four]; rfl
    rw [h4]
    linarith

private lemma P11_subset_biUnion :
    P11 ⊆ ⋃ σ ∈ validPerms11, simplexPermAff σ ⁻¹' Cell0 := by
  intro u hu
  simp only [P11, Set.mem_ofPred_eq] at hu
  rcases hu with ⟨hu30, h32, h21, h10, h01, h04, h34⟩
  set c := coord5 u
  have pick : ∀ (σ : Equiv.Perm (Fin 5)),
      σ ∈ validPerms11 →
      c (σ 1) ≤ c (σ 0) → c (σ 2) ≤ c (σ 1) → c (σ 3) ≤ c (σ 2) → c (σ 4) ≤ c (σ 3) →
      0 ≤ c (σ 4) → c (σ 0) + c (σ 1) < (1 : ℝ) / 2 →
      u ∈ ⋃ τ ∈ validPerms11, simplexPermAff τ ⁻¹' Cell0 := by
    intro σ hσ h0 h1 h2 h3 h4 hsum
    refine Set.mem_biUnion hσ ?_
    simp only [Set.mem_preimage, Cell0, Set.mem_ofPred_eq, coord5_simplexPermAff]
    exact ⟨h0, h1, h2, h3, h4, hsum⟩
  by_cases hc0 : c 0 ≤ c 4
  · refine pick (Equiv.swap 4 3 * Equiv.swap 3 2 * Equiv.swap 2 1 * Equiv.swap 1 0) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.isValue] <;> norm_num <;> linarith
  · by_cases hc1 : c 1 ≤ c 4
    · refine pick (Equiv.swap 4 3 * Equiv.swap 3 2 * Equiv.swap 2 1) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.isValue] <;> norm_num <;> linarith
    · by_cases hc2 : c 2 ≤ c 4
      · refine pick (Equiv.swap 4 3 * Equiv.swap 3 2) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.isValue] <;> norm_num <;> linarith
      · refine pick (Equiv.swap 4 3) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [Equiv.swap_apply_def, Fin.isValue] <;> norm_num <;> linarith

/-- Tie-breaking strict linear order on `Fin 5` for sorting `c : Fin 5 → ℝ` with `4` before `3`. -/
private def tieKey : Fin 5 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 3

private lemma tieKey_inj : Function.Injective tieKey := by decide

/-- Sort any `c : Fin 5 → ℝ` in descending order, breaking ties by `tieKey` (`4` before `3`). -/
private lemma exists_sort_perm (c : Fin 5 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 5),
      ∀ i j : Fin 5, i < j →
        c (σ j) < c (σ i) ∨ (c (σ j) = c (σ i) ∧ tieKey (σ i) < tieKey (σ j)) := by
  let ltC : Fin 5 → Fin 5 → Prop := fun a b =>
    c b < c a ∨ (c b = c a ∧ tieKey a < tieKey b)
  have hirr : ∀ a, ¬ltC a a := fun a h => by
    rcases h with h | ⟨_, h⟩
    · exact lt_irrefl _ h
    · omega
  have htr : ∀ a b d, ltC a b → ltC b d → ltC a d := by
    intro a b d hab hbd
    rcases hab with h1 | ⟨e1, k1⟩ <;> rcases hbd with h2 | ⟨e2, k2⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · right; exact ⟨by linarith, by omega⟩
  have htot : ∀ a b, a ≠ b → ltC a b ∨ ltC b a := by
    intro a b hab
    rcases lt_trichotomy (c b) (c a) with h | h | h
    · left; left; exact h
    · have hk : tieKey a ≠ tieKey b := fun he => hab (tieKey_inj he)
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · left; right; exact ⟨h, hlt⟩
      · right; right; exact ⟨h.symm, hgt⟩
    · right; left; exact h
  -- Rank of `a` = number of elements strictly preceding `a` under `ltC`.
  classical
  let rk : Fin 5 → ℕ := fun a => (Finset.univ.filter fun b => ltC b a).card
  have hrk_lt : ∀ a, rk a < 5 := fun a => by
    have hss : (Finset.univ.filter fun b => ltC b a) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun he => hirr a ?_⟩
      have : a ∈ Finset.univ.filter (fun b => ltC b a) := by rw [he]; exact Finset.mem_univ a
      exact (Finset.mem_filter.mp this).2
    simpa [rk] using Finset.card_lt_card hss
  have hrk_mono : ∀ a b, ltC a b → rk a < rk b := by
    intro a b hab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, htr x a b hx.2 hab⟩
    · intro he
      have ha : a ∈ Finset.univ.filter (fun x => ltC x b) := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hab⟩
      rw [← he, Finset.mem_filter] at ha
      exact hirr a ha.2
  let f : Fin 5 → Fin 5 := fun a => ⟨rk a, hrk_lt a⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hval : rk a = rk b := congrArg Fin.val hab
    rcases htot a b hne with h | h
    · exact absurd hval (ne_of_lt (hrk_mono a b h))
    · exact absurd hval (ne_of_gt (hrk_mono b a h))
  let e : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨e.symm, fun i j hij => ?_⟩
  have hne : e.symm i ≠ e.symm j := fun h => ne_of_lt hij (e.symm.injective h)
  rcases htot (e.symm i) (e.symm j) hne with h | h
  · exact h
  · exfalso
    have hlt := hrk_mono (e.symm j) (e.symm i) h
    have hi : rk (e.symm i) = i.1 := congrArg Fin.val (e.apply_symm_apply i)
    have hj : rk (e.symm j) = j.1 := congrArg Fin.val (e.apply_symm_apply j)
    omega

private lemma P13_subset_biUnion :
    P13 ⊆ ⋃ σ ∈ validPerms13, simplexPermAff σ ⁻¹' Cell0 := by
  intro u hu
  simp only [P13, Set.mem_ofPred_eq] at hu
  rcases hu with ⟨hnn, h10, h12, h34, hpairs⟩
  set c := coord5 u
  rcases exists_sort_perm c with ⟨σ, hσ⟩
  have hanti : ∀ i j : Fin 5, i < j → c (σ j) ≤ c (σ i) := by
    intro i j hij
    rcases hσ i j hij with h | ⟨he, _⟩
    · exact le_of_lt h
    · exact le_of_eq he
  have hmem : σ ∈ validPerms13 := by
    rw [validPerms13, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · by_contra hle
      have hge : σ.symm 1 ≤ σ.symm 0 := not_lt.mp hle
      rcases lt_or_eq_of_le hge with hlt | heq
      · have := hanti (σ.symm 1) (σ.symm 0) hlt
        simp only [Equiv.apply_symm_apply] at this
        linarith
      · have : (1 : Fin 5) = 0 := σ.symm.injective heq
        exact absurd this (by decide)
    · by_contra hle
      have hge : σ.symm 1 ≤ σ.symm 2 := not_lt.mp hle
      rcases lt_or_eq_of_le hge with hlt | heq
      · have := hanti (σ.symm 1) (σ.symm 2) hlt
        simp only [Equiv.apply_symm_apply] at this
        linarith
      · have : (1 : Fin 5) = 2 := σ.symm.injective heq
        exact absurd this (by decide)
    · by_contra hle
      have hge : σ.symm 3 ≤ σ.symm 4 := not_lt.mp hle
      rcases lt_or_eq_of_le hge with hlt | heq
      · rcases hσ (σ.symm 3) (σ.symm 4) hlt with h | ⟨_, hk⟩
        · simp only [Equiv.apply_symm_apply] at h; linarith
        · simp only [Equiv.apply_symm_apply] at hk
          change (4 : ℕ) < 3 at hk; omega
      · have : (3 : Fin 5) = 4 := σ.symm.injective heq
        exact absurd this (by decide)
  refine Set.mem_biUnion hmem ?_
  simp only [Set.mem_preimage, Cell0, Set.mem_ofPred_eq, coord5_simplexPermAff]
  refine ⟨hanti 0 1 (by decide), hanti 1 2 (by decide), hanti 2 3 (by decide),
    hanti 3 4 (by decide), hnn (σ 4), ?_⟩
  exact hpairs (σ 0) (σ 1) (fun h => absurd (σ.injective h) (by decide))

private lemma volume_P11_le : volume P11 ≤ ENNReal.ofReal ((1 : ℝ) / 69120) := by
  calc volume P11
      ≤ volume (⋃ σ ∈ validPerms11, simplexPermAff σ ⁻¹' Cell0) :=
        measure_mono P11_subset_biUnion
    _ ≤ ∑ σ ∈ validPerms11, volume (simplexPermAff σ ⁻¹' Cell0) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _σ ∈ validPerms11, volume Cell0 := by
        refine Finset.sum_congr rfl fun σ _ => volume_preimage_simplexPermAff σ Cell0
    _ = 4 * volume Cell0 := by simp [validPerms11_card]
    _ ≤ 4 * ENNReal.ofReal ((1 : ℝ) / 276480) := mul_le_mul' le_rfl volume_Cell0_le
    _ = ENNReal.ofReal ((1 : ℝ) / 69120) := by
        rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; norm_num

private lemma volume_P13_le : volume P13 ≤ ENNReal.ofReal ((1 : ℝ) / 13824) := by
  calc volume P13
      ≤ volume (⋃ σ ∈ validPerms13, simplexPermAff σ ⁻¹' Cell0) :=
        measure_mono P13_subset_biUnion
    _ ≤ ∑ σ ∈ validPerms13, volume (simplexPermAff σ ⁻¹' Cell0) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _σ ∈ validPerms13, volume Cell0 := by
        refine Finset.sum_congr rfl fun σ _ => volume_preimage_simplexPermAff σ Cell0
    _ = 20 * volume Cell0 := by simp [validPerms13_card]
    _ ≤ 20 * ENNReal.ofReal ((1 : ℝ) / 276480) := mul_le_mul' le_rfl volume_Cell0_le
    _ = ENNReal.ofReal ((1 : ℝ) / 13824) := by
        rw [show (20 : ENNReal) = ENNReal.ofReal 20 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; norm_num

/-- Affine rescaling map `u ↦ sCert • u + (fun _ => lamCert)`. -/
private def rescaleMap (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  sCert • u + fun _ => lamCert

private lemma coord5_rescaleMap (u : Fin 4 → ℝ) (i : Fin 5) :
    coord5 (rescaleMap u) i = lamCert + sCert * coord5 u i := by
  by_cases hi : i.1 < 4
  · simp only [coord5, rescaleMap, hi, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hi4 : i = 4 := by omega
    subst hi4
    simp only [coord5, rescaleMap, show ¬((4 : Fin 5).1 < 4) by decide, ↓reduceDIte,
      Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold sCert; ring

private lemma volume_rescaleMap_image (S : Set (Fin 4 → ℝ)) :
    volume (rescaleMap '' S) = ENNReal.ofReal (sCert ^ 4) * volume S := by
  have h1 : rescaleMap '' S = (fun y => y + fun _ => lamCert) '' ((sCert • ·) '' S) := by
    rw [Set.image_image]; rfl
  rw [h1, volume_image_add_right]
  have hsmul : (sCert • ·) '' S = sCert • S := rfl
  rw [hsmul, Measure.addHaar_smul volume sCert S]
  have hrk : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  rw [hrk, abs_of_pos (pow_pos sCert_pos 4)]

private lemma Region11_subset_rescale : Region11 ⊆ rescaleMap '' P11 := by
  intro a ha
  simp only [Region11, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨h3L, h32, h21, h10, h01, h123, h34⟩
  have hs : 0 < sCert := sCert_pos
  let u : Fin 4 → ℝ := fun i => (a i - lamCert) / sCert
  have hu_eq : rescaleMap u = a := by
    ext i
    simp only [rescaleMap, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : sCert ≠ 0 := ne_of_gt hs
    field_simp [hne]; ring
  refine ⟨u, ?_, hu_eq⟩
  simp only [P11, Set.mem_ofPred_eq]
  have hc : ∀ i : Fin 5, coord5 a i = lamCert + sCert * coord5 u i := by
    intro i; rw [← hu_eq]; exact coord5_rescaleMap u i
  have hsum_a : coord5 a 0 + coord5 a 1 + coord5 a 2 + coord5 a 3 + coord5 a 4 = 1 := by
    simpa [Fin.sum_univ_five] using coord5_sum a
  have hxi2_rel : xi2Cert - 2 * lamCert = sCert / 2 := by
    unfold sCert lamCert xi2Cert; norm_num
  have h04_a : coord5 a 0 + coord5 a 4 < xi2Cert := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (have := hc 0; have := hc 1; have := hc 2; have := hc 3; have := hc 4;
     nlinarith)

private lemma Region13Exact_subset_rescale : Region13Exact ⊆ rescaleMap '' P13 := by
  intro a ha
  simp only [Region13Exact, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨hL, h10, h12, h34, hno⟩
  have hs : 0 < sCert := sCert_pos
  let u : Fin 4 → ℝ := fun i => (a i - lamCert) / sCert
  have hu_eq : rescaleMap u = a := by
    ext i
    simp only [rescaleMap, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : sCert ≠ 0 := ne_of_gt hs
    field_simp [hne]; ring
  refine ⟨u, ?_, hu_eq⟩
  simp only [P13, Set.mem_ofPred_eq]
  have hc : ∀ i : Fin 5, coord5 a i = lamCert + sCert * coord5 u i := by
    intro i; rw [← hu_eq]; exact coord5_rescaleMap u i
  have hsum_a : ∑ i : Fin 5, coord5 a i = 1 := coord5_sum a
  have ha_le : ∀ i : Fin 5, coord5 a i ≤ 1 - 4 * lamCert := by
    intro i
    have hrem : ∑ j ∈ Finset.univ.erase i, lamCert ≤ ∑ j ∈ Finset.univ.erase i, coord5 a j :=
      Finset.sum_le_sum fun j _ => hL j
    have hcard : (Finset.univ.erase i).card = 4 := by simp
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at hrem
    have hadd := Finset.add_sum_erase Finset.univ (coord5 a) (Finset.mem_univ i)
    linarith
  have h2ub : 2 * (1 - 4 * lamCert) < 1 - xi2Cert := by
    unfold lamCert xi2Cert; norm_num
  have hxi2_rel : xi2Cert - 2 * lamCert = sCert / 2 := by
    unfold sCert lamCert xi2Cert; norm_num
  have hpairs_a : ∀ i j : Fin 5, i ≠ j → coord5 a i + coord5 a j < xi2Cert := by
    intro i j hij
    have hnot := hno {i, j}
    rw [Finset.sum_pair hij, Set.mem_Icc] at hnot
    have hub : coord5 a i + coord5 a j ≤ 1 - xi2Cert := by
      linarith [ha_le i, ha_le j]
    by_contra hge
    exact hnot ⟨not_lt.mp hge, hub⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; have := hc i; have := hL i; nlinarith
  · have := hc 0; have := hc 1; nlinarith
  · have := hc 1; have := hc 2; nlinarith
  · have := hc 3; have := hc 4; nlinarith
  · intro i j hij; have := hc i; have := hc j; have := hpairs_a i j hij; nlinarith

private lemma coord5_continuous (i : Fin 5) : Continuous (fun x : Fin 4 → ℝ => coord5 x i) := by
  unfold coord5
  split_ifs with h
  · exact continuous_apply (⟨i.1, h⟩ : Fin 4)
  · exact continuous_const.sub (continuous_finsetSum _ fun j _ => continuous_apply j)

private lemma measurableSet_Region11 : MeasurableSet Region11 := by
  have h1 : MeasurableSet {x : Fin 4 → ℝ | lamCert ≤ coord5 x 3} :=
    (isClosed_le continuous_const (coord5_continuous 3)).measurableSet
  have h2 : MeasurableSet {x : Fin 4 → ℝ | coord5 x 3 < coord5 x 2} :=
    (isOpen_lt (coord5_continuous 3) (coord5_continuous 2)).measurableSet
  have h3 : MeasurableSet {x : Fin 4 → ℝ | coord5 x 2 < coord5 x 1} :=
    (isOpen_lt (coord5_continuous 2) (coord5_continuous 1)).measurableSet
  have h4 : MeasurableSet {x : Fin 4 → ℝ | coord5 x 1 < coord5 x 0} :=
    (isOpen_lt (coord5_continuous 1) (coord5_continuous 0)).measurableSet
  have h5 : MeasurableSet {x : Fin 4 → ℝ | coord5 x 0 + coord5 x 1 < xi2Cert} :=
    (isOpen_lt ((coord5_continuous 0).add (coord5_continuous 1)) continuous_const).measurableSet
  have h6 : MeasurableSet {x : Fin 4 → ℝ | 1 - xi2Cert < coord5 x 1 + coord5 x 2 + coord5 x 3} :=
    (isOpen_lt continuous_const (((coord5_continuous 1).add (coord5_continuous 2)).add
      (coord5_continuous 3))).measurableSet
  have h7 : MeasurableSet {x : Fin 4 → ℝ | coord5 x 3 < coord5 x 4} :=
    (isOpen_lt (coord5_continuous 3) (coord5_continuous 4)).measurableSet
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))

private lemma measurableSet_Region13Exact : MeasurableSet Region13Exact := by
  have h1 : MeasurableSet {x : Fin 4 → ℝ | ∀ i : Fin 5, lamCert ≤ coord5 x i} := by
    have : {x : Fin 4 → ℝ | ∀ i : Fin 5, lamCert ≤ coord5 x i} =
        ⋂ i : Fin 5, {x : Fin 4 → ℝ | lamCert ≤ coord5 x i} := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le continuous_const (coord5_continuous i)).measurableSet
  have h2 : MeasurableSet {x : Fin 4 → ℝ | coord5 x 1 < coord5 x 0} :=
    (isOpen_lt (coord5_continuous 1) (coord5_continuous 0)).measurableSet
  have h3 : MeasurableSet {x : Fin 4 → ℝ | coord5 x 1 < coord5 x 2} :=
    (isOpen_lt (coord5_continuous 1) (coord5_continuous 2)).measurableSet
  have h4 : MeasurableSet {x : Fin 4 → ℝ | coord5 x 3 ≤ coord5 x 4} :=
    (isClosed_le (coord5_continuous 3) (coord5_continuous 4)).measurableSet
  have h5 : MeasurableSet {x : Fin 4 → ℝ |
      ∀ S : Finset (Fin 5), (∑ i ∈ S, coord5 x i) ∉ Set.Icc xi2Cert (1 - xi2Cert)} := by
    have : {x : Fin 4 → ℝ |
        ∀ S : Finset (Fin 5), (∑ i ∈ S, coord5 x i) ∉ Set.Icc xi2Cert (1 - xi2Cert)} =
        ⋂ S : Finset (Fin 5), ((fun x : Fin 4 → ℝ => ∑ i ∈ S, coord5 x i) ⁻¹'
          (Set.Icc xi2Cert (1 - xi2Cert))ᶜ) := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun S =>
      (measurableSet_Icc.compl).preimage
        (continuous_finsetSum S fun i _ => coord5_continuous i).measurable
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

private lemma lintegral_Region11_le :
    (∫⁻ x in Region11, integrand5 x) ≤ ENNReal.ofReal (sCert ^ 4 / (69120 * denomLB)) := by
  have hs := sCert_pos
  have hd := denomLB_pos
  have hpt : ∀ x ∈ Region11, integrand5 x ≤ ENNReal.ofReal (1 / denomLB) := by
    intro x hx
    simp only [Region11, Set.mem_ofPred_eq] at hx
    rcases hx with ⟨h3L, h32, h21, h10, _, _, h34⟩
    have hge : ∀ i : Fin 5, lamCert ≤ coord5 x i := by
      intro i
      fin_cases i
      · show lamCert ≤ coord5 x 0; linarith
      · show lamCert ≤ coord5 x 1; linarith
      · show lamCert ≤ coord5 x 2; linarith
      · show lamCert ≤ coord5 x 3; linarith
      · show lamCert ≤ coord5 x 4; linarith
    have hprod := prod_five_ge hge (coord5_sum x)
    apply ENNReal.ofReal_le_ofReal
    exact one_div_le_one_div_of_le denomLB_pos hprod
  calc ∫⁻ x in Region11, integrand5 x
      ≤ ∫⁻ _x in Region11, ENNReal.ofReal (1 / denomLB) :=
        setLIntegral_mono' measurableSet_Region11 hpt
    _ = ENNReal.ofReal (1 / denomLB) * volume Region11 := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (1 / denomLB) * volume (rescaleMap '' P11) :=
        mul_le_mul' le_rfl (measure_mono Region11_subset_rescale)
    _ = ENNReal.ofReal (1 / denomLB) * (ENNReal.ofReal (sCert ^ 4) * volume P11) := by
        rw [volume_rescaleMap_image]
    _ ≤ ENNReal.ofReal (1 / denomLB) *
        (ENNReal.ofReal (sCert ^ 4) * ENNReal.ofReal ((1 : ℝ) / 69120)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl volume_P11_le)
    _ = ENNReal.ofReal (sCert ^ 4 / (69120 * denomLB)) := by
        rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma lintegral_Region13Exact_le :
    (∫⁻ x in Region13Exact, integrand5 x) ≤ ENNReal.ofReal (sCert ^ 4 / (13824 * denomLB)) := by
  have hs := sCert_pos
  have hd := denomLB_pos
  have hpt : ∀ x ∈ Region13Exact, integrand5 x ≤ ENNReal.ofReal (1 / denomLB) := by
    intro x hx
    simp only [Region13Exact, Set.mem_ofPred_eq] at hx
    have hprod := prod_five_ge hx.1 (coord5_sum x)
    apply ENNReal.ofReal_le_ofReal
    exact one_div_le_one_div_of_le denomLB_pos hprod
  calc ∫⁻ x in Region13Exact, integrand5 x
      ≤ ∫⁻ _x in Region13Exact, ENNReal.ofReal (1 / denomLB) :=
        setLIntegral_mono' measurableSet_Region13Exact hpt
    _ = ENNReal.ofReal (1 / denomLB) * volume Region13Exact := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (1 / denomLB) * volume (rescaleMap '' P13) :=
        mul_le_mul' le_rfl (measure_mono Region13Exact_subset_rescale)
    _ = ENNReal.ofReal (1 / denomLB) * (ENNReal.ofReal (sCert ^ 4) * volume P13) := by
        rw [volume_rescaleMap_image]
    _ ≤ ENNReal.ofReal (1 / denomLB) *
        (ENNReal.ofReal (sCert ^ 4) * ENNReal.ofReal ((1 : ℝ) / 13824)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl volume_P13_le)
    _ = ENNReal.ofReal (sCert ^ 4 / (13824 * denomLB)) := by
        rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Complete closed-form Lebesgue bound certifying `C_88b < 3807236 / 1000000 < 38075 / 10000`. -/
theorem c88b_lebesgue_bound :
    (∫⁻ x in Region11, integrand5 x) ≠ ⊤ ∧
    (∫⁻ x in Region13Exact, integrand5 x) ≠ ⊤ ∧
    (let c1 : ℝ :=
       (∫⁻ x in Region11, integrand5 x).toReal +
       (∫⁻ x in Region13Exact, integrand5 x).toReal
     0 ≤ c1 ∧ c1 < 1 ∧ 2 / (thetaCert * (1 - c1)) < boundCert ∧ boundCert < priorBound) := by
  have hs := sCert_pos
  have hd := denomLB_pos
  have h11_le := lintegral_Region11_le
  have h13_le := lintegral_Region13Exact_le
  have h11_fin : (∫⁻ x in Region11, integrand5 x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h11_le
  have h13_fin : (∫⁻ x in Region13Exact, integrand5 x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h13_le
  refine ⟨h11_fin, h13_fin, ?_⟩
  dsimp only
  have h11_r : (∫⁻ x in Region11, integrand5 x).toReal ≤ sCert ^ 4 / (69120 * denomLB) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top h11_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have h13_r : (∫⁻ x in Region13Exact, integrand5 x).toReal ≤ sCert ^ 4 / (13824 * denomLB) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top h13_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hc1_nn : 0 ≤ (∫⁻ x in Region11, integrand5 x).toReal +
      (∫⁻ x in Region13Exact, integrand5 x).toReal :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hc1_ub : (∫⁻ x in Region11, integrand5 x).toReal +
      (∫⁻ x in Region13Exact, integrand5 x).toReal ≤ (183 : ℝ) / 100000000 := by
    have hnum : sCert ^ 4 / (69120 * denomLB) + sCert ^ 4 / (13824 * denomLB) ≤
        (183 : ℝ) / 100000000 := by
      unfold sCert denomLB lamCert xi2Cert; norm_num
    linarith
  have hc1_lt1 : (∫⁻ x in Region11, integrand5 x).toReal +
      (∫⁻ x in Region13Exact, integrand5 x).toReal < 1 := by linarith
  have hth_pos : 0 < thetaCert := by unfold thetaCert omegaCert; norm_num
  have hden_pos : 0 < thetaCert * (1 - ((∫⁻ x in Region11, integrand5 x).toReal +
      (∫⁻ x in Region13Exact, integrand5 x).toReal)) := by nlinarith
  have hbd : 2 / (thetaCert * (1 - ((∫⁻ x in Region11, integrand5 x).toReal +
      (∫⁻ x in Region13Exact, integrand5 x).toReal))) < boundCert := by
    rw [div_lt_iff₀ hden_pos]
    have hnum : (2 : ℝ) < boundCert * (thetaCert * (1 - (183 : ℝ) / 100000000)) := by
      unfold boundCert thetaCert omegaCert; norm_num
    have hbd_pos : 0 < boundCert := by unfold boundCert; norm_num
    nlinarith
  have hprior : boundCert < priorBound := by unfold boundCert priorBound; norm_num
  exact ⟨hc1_nn, hc1_lt1, hbd, hprior⟩

end

end PrimeGapsC88b

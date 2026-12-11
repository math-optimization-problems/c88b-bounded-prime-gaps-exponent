module

public import C88b.Defs
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
Exact rational verification of all `[BI17]`, `[Pol14a]`, and `[Sta25]` parameter
inequalities at `ω = 632911 / 50000000`, `θ = 13132911 / 25000000`.
-/

namespace PrimeGapsC88b

/-- All rational parameter hypotheses hold strictly over `ℝ`. -/
theorem hypotheses_hold : HypothesesStatement := by
  simp only [HypothesesStatement, thetaCert, etaCert, lamCert, zetaCert,
    omegaCert, xi1Cert, xi2Cert, xi3Cert]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num

end PrimeGapsC88b

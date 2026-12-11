module

public import C88b.Defs
public import C88b.Hypotheses
public import C88b.PolytopeVolume

@[expose] public section

/-!
Top-level solution assembly for the `C_88b < 3807236/1000000` bounded prime-gap
exponent certificate.
-/

/-- Complete verified proof of the `C_88b` bounded prime-gap exponent certificate. -/
theorem solution : PrimeGapsC88b.TargetStatement :=
  ⟨PrimeGapsC88b.hypotheses_hold, PrimeGapsC88b.c88b_lebesgue_bound⟩

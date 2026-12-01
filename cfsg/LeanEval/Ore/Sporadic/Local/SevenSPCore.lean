module

public import LeanEval.Ore.Sporadic.Local.SevenS
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

/-!
# 7S-3 for `R = O_p(C)`

Specialisation of `conj_comm_mod_pgroup` to the `p`-core `R = CFSG.pCore p C`: `conj_comm_mod_pCore`.
-/

public section

namespace CFSG.LeanEval.Ore

/-- **7S-3.** For `R = O_p(C)` with `C_C(R) ≤ R`, a central subgroup `Z` of exponent `p`, and an
involution `w` inverting `R ⧸ Z`, we get `[c, w] ∈ R` for every `c`. -/
theorem conj_comm_mod_pCore {C : Type*} [Group C] [Finite C] {p : ℕ}
    (hCR : ∀ x : C, (∀ r ∈ CFSG.pCore p C, x * r = r * x) → x ∈ CFSG.pCore p C)
    (Z : Subgroup C) (hZc : ∀ u ∈ Z, ∀ c : C, c * u = u * c) (hZp : ∀ u ∈ Z, u ^ p = 1)
    (w : C) (hw2 : w * w = 1) (hwinv : ∀ r ∈ CFSG.pCore p C, w * r * w⁻¹ * r ∈ Z) (c : C) :
    c * w * c⁻¹ * w⁻¹ ∈ CFSG.pCore p C := by
  haveI : (CFSG.pCore p C).Normal := CFSG.pCore_normal
  refine conj_comm_mod_pgroup (CFSG.pCore p C) CFSG.pCore_isPGroup hCR ?_ Z hZc hZp w hw2 hwinv c
  intro N hN hNp
  exact le_sSup ⟨hN, hNp⟩

end CFSG.LeanEval.Ore

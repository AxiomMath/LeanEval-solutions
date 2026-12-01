module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicMrow

set_option maxSynthPendingDepth 3

/-!
# `PicH5Aux`: the divisor of the rational function `g(s₀,-s₁)/s_{u₀}^d` on the regular locus
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

section ClassRelation

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] [IsNoetherian S]

open Classical in
/-- **(X1')** If the divisor of `f ∈ K(S)^×` is `e [β'] - n [B₀]` on the prime divisors of `S`,
then `e [β'] = n [B₀]` in `Cl(V)` for every open `V ⊆ S`. -/
theorem divClassV_relation_of_ord (V : S.Opens) [IsIntegral V.toScheme]
    [IsLocallyNoetherian V.toScheme] (f : S.functionField) (hf : f ≠ 0)
    (β' B₀ : CodimOne S) (e n : ℕ)
    (hord : ∀ c : CodimOne S, S.ord f c.1 =
      (if c = β' then (e : ℤ) else 0) - (if c = B₀ then (n : ℤ) else 0)) :
    e • divClassV V β' = n • divClassV V B₀ := by
  classical
  haveI : IsDominant V.ι := isDominant_opensι (U := V)
  let φ := Stacks.Chow.rationalFunctionsEquivFunctionField S
  let f' : (Stacks.Chow.rationalFunctions S)ˣ :=
    Units.map φ.1.symm.toMonoidHom (Units.mk0 f hf)
  have hf' : φ.1 f'.val = f := by
    simp [f']
  have hD : principalDivisor S f' =
      (e : ℤ) • OpenWeilRestriction.primeWeil (codimOneEquivPrimeDivisor S β') -
        (n : ℤ) • OpenWeilRestriction.primeWeil (codimOneEquivPrimeDivisor S B₀) := by
    refine Subtype.ext (funext fun Z => ?_)
    rw [principalDivisor_apply, hf']
    have h := hord ((codimOneEquivPrimeDivisor S).symm Z)
    rw [show (((codimOneEquivPrimeDivisor S).symm Z).1) = Z.genericPoint from by
      simp [codimOneEquivPrimeDivisor_symm_apply]] at h
    rw [h]
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, OpenWeilRestriction.primeWeil_apply, Equiv.symm_apply_eq]
    split_ifs <;> simp_all
  have h0 : (((e : ℤ) • OpenWeilRestriction.primeWeil (codimOneEquivPrimeDivisor S β') -
        (n : ℤ) • OpenWeilRestriction.primeWeil (codimOneEquivPrimeDivisor S B₀) : WeilDivisor S) :
        weilDivisorClassGroup S) = 0 := (mk_eq_zero_iff S _).2 ⟨f', hD⟩
  have h1 := congrArg (OpenWeilRestriction.restrictClass V.ι) h0
  rw [OpenWeilRestriction.restrictClass_mk, map_zero, map_sub, map_zsmul, map_zsmul] at h1
  have h2 := sub_eq_zero.1 (by
    simpa [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul] using h1)
  simpa [divClassV, natCast_zsmul] using h2

end ClassRelation

end KLOS.Lsim

end

module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspAdmissibleCells

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspArithmeticWeight
open Classical Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspCellCode AllCuspFiniteCells
open AllCuspAdmissibleCells CuspStabilizer HyperbolicQuotient
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Genuine level membership and nebentypus, extended by zero to all integral determinant-one matrices. -/
def weight (g : SL(2,ℤ)) : ℂ :=
  if g ∈ CongruenceSubgroup.Gamma0 q then (χ⁻¹ (g 1 1:ZMod q))^2 else 0

omit [NeZero q] in
lemma weight_gamma (b : CongruenceSubgroup.Gamma0 q) :
    weight χ b.val=EffectiveNebentypus.character χ (gamma0Projection q b) := by
  rw [weight,ite_eq_left b.property,EffectiveNebentypus.character_projection,KloostermanCosets.nebentypus_apply]

omit [NeZero q] in
lemma weight_left (a : CongruenceSubgroup.Gamma0 q) (g : SL(2,ℤ)) :
    weight χ (a.val*g)=EffectiveNebentypus.character χ (gamma0Projection q a)*weight χ g := by
  by_cases hg : g ∈ CongruenceSubgroup.Gamma0 q
  · let b : CongruenceSubgroup.Gamma0 q := ⟨g,hg⟩
    change weight χ (a*b).val=EffectiveNebentypus.character χ (gamma0Projection q a)*weight χ b.val
    rw [weight_gamma,map_mul,map_mul,weight_gamma]
  · have hn : a.val*g ∉ CongruenceSubgroup.Gamma0 q := by
      intro h
      have H := (CongruenceSubgroup.Gamma0 q).mul_mem ((CongruenceSubgroup.Gamma0 q).inv_mem a.property) h
      exact hg (by simpa only [inv_mul_cancel_left] using H)
    simp only [weight,ite_eq_right hn,ite_eq_right hg,mul_zero]

omit [NeZero q] in
lemma weight_right (b : CongruenceSubgroup.Gamma0 q) (g : SL(2,ℤ)) :
    weight χ (g*b.val)=weight χ g*EffectiveNebentypus.character χ (gamma0Projection q b) := by
  by_cases hg : g ∈ CongruenceSubgroup.Gamma0 q
  · let a : CongruenceSubgroup.Gamma0 q := ⟨g,hg⟩
    change weight χ (a*b).val=weight χ a.val*EffectiveNebentypus.character χ (gamma0Projection q b)
    rw [weight_gamma,map_mul,map_mul,weight_gamma]
  · have hn : g*b.val ∉ CongruenceSubgroup.Gamma0 q := by
      intro h
      have H := (CongruenceSubgroup.Gamma0 q).mul_mem h ((CongruenceSubgroup.Gamma0 q).inv_mem b.property)
      exact hg (by simpa only [mul_inv_cancel_right] using H)
    simp only [weight,ite_eq_right hn,ite_eq_right hg,zero_mul]

lemma width_dvd_level (i : SingularCusp χ) : (width χ i:ℕ) ∣ q := by
  have H := (CuspWidthArithmetic.width_dvd_iff q (RationalCuspAtlas.matrix i.val) q).mpr (dvd_mul_left _ _)
  exact_mod_cast H

lemma conjugate_width_translate (i j : SingularCusp χ) (g : SL(2,ℤ)) (n m : ℤ) :
    conjugate χ i j (KloostermanCosets.translation ((width χ j:ℤ)*n)*g*
      KloostermanCosets.translation ((width χ i:ℤ)*m)) =
    ((generator q (RationalCuspAtlas.matrix j.val))^n).val*conjugate χ i j g*
      ((generator q (RationalCuspAtlas.matrix i.val))^m).val := by
  have hi : (width χ i:ℤ)=(CuspWidthArithmetic.width q (RationalCuspAtlas.matrix i.val):ℤ) := rfl
  have hj : (width χ j:ℤ)=(CuspWidthArithmetic.width q (RationalCuspAtlas.matrix j.val):ℤ) := rfl
  rw [hi,hj,generator_zpow,generator_zpow]
  dsimp only [conjugate,CuspWidthArithmetic.conjugateTranslation]
  group

/-- Both actual singular-cusp width periods preserve the extended arithmetic weight. -/
lemma weight_width_translate (i j : SingularCusp χ) (g : SL(2,ℤ)) (n m : ℤ) :
    weight χ (conjugate χ i j (KloostermanCosets.translation ((width χ j:ℤ)*n)*g*
      KloostermanCosets.translation ((width χ i:ℤ)*m)))=weight χ (conjugate χ i j g) := by
  rw [conjugate_width_translate,weight_right,weight_left]
  change EffectiveNebentypus.character χ (AllCuspStabilizer.translation χ j n)*
    weight χ (conjugate χ i j g)*EffectiveNebentypus.character χ (AllCuspStabilizer.translation χ i m)=_
  rw [AllCuspStabilizer.character_translation,AllCuspStabilizer.character_translation,one_mul,mul_one]

/-- Concrete finite matrix summand with arbitrary integer translation coordinates. -/
def summand (i j : SingularCusp χ) {c : ℕ} [NeZero c] (u : (ZMod c)ˣ) (l r : ℤ) : ℂ :=
  weight χ (conjugate χ i j (KloostermanCosets.translation l*(KloostermanCosets.cellRepresentative u).val*
    KloostermanCosets.translation r))

lemma cellSum_eq_weight (i j : SingularCusp χ) (c : ℕ+) :
    cellSum χ i j c=∑ v : (ZMod c)ˣ × ZMod (width χ j) × ZMod (width χ i),
      weight χ (codeMatrix χ i j c v) := by
  rw [cellSum_eq_codes]
  apply Fintype.sum_of_injective (fun v : Admissible χ i j c=>v.val) Subtype.val_injective
  · intro v hv
    have hn : codeMatrix χ i j c v ∉ CongruenceSubgroup.Gamma0 q := by
      intro h
      exact hv ⟨⟨v,h⟩,rfl⟩
    exact ite_eq_right hn
  · intro v
    exact (ite_eq_left v.property).symm

lemma cellSum_eq_sum_translations (i j : SingularCusp χ) (c : ℕ+) :
    cellSum χ i j c=∑ u : (ZMod c)ˣ,∑ l : ZMod (width χ j),∑ r : ZMod (width χ i),
      summand χ i j u l.val r.val := by
  rw [cellSum_eq_weight,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Fintype.sum_prod_type]
  rfl

end DirichletWeylBound.AllCuspArithmeticWeight

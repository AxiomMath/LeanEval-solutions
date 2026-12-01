module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundarySeparatedRow
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomScalarLocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCharacterCRTProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTopRows

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundarySeparatedLaws
open Complex BoundarySeparatedRow BoundaryPartialFourierDecomposition BoundaryCharacterCRTProduct

/-- The axis row has its character law for every scalar, including nonunits. -/
theorem axis_scalar {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) (u c d : ZMod q) :
    axis κ (u*c) (u*d)=κ u*axis κ c d := by
  by_cases hu : IsUnit u
  · obtain ⟨u,rfl⟩ := hu
    exact BoundaryAtomScalarLocal.axis_character κ u c d
  · have hz := κ.map_nonunit hu
    simp only [axis,map_mul,hz,zero_mul,ite_self]

/-- The literal separated row is invariant under the full finite upper unipotent action. -/
theorem unipotent {a b : ℕ} (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) (c d t : ZMod (a*b)) :
    row h κ η c (c*t+d)=row h κ η c d := by
  simp only [row,map_add,map_mul,Prod.fst_add,Prod.fst_mul]
  by_cases hc : (ZMod.chineseRemainder h c).1=0
  · simp only [axis,hc,ite_true,zero_mul,zero_add]
  · simp only [axis,hc,ite_false,zero_mul]

/-- Its all-residue scalar character is the actual CRT product of axis and inverse transverse. -/
theorem scalar {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b) (u c d : ZMod (a*b)) :
    row h κ η (u*c) (u*d)=
      character (ZMod.chineseRemainder h) κ η⁻¹ u*row h κ η c d := by
  simp only [row,map_mul,Prod.fst_mul,Prod.snd_mul,axis_scalar,character_apply]
  ring

/-- The inverse-coordinate diagonal action has the original product character. -/
theorem diagonal {a b : ℕ} (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) (u : (ZMod (a*b))ˣ) (c d : ZMod (a*b)) :
    row h κ η ((u⁻¹: (ZMod (a*b))ˣ)*c) ((u:ZMod (a*b))*d)=
      row h κ η c d*character (ZMod.chineseRemainder h) κ η u := by
  let e := ZMod.chineseRemainder h
  let u₁ : (ZMod a)ˣ := Units.map ((RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom).toMonoidHom u
  let u₂ : (ZMod b)ˣ := Units.map ((RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom).toMonoidHom u
  have hc : (u₁⁻¹: (ZMod a)ˣ)*(e c).1=0 ↔ (e c).1=0 := by
    simpa only [mul_zero] using ((u₁⁻¹).mul_right_inj (b:=(e c).1) (c:=0))
  simp only [row,map_mul,Prod.fst_mul,Prod.snd_mul,character_apply]
  change axis κ ((u₁⁻¹: (ZMod a)ˣ)*(e c).1) ((u₁:ZMod a)*(e d).1)*
    (η⁻¹ (u₂⁻¹: (ZMod b)ˣ)*η⁻¹ (e c).2)=
      (axis κ (e c).1 (e d).1*η⁻¹ (e c).2)*(κ u₁*η u₂)
  simp only [axis,hc,map_mul,MulChar.inv_apply, Ring.inverse_unit,inv_inv]
  by_cases hz : (e c).1=0 <;> simp only [hz,ite_true,ite_false,zero_mul]
  ring

/-- Every nonzero separated row lies over an actual determinant-one finite top-row fiber. -/
theorem nonempty_topRow {a b : ℕ} (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) (c d : ZMod (a*b)) (hr : row h κ η c d≠0) :
    Nonempty (FiniteTopRows.Row c d) := by
  let e := ZMod.chineseRemainder h
  have hd : IsUnit (e d).1 := by
    by_contra hn
    have hh := κ.map_nonunit hn
    apply hr
    change axis κ (e c).1 (e d).1 * η⁻¹ (e c).2 = 0
    simp only [axis,hh,ite_self,zero_mul]
  have hc : IsUnit (e c).2 := by
    by_contra hn
    apply hr
    exact mul_eq_zero_of_right _ ((η⁻¹).map_nonunit hn)
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := hc
  refine ⟨⟨(e.symm ((u⁻¹: (ZMod a)ˣ),0),e.symm (0,-(v⁻¹: (ZMod b)ˣ))),?_⟩⟩
  apply e.injective
  simp only [map_sub,map_mul,map_one,e.apply_symm_apply,Prod.ext_iff,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_mul,Prod.snd_mul,Prod.fst_one,Prod.snd_one]
  rw [←hu,←hv]
  simp

end DirichletWeylBound.BoundarySeparatedLaws

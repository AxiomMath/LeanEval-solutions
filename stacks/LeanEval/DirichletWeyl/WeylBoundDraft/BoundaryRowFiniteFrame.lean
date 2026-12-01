module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteBoundaryFrame
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRowSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryRowFiniteFrame
open Classical Complex AllCuspLogPackets AllCuspCellCode AllCuspBoundaryFrame
open scoped ComplexConjugate MatrixGroups
variable {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)

omit [NeZero q] in
/-- The finite Borel laws imply the literal integral Gamma0 covariance in global coordinates. -/
lemma right (K : ZMod q×ZMod q→ℂ) (hK : K∈BoundaryRowSpace.space χ ψ)
    (γ : CongruenceSubgroup.Gamma0 q) (v : Fin 2→ZMod q) :
    K ((BinaryLatticeAction.act (AllCuspFiniteRowKernel.reduce q γ.val) v) 1,
      (BinaryLatticeAction.act (AllCuspFiniteRowKernel.reduce q γ.val) v) 0)=
      K (v 1,v 0)*KloostermanCosets.nebentypus χ γ := by
  obtain ⟨u,hu⟩ := KloostermanCosets.Gamma0Map_isUnit γ
  change (u:ZMod q)=(γ.val 1 1:ZMod q) at hu
  have hzero : (γ.val 1 0:ZMod q)=0 := CongruenceSubgroup.Gamma0_mem.mp γ.property
  have hdet : (γ.val 0 0:ZMod q)*(γ.val 1 1:ZMod q)=1 := by
    have h := congrArg (fun z : ℤ=>(z:ZMod q)) (KloostermanCosets.determinant_entries γ.val)
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_one,hzero,mul_zero,sub_zero] using h
  have htop : (γ.val 0 0:ZMod q)=((u⁻¹:(ZMod q)ˣ):ZMod q) := by
    calc
      _=(γ.val 0 0:ZMod q)*((u:ZMod q)*((u⁻¹:(ZMod q)ˣ):ZMod q)) := by simp
      _=((γ.val 0 0:ZMod q)*(u:ZMod q))*((u⁻¹:(ZMod q)ˣ):ZMod q) := by ring
      _=_ := by rw [hu,hdet,one_mul]
  have he := hK.1 (((u⁻¹:(ZMod q)ˣ):ZMod q)*v 1) ((u:ZMod q)*v 0)
    ((u:ZMod q)*(γ.val 0 1:ZMod q))
  have hs : ((u⁻¹:(ZMod q)ˣ):ZMod q)*v 1*((u:ZMod q)*(γ.val 0 1:ZMod q))=
      v 1*(γ.val 0 1:ZMod q) := by
    calc
      _=(((u⁻¹:(ZMod q)ˣ):ZMod q)*(u:ZMod q))*(v 1*(γ.val 0 1:ZMod q)) := by ring
      _=_ := by simp
  rw [hs,hK.2.1] at he
  have hf : ((χ⁻¹)^2) (u:ZMod q)=χ⁻¹ (u:ZMod q)^2 :=
    MulChar.pow_apply' _ (by norm_num : (2:ℕ)≠0) _
  simpa only [BinaryLatticeAction.act,AllCuspFiniteRowKernel.reduce_entry,
    Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_fin_one,hzero,mul_zero,zero_add,
    htop,←hu,mul_comm,zero_mul,zero_add,add_comm,KloostermanCosets.nebentypus_apply,hf] using he

omit [NeZero q] in
lemma even (K : ZMod q×ZMod q→ℂ) (hK : K∈BoundaryRowSpace.space χ ψ)
    (v : Fin 2→ZMod q) : K ((-v) 1,(-v) 0)=K (v 1,v 0) := by
  have h := hK.2.1 (-1 : (ZMod q)ˣ) (v 1) (v 0)
  have hs : ((χ⁻¹)^2) (-1:ZMod q)=1 := by
    rw [MulChar.pow_apply' _ (by norm_num : (2:ℕ)≠0)]
    rw [sq,←map_mul,neg_mul_neg,one_mul,map_one]
  simpa only [Units.val_neg,Units.val_one,inv_neg,inv_one,neg_mul,one_mul,Pi.neg_apply,hs,mul_one] using h

/-- Exact finite reconstruction of every primitive-supported Borel/scalar covariant row. -/
lemma reconstruction (K : ZMod q×ZMod q→ℂ) (hK : K∈BoundaryRowSpace.space χ ψ)
    (hprim : ∀ x,¬Nonempty (FiniteTopRows.Row x.1 x.2)→K x=0)
    (x : ZMod q×ZMod q) :
    K x=∑ j : SingularCusp χ,
      K (((RationalCuspAtlas.matrix j.val)⁻¹ 1 0:ZMod q),
        ((RationalCuspAtlas.matrix j.val)⁻¹ 1 1:ZMod q))*
      ((width χ j:ℂ)/(q:ℂ)*raw χ j x) := by
  by_cases hx : Nonempty (FiniteTopRows.Row x.1 x.2)
  · obtain ⟨g,hc,hd⟩ := FinitePrimitiveIntegralLift.exists_bottom x.1 x.2 hx
    have h := AllCuspBoundaryFrame.reconstruction χ (fun v=>K (v 1,v 0))
      (even χ ψ K hK) (right χ ψ K hK) g
    simpa only [PeriodicBoundaryFunction.bottom,Matrix.cons_val_one,Matrix.cons_val_zero,
      Matrix.cons_val_fin_one,hc,hd,Prod.eta] using h
  · rw [hprim x hx]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [AllCuspFiniteBoundaryFrame.raw_zero_of_nonprimitive χ j x hx,mul_zero,mul_zero]

end DirichletWeylBound.BoundaryRowFiniteFrame

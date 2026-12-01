module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveMatrices
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTopRowAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FinitePrimitiveIntegralLift
open Classical Matrix Matrix.SpecialLinearGroup KloostermanCosets
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

/-- Every primitive finite residue row is literally the reduction of an integral SL2 bottom row. -/
lemma exists_bottom (c d : ZMod q) (h : Nonempty (FiniteTopRows.Row c d)) :
    ∃ g : SL(2,ℤ), (g 1 0:ZMod q)=c ∧ (g 1 1:ZMod q)=d := by
  obtain ⟨p⟩ := h
  by_cases hz : c=0 ∧ d=0
  · have h01 : (0:ZMod q)=1 := by simpa only [hz.1,hz.2,mul_zero,sub_self] using p.property
    refine ⟨1,?_⟩
    simpa only [Matrix.SpecialLinearGroup.coe_one,Matrix.one_apply,Fin.isValue,
      one_ne_zero,ite_false,ite_true,Int.cast_zero,Int.cast_one] using
      And.intro hz.1.symm (h01.symm.trans hz.2.symm)
  · let v : BinaryLatticeGCD.Nonzero := ⟨![(d.val:ℤ),(c.val:ℤ)],by
      intro hv
      apply hz
      have hd : (d.val:ℤ)=0 := congrFun hv 0
      have hc : (c.val:ℤ)=0 := congrFun hv 1
      have hd' : d.val=0 := by exact_mod_cast hd
      have hc' : c.val=0 := by exact_mod_cast hc
      constructor
      · rw [←ZMod.natCast_zmod_val c,hc',Nat.cast_zero]
      · rw [←ZMod.natCast_zmod_val d,hd',Nat.cast_zero]⟩
    obtain ⟨⟨k,n⟩,he⟩ := BinaryLatticeGCD.multiply_surjective v
    have hc : (k:ZMod q)*(n.val 1:ZMod q)=c := by
      have hh := congrArg (fun x : BinaryLatticeGCD.Nonzero=>(x.val 1:ZMod q)) he
      simpa only [BinaryLatticeGCD.multiply,v,Int.cast_mul,Int.cast_natCast,
        Matrix.cons_val_one,Matrix.cons_val_zero,ZMod.natCast_zmod_val] using hh
    have hd : (k:ZMod q)*(n.val 0:ZMod q)=d := by
      have hh := congrArg (fun x : BinaryLatticeGCD.Nonzero=>(x.val 0:ZMod q)) he
      simpa only [BinaryLatticeGCD.multiply,v,Int.cast_mul,Int.cast_natCast,
        Matrix.cons_val_zero,ZMod.natCast_zmod_val] using hh
    have hu : IsUnit (k:ZMod q) :=
      FiniteTopRows.scalar_isUnit (k:ZMod q) (n.val 1:ZMod q) (n.val 0:ZMod q)
        ⟨p.val,by rw [hc,hd];exact p.property⟩
    obtain ⟨u,hu⟩ := hu
    refine ⟨representativeSL u*BinaryPrimitiveMatrices.representative n,?_,?_⟩
    · rw [FiniteTopRowAction.mul_entry]
      change (((q:ℤ)*Int.gcdA (n.val 0) (n.val 1)+lowerRight u*n.val 1:ℤ):ZMod q)=c
      simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
        zero_mul,zero_add,lowerRight_cast,hu]
      exact hc
    · rw [FiniteTopRowAction.mul_entry]
      change (((q:ℤ)*(-(Int.gcdB (n.val 0) (n.val 1)))+lowerRight u*n.val 0:ℤ):ZMod q)=d
      simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
        zero_mul,zero_add,lowerRight_cast,hu]
      exact hd

/-- Matching the remaining affine top-row coordinate lifts every finite SL2 matrix. -/
lemma reduce_surjective : Function.Surjective (AllCuspFiniteRowKernel.reduce q) := by
  intro A
  have hA : A 0 0*A 1 1-A 0 1*A 1 0=1 := by
    simpa only [Matrix.det_fin_two] using A.property
  obtain ⟨g,hc,hd⟩ := exists_bottom (A 1 0) (A 1 1) ⟨⟨(A 0 0,A 0 1),hA⟩⟩
  have hg : (g 0 0:ZMod q)*(g 1 1:ZMod q)-(g 0 1:ZMod q)*(g 1 0:ZMod q)=1 := by
    have h := congrArg (fun z : ℤ=>(z:ZMod q)) (determinant_entries g)
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_one] using h
  let p : FiniteTopRows.Row (g 1 0:ZMod q) (g 1 1:ZMod q) :=
    ⟨(A 0 0,A 0 1),by rw [hc,hd];exact hA⟩
  obtain ⟨l,hl⟩ := (FiniteTopRows.equivalence (g 0 0:ZMod q) (g 0 1:ZMod q)
    (g 1 0:ZMod q) (g 1 1:ZMod q) hg).surjective p
  have h0 : (g 0 0:ZMod q)+l*(g 1 0:ZMod q)=A 0 0 := congrArg (fun t=>t.val.1) hl
  have h1 : (g 0 1:ZMod q)+l*(g 1 1:ZMod q)=A 0 1 := congrArg (fun t=>t.val.2) hl
  refine ⟨translation l.val*g,?_⟩
  apply Subtype.ext
  rw [map_mul,Matrix.SpecialLinearGroup.coe_mul,AllCuspFiniteRowKernel.reduce_translation]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simpa [Matrix.mul_apply,Fin.sum_univ_two,AllCuspFiniteRowKernel.reduce_entry] using
      (by assumption)

/-- Every finite upper matrix lifts to the actual integral congruence subgroup. -/
lemma exists_gamma0 (A : SL(2,ZMod q)) (hA : A 1 0=0) :
    ∃ γ : CongruenceSubgroup.Gamma0 q,AllCuspFiniteRowKernel.reduce q γ.val=A := by
  obtain ⟨g,hg⟩ := reduce_surjective A
  refine ⟨⟨g,?_⟩,hg⟩
  apply CongruenceSubgroup.Gamma0_mem.mpr
  change AllCuspFiniteRowKernel.reduce q g 1 0=0
  rw [hg,hA]

end DirichletWeylBound.FinitePrimitiveIntegralLift

module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalDistinguishedAtoms

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.DistinguishedAtomIndices
open Complex CompositeBoundaryAtomRows OddCompositeBoundaryAtoms CompositeBoundaryAtomMass
open BoundaryFixedScalarExpansion OriginalDistinguishedAtoms
variable {q : ℕ} [NeZero q]

/-- The literal all-cusp finite indexing family, with its actual scalar character. -/
abbrev Index (χ : DirichletCharacter ℂ q) :=
  Σ ψ : DirichletCharacter ℂ q,{K : ZMod q×ZMod q→ℂ // FixedAtom χ ψ K}

/-- The conductor-square channel exists as an actual original-q fixed atom, including b=1. -/
lemma exists_reflected (hq : q.IsCubeFree') (ho : Odd q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hsq : χ^2≠1) :
    ∃ K : ZMod q×ZMod q→ℂ,
      FixedAtom χ ((χ⁻¹)^2) K ∧ K (1,0)=0 ∧
      BoundaryFiniteNorm.squared K=((q/(χ^2).conductor:ℕ):ℝ)*Nat.totient q ∧
      (∀ T t : ℝ,(∑' p,AllCuspAFEAtomDensity.lowTerm χ ((χ⁻¹)^2) K
        (BoundaryFiniteNorm.squared K) T p t)=
        if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0) ∧
      (∀ T Δ t : ℝ,(∑' p,AllCuspAFEAtomDensity.shortTerm χ ((χ⁻¹)^2) K
        (BoundaryFiniteNorm.squared K) T Δ p t)=
        if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0) := by
  obtain ⟨a,ha⟩ : ∃ a : ℕ,(χ^2).conductor=a := ⟨_,rfl⟩
  have ha1 : 1<a := ha ▸ ConductorSelectedChannel.conductor_gt_one χ hsq
  obtain ⟨b,hqb,hcop⟩ := ConductorSelectedChannel.split hq ho χ hχ
  rw [ha] at hqb hcop
  have hb0 : 0<b := by
    have hp := NeZero.pos q
    rw [hqb] at hp
    by_contra hh
    have hz : b=0 := by omega
    simp only [hz,mul_zero,lt_self_iff_false] at hp
  subst q
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have hq1 : a*b≠1 := by nlinarith
  have hquot : a*b/(χ^2).conductor=b := by rw [ha,Nat.mul_div_cancel_left _ (by omega)]
  by_cases hb1 : b=1
  · subst b
    have hprim : ((χ⁻¹)^2).IsPrimitive := by
      change ((χ⁻¹)^2).conductor=a*1
      rw [inv_pow,DirichletCharacter.conductor_inv,ha,Nat.mul_one]
    refine ⟨axisRow χ,axis_fixed hq ho χ hχ,axis_point (by omega) χ,?_,
      axis_low χ hχ hq1 hprim,axis_short χ hχ hq1 hprim⟩
    rw [axis_mass,hquot,Nat.cast_one,one_mul]
  · have hb : 1<b := by omega
    have hf : FixedAtom χ ((χ⁻¹)^2) (mixedRow hcop χ) := by
      rw [←ConductorSelectedChannel.scalar_character hcop χ ha]
      exact mixed_fixed hcop hq ho χ hχ
    refine ⟨mixedRow hcop χ,hf,mixed_point hcop ha1 χ,?_,
      mixed_low hcop hb χ hχ hq1 ha,mixed_short hcop hb χ hχ hq1 ha⟩
    rw [mixed_mass,hquot]

/-- Two distinct actual Sigma indices realize precisely the original LOW subtraction on t>0. -/
lemma selected_low_pair (hq : q.IsCubeFree') (ho : Odd q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hsq : χ^2≠1) (T t : ℝ) (ht : 0<t) :
    ∃ A B : Index χ,A≠B ∧
      (∑' p,AllCuspAFEAtomDensity.lowTerm χ A.1 A.2.val
        (BoundaryFiniteNorm.squared A.2.val) T p t)=
        (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t ∧
      (∑' p,AllCuspAFEAtomDensity.lowTerm χ B.1 B.2.val
        (BoundaryFiniteNorm.squared B.2.val) T p t)=
        (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) := by
  obtain ⟨K,hK,hpoint,_,hL,_⟩ := exists_reflected hq ho χ hχ hsq
  let A : Index χ := ⟨χ^2,transverseRow χ,transverse_fixed hq ho χ hχ⟩
  let B : Index χ := ⟨(χ⁻¹)^2,K,hK⟩
  have hq1 : 1<q := (ConductorSelectedChannel.conductor_gt_one χ hsq).trans_le
    (Nat.le_of_dvd (NeZero.pos q) (χ^2).conductor_dvd_level)
  refine ⟨A,B,?_,?_,?_⟩
  · intro he
    have H := congrArg (fun i : Index χ=>i.2.val (1,0)) he
    change transverseRow χ (1,0)=K (1,0) at H
    rw [transverse_point,hpoint] at H
    exact one_ne_zero H
  · simpa only [A,ite_eq_left ht] using transverse_low hq1 χ hχ T t
  · simpa only [B,ite_eq_left ht] using hL T t

/-- The same genuine distinct atom pair realizes the original SHORT subtraction. -/
lemma selected_short_pair (hq : q.IsCubeFree') (ho : Odd q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hsq : χ^2≠1) (T Δ t : ℝ) (ht : 0<t) :
    ∃ A B : Index χ,A≠B ∧
      (∑' p,AllCuspAFEAtomDensity.shortTerm χ A.1 A.2.val
        (BoundaryFiniteNorm.squared A.2.val) T Δ p t)=
        (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t ∧
      (∑' p,AllCuspAFEAtomDensity.shortTerm χ B.1 B.2.val
        (BoundaryFiniteNorm.squared B.2.val) T Δ p t)=
        (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) := by
  obtain ⟨K,hK,hpoint,_,_,hS⟩ := exists_reflected hq ho χ hχ hsq
  let A : Index χ := ⟨χ^2,transverseRow χ,transverse_fixed hq ho χ hχ⟩
  let B : Index χ := ⟨(χ⁻¹)^2,K,hK⟩
  have hq1 : 1<q := (ConductorSelectedChannel.conductor_gt_one χ hsq).trans_le
    (Nat.le_of_dvd (NeZero.pos q) (χ^2).conductor_dvd_level)
  refine ⟨A,B,?_,?_,?_⟩
  · intro he
    have H := congrArg (fun i : Index χ=>i.2.val (1,0)) he
    change transverseRow χ (1,0)=K (1,0) at H
    rw [transverse_point,hpoint] at H
    exact one_ne_zero H
  · simpa only [A,ite_eq_left ht] using transverse_short hq1 χ hχ T Δ t
  · simpa only [B,ite_eq_left ht] using hS T Δ t

end DirichletWeylBound.DistinguishedAtomIndices

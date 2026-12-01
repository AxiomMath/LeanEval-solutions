module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourSelectedRowDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourOriginalInducingData
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourBoundaryAtomFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourDistinguishedAtomIndices
open Complex CharacterCRT CompositeBoundaryAtomRows CompositeBoundaryAtomMass
open OddCompositeBoundaryAtoms BoundaryFixedScalarExpansion FourSelectedRowDensity
variable {m : ℕ} [NeZero m]

abbrev oddCharacter (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m)) :=
  rightFactor (ZMod.chineseRemainder h) χ

omit [NeZero m] in
/-- The original four-factor has trivial square, so nonquadraticity survives on the odd factor. -/
lemma odd_square_ne_one (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (hsq : χ^2≠1) : (oddCharacter h χ)^2≠1 := by
  intro H
  apply hsq
  rw [←FourSelectedChannelNormalization.square h χ,H]
  exact map_one _

/-- The literal original scalar-character by odd-atom grouping. -/
abbrev Index (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m)) :=
  Σ ψ : DirichletCharacter ℂ (4*m),FourBoundaryAtomFamily.OddAtom h χ ψ

/-- A genuine odd fixed atom is a genuine group at its original principal-four scalar lift. -/
def ofFixed (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (ψ : DirichletCharacter ℂ m) (K : ZMod m×ZMod m→ℂ)
    (hK : FixedAtom (oddCharacter h χ) ψ K) : Index h χ :=
  ⟨FourInducingLift.lift ψ,K,by
    change FixedAtom (oddCharacter h χ)
      (rightFactor (ZMod.chineseRemainder h) (FourInducingLift.lift ψ)) K
    rw [(FourOriginalInducingData.lift_factors h ψ).2]
    exact hK⟩

/-- Conductor-complement branching constructs the actual reflected row and keeps the
original4m LOW and SHORT densities. The complement-one branch is the pure axis. -/
lemma exists_reflected (hm : m.IsCubeFree') (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (hsq : χ^2≠1) :
    ∃ K : ZMod m×ZMod m→ℂ,
      FixedAtom (oddCharacter h χ) (((oddCharacter h χ)⁻¹)^2) K ∧ K (1,0)=0 ∧
      (∀ T t : ℝ,low h χ (((oddCharacter h χ)⁻¹)^2) K T t=
        if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0) ∧
      (∀ T Δ t : ℝ,short h χ (((oddCharacter h χ)⁻¹)^2) K T Δ t=
        if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0) := by
  have ho := FourBoundaryAtomFamily.odd h
  have hp := (factors_isPrimitive h χ hχ).2
  obtain ⟨a,ha⟩ : ∃ a : ℕ,((oddCharacter h χ)^2).conductor=a := ⟨_,rfl⟩
  have ha1 : 1<a := ha ▸ ConductorSelectedChannel.conductor_gt_one _ (odd_square_ne_one h χ hsq)
  obtain ⟨b,hmb,hcop⟩ := ConductorSelectedChannel.split hm ho (oddCharacter h χ) hp
  rw [ha] at hmb hcop
  have hb0 : 0<b := by
    have hp := NeZero.pos m
    rw [hmb] at hp
    by_contra hh
    have hz : b=0 := by omega
    simp only [hz,mul_zero,lt_self_iff_false] at hp
  subst m
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  by_cases hb1 : b=1
  · subst b
    have hprim : (((oddCharacter h χ)⁻¹)^2).IsPrimitive := by
      change (((oddCharacter h χ)⁻¹)^2).conductor=a*1
      rw [inv_pow,DirichletCharacter.conductor_inv,ha,Nat.mul_one]
    exact ⟨axisRow (oddCharacter h χ),axis_fixed hm ho _ hp,axis_point (by omega) _,
      axis_low h χ hχ hprim,axis_short h χ hχ hprim⟩
  · have hb : 1<b := by omega
    have hf : FixedAtom (oddCharacter h χ) (((oddCharacter h χ)⁻¹)^2)
        (mixedRow hcop (oddCharacter h χ)) := by
      rw [←ConductorSelectedChannel.scalar_character hcop _ ha]
      exact mixed_fixed hcop hm ho _ hp
    exact ⟨mixedRow hcop (oddCharacter h χ),hf,mixed_point hcop ha1 _,
      mixed_low hcop hb h χ hχ ha,mixed_short hcop hb h χ hχ ha⟩

end DirichletWeylBound.FourDistinguishedAtomIndices

module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRowFiniteFrame

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspRawFrameParseval
open Classical Complex AllCuspLogPackets AllCuspCellCode AllCuspBoundaryFrame
open AllCuspFiniteBoundaryFrame FiniteRowScalarGram
open scoped ComplexConjugate MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Exact raw-coordinate extraction for any finitely reconstructed row. -/
lemma raw_inner (L : ZMod q×ZMod q→ℂ) (a : SingularCusp χ→ℂ)
    (hL : ∀ x,L x=∑ j : SingularCusp χ,a j*raw χ j x) (i : SingularCusp χ) :
    value (fun c d=>raw χ i (c,d)) (fun c d=>L (c,d))=
      a i*((q:ℂ)^2*(Nat.totient q:ℂ)/(width χ i:ℂ)) := by
  have hex : (fun c d=>L (c,d))=(fun c d=>∑ k : SingularCusp χ,a k*raw χ k (c,d)) := by
    funext c d
    exact hL (c,d)
  rw [hex,FiniteRowProjectionGram.sum_right]
  have he (k : SingularCusp χ) :
      value (fun c d=>raw χ i (c,d)) (fun c d=>a k*raw χ k (c,d))=
      a k*value (fun c d=>raw χ i (c,d)) (fun c d=>raw χ k (c,d)) := by
    simp only [value,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  simp_rw [he]
  rw [Finset.sum_eq_single i]
  · rw [raw_square]
  · intro k _ hk
    rw [raw_orthogonal χ i k hk.symm,mul_zero]
  · simp

/-- The original raw cusp frame is tight with exact squared scale q²φ(q). -/
lemma parseval (K L : ZMod q×ZMod q→ℂ) (a : SingularCusp χ→ℂ)
    (hL : ∀ x,L x=∑ j : SingularCusp χ,a j*raw χ j x) :
    (∑ j : DirichletWeylBound.AllCuspLogPackets.SingularCusp χ,(width χ j:ℂ)*
      value (fun c d=>K (c,d)) (fun c d=>raw χ j (c,d))*
      value (fun c d=>raw χ j (c,d)) (fun c d=>L (c,d)))=
      ((q:ℂ)^2*(Nat.totient q:ℂ))*value (fun c d=>K (c,d)) (fun c d=>L (c,d)) := by
  simp_rw [raw_inner χ L a hL]
  have he (j : SingularCusp χ) : (width χ j:ℂ)*
      value (fun c d=>K (c,d)) (fun c d=>raw χ j (c,d))*
      (a j*((q:ℂ)^2*(Nat.totient q:ℂ)/(width χ j:ℂ)))=
      ((q:ℂ)^2*(Nat.totient q:ℂ))*
        value (fun c d=>K (c,d)) (fun c d=>a j*raw χ j (c,d)) := by
    have hw : (width χ j:ℂ)≠0 := by exact_mod_cast (width χ j).ne_zero
    have hmul : value (fun c d=>K (c,d)) (fun c d=>a j*raw χ j (c,d))=
        a j*value (fun c d=>K (c,d)) (fun c d=>raw χ j (c,d)) := by
      simp only [value,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hmul]
    field_simp
  simp_rw [he]
  rw [←Finset.mul_sum,←FiniteRowProjectionGram.sum_right]
  congr 1
  congr 1
  funext c d
  exact (hL (c,d)).symm

/-- Actual finite Borel/scalar covariant rows satisfy the normalized raw-frame identity. -/
lemma boundary_parseval (ψ : DirichletCharacter ℂ q) (K L : ZMod q×ZMod q→ℂ)
    (hL : L∈BoundaryRowSpace.space χ ψ)
    (hprim : ∀ x,¬Nonempty (FiniteTopRows.Row x.1 x.2)→L x=0) :
    (∑ j : SingularCusp χ,(width χ j:ℂ)*
      value (fun c d=>K (c,d)) (fun c d=>raw χ j (c,d))*
      value (fun c d=>raw χ j (c,d)) (fun c d=>L (c,d)))=
      ((q:ℂ)^2*(Nat.totient q:ℂ))*value (fun c d=>K (c,d)) (fun c d=>L (c,d)) := by
  apply parseval χ K L (fun j=>
    L (((RationalCuspAtlas.matrix j.val)⁻¹ 1 0:ZMod q),
      ((RationalCuspAtlas.matrix j.val)⁻¹ 1 1:ZMod q))*((width χ j:ℂ)/(q:ℂ)))
  intro x
  simpa only [mul_assoc] using BoundaryRowFiniteFrame.reconstruction χ ψ L hL hprim x

end DirichletWeylBound.AllCuspRawFrameParseval

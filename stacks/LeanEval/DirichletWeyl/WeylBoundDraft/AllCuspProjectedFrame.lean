module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteBoundaryFrame

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspProjectedFrame
open Classical Complex AllCuspLogPackets AllCuspCellCode AllCuspBoundaryFrame
open AllCuspResidueGram AllCuspFiniteBoundaryFrame
open scoped ComplexConjugate MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal coefficient of a scalar-projected row in the unprojected cusp frame. -/
def coefficient (ψ : DirichletCharacter ℂ q) (i j : SingularCusp χ) : ℂ :=
  row χ i ψ (((RationalCuspAtlas.matrix j.val)⁻¹ 1 0:ZMod q),
    ((RationalCuspAtlas.matrix j.val)⁻¹ 1 1:ZMod q))*((width χ j:ℂ)/(q:ℂ))

lemma expansion (ψ : DirichletCharacter ℂ q) (i : SingularCusp χ) (x : ZMod q×ZMod q) :
    row χ i ψ x=∑ j : SingularCusp χ,coefficient χ ψ i j*raw χ j x := by
  simpa only [coefficient,mul_assoc] using projected_reconstruction χ i ψ x

/-- Extracting an actual projected coefficient by the original residue Gram. -/
lemma raw_inner (ψ : DirichletCharacter ℂ q) (i j : SingularCusp χ) :
    FiniteRowScalarGram.value (fun c d=>raw χ i (c,d)) (fun c d=>row χ j ψ (c,d))=
      coefficient χ ψ j i*((q:ℂ)^2*(Nat.totient q:ℂ)/(width χ i:ℂ)) := by
  have hex : (fun c d=>row χ j ψ (c,d))=(fun c d=>∑ k : SingularCusp χ,coefficient χ ψ j k*raw χ k (c,d)) := by
    funext c d
    exact expansion χ ψ j (c,d)
  rw [hex,FiniteRowProjectionGram.sum_right]
  have he (k : SingularCusp χ) :
      FiniteRowScalarGram.value (fun c d=>raw χ i (c,d))
        (fun c d=>coefficient χ ψ j k*raw χ k (c,d))=
      coefficient χ ψ j k*FiniteRowScalarGram.value (fun c d=>raw χ i (c,d))
        (fun c d=>raw χ k (c,d)) := by
    simp only [FiniteRowScalarGram.value,Finset.mul_sum]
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

lemma gram_conj (K L : ZMod q→ZMod q→ℂ) :
    conj (FiniteRowScalarGram.value K L)=FiniteRowScalarGram.value L K := by
  simp only [FiniteRowScalarGram.value,map_sum,map_mul,conj_conj]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  exact mul_comm _ _

/-- Self-adjointness transfers to the exact width-weighted cusp coefficient matrix. -/
lemma coefficient_adjoint (ψ : DirichletCharacter ℂ q) (i j : SingularCusp χ) :
    (width χ i:ℂ)*coefficient χ ψ i j=
      (width χ j:ℂ)*conj (coefficient χ ψ j i) := by
  have h := FiniteRowProjectionGram.self_adjoint ⟨q,NeZero.pos q⟩
    (fun c d=>raw χ i (c,d)) (fun c d=>raw χ j (c,d)) ψ
  have hi : FiniteRowCharacterProjection.project ⟨q,NeZero.pos q⟩
      (fun c d=>raw χ i (c,d)) ψ=(fun c d=>row χ i ψ (c,d)) := by
    funext c d
    exact (projected_eq χ i ψ (c,d)).symm
  have hj : FiniteRowCharacterProjection.project ⟨q,NeZero.pos q⟩
      (fun c d=>raw χ j (c,d)) ψ=(fun c d=>row χ j ψ (c,d)) := by
    funext c d
    exact (projected_eq χ j ψ (c,d)).symm
  rw [hi,hj] at h
  change FiniteRowScalarGram.value (fun c d : ZMod q=>row χ i ψ (c,d))
    (fun c d : ZMod q=>raw χ j (c,d))=FiniteRowScalarGram.value
      (fun c d : ZMod q=>raw χ i (c,d)) (fun c d : ZMod q=>row χ j ψ (c,d)) at h
  rw [←gram_conj,raw_inner,raw_inner] at h
  simp only [map_mul] at h
  have hr (k : SingularCusp χ) : conj ((q:ℂ)^2*(Nat.totient q:ℂ)/(width χ k:ℂ))=
      (q:ℂ)^2*(Nat.totient q:ℂ)/(width χ k:ℂ) := by simp
  rw [hr] at h
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have ht : (Nat.totient q:ℂ)≠0 := FiniteRowCharacterProjection.totient_ne_zero ⟨q,NeZero.pos q⟩
  have hwi : (width χ i:ℂ)≠0 := by exact_mod_cast (width χ i).ne_zero
  have hwj : (width χ j:ℂ)≠0 := by exact_mod_cast (width χ j).ne_zero
  field_simp [hwi,hwj] at h
  have hh := congrArg conj h
  simp only [map_mul,conj_natCast,conj_conj] at hh
  simpa only [mul_comm] using hh

/-- The finite residue Gram of two projected rows in their exact raw coordinates. -/
lemma projected_inner (ψ φ : DirichletCharacter ℂ q) (i j : SingularCusp χ) :
    FiniteRowScalarGram.value (fun c d=>row χ i ψ (c,d)) (fun c d=>row χ j φ (c,d))=
      ∑ k : SingularCusp χ,conj (coefficient χ ψ i k)*coefficient χ φ j k*
        ((q:ℂ)^2*(Nat.totient q:ℂ)/(width χ k:ℂ)) := by
  have hex : (fun c d=>row χ i ψ (c,d))=(fun c d=>∑ k : SingularCusp χ,coefficient χ ψ i k*raw χ k (c,d)) := by
    funext c d
    exact expansion χ ψ i (c,d)
  rw [hex,FiniteRowProjectionGram.sum_left]
  apply Finset.sum_congr rfl
  intro k _
  have he : FiniteRowScalarGram.value
      (fun c d=>coefficient χ ψ i k*raw χ k (c,d)) (fun c d=>row χ j φ (c,d))=
      conj (coefficient χ ψ i k)*FiniteRowScalarGram.value
        (fun c d=>raw χ k (c,d)) (fun c d=>row χ j φ (c,d)) := by
    simp only [FiniteRowScalarGram.value,map_mul,Finset.mul_sum,mul_assoc]
  rw [he,raw_inner,mul_assoc]

/-- Weighted column orthogonality follows from actual raw normalization and residue orthogonality. -/
lemma coefficient_cross (ψ φ : DirichletCharacter ℂ q) (hne : ψ≠φ) (i k : SingularCusp χ) :
    (∑ j : SingularCusp χ,(width χ j:ℂ)*coefficient χ ψ j i*
      conj (coefficient χ φ j k))=0 := by
  have h := AllCuspBoundaryFrame.projected_residue_orthogonal χ i k ψ φ hne
  rw [projected_inner] at h
  have he (j : SingularCusp χ) :
      (width χ j:ℂ)*coefficient χ ψ j i*conj (coefficient χ φ j k)=
      ((width χ i:ℂ)*(width χ k:ℂ)/((q:ℂ)^2*(Nat.totient q:ℂ)))*
        (conj (coefficient χ ψ i j)*coefficient χ φ k j*
          ((q:ℂ)^2*(Nat.totient q:ℂ)/(width χ j:ℂ))) := by
    have hj : (width χ j:ℂ)≠0 := by exact_mod_cast (width χ j).ne_zero
    have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
    have ht : (Nat.totient q:ℂ)≠0 := FiniteRowCharacterProjection.totient_ne_zero ⟨q,NeZero.pos q⟩
    have hp := coefficient_adjoint χ ψ j i
    have hf := coefficient_adjoint χ φ k j
    apply (mul_right_inj' hj).mp
    field_simp [hq,ht]
    calc
      _=((width χ j:ℂ)*coefficient χ ψ j i)*
        ((width χ j:ℂ)*conj (coefficient χ φ j k)) := by ring
      _=_ := by rw [hp,←hf];ring
  simp_rw [he]
  rw [←Finset.mul_sum,h,mul_zero]

/-- The original cusp-index Gram vanishes between distinct scalar inducing sectors. -/
lemma matrix_cross (ψ φ : DirichletCharacter ℂ q) (hne : ψ≠φ)
    (x y : ZMod q×ZMod q) : AllCuspResidueGram.matrix χ ψ φ x y=0 := by
  unfold AllCuspResidueGram.matrix
  simp only [expansion,map_sum,Finset.sum_mul,Finset.mul_sum,map_mul]
  have hr : (∑ j : SingularCusp χ,∑ i : SingularCusp χ,∑ k : SingularCusp χ,
      (width χ j:ℂ)*(coefficient χ ψ j i*raw χ i x)*
        (conj (coefficient χ φ j k)*conj (raw χ k y)))=
      ∑ i : SingularCusp χ,∑ k : SingularCusp χ,
        (∑ j : SingularCusp χ,(width χ j:ℂ)*coefficient χ ψ j i*
          conj (coefficient χ φ j k))*raw χ i x*conj (raw χ k y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [hr]
  simp only [coefficient_cross χ ψ φ hne,zero_mul,Finset.sum_const_zero]

end DirichletWeylBound.AllCuspProjectedFrame

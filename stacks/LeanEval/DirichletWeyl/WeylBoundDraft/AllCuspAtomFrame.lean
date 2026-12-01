module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspRawFrameParseval
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspProjectedFrame

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspAtomFrame
open Classical Complex AllCuspLogPackets AllCuspCellCode AllCuspBoundaryFrame
open AllCuspResidueGram AllCuspFiniteBoundaryFrame FiniteRowScalarGram
open scoped ComplexConjugate MatrixGroups
variable {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)

/-- A scalar-eigen atom pairs with the actual projected cusp row just as with the raw row. -/
lemma eigen_inner (K : ZMod q×ZMod q→ℂ) (hK : K∈BoundaryRowSpace.space χ ψ)
    (j : SingularCusp χ) :
    value (fun c d=>K (c,d)) (fun c d=>row χ j ψ (c,d))=
      value (fun c d=>K (c,d)) (fun c d=>raw χ j (c,d)) := by
  have hscale (u : (ZMod q)ˣ) (c d : ZMod q) :
      K ((u:ZMod q)*c,(u:ZMod q)*d)=ψ (u:ZMod q)*K (c,d) := hK.2.2 (u:ZMod q) c d
  have he := FiniteRowProjectionGram.on_eigen ⟨q,NeZero.pos q⟩ (fun c d=>K (c,d)) ψ
    hscale
  have h := FiniteRowProjectionGram.self_adjoint ⟨q,NeZero.pos q⟩
    (fun c d=>K (c,d)) (fun c d=>raw χ j (c,d)) ψ
  rw [he] at h
  have hj : FiniteRowCharacterProjection.project ⟨q,NeZero.pos q⟩
      (fun c d=>raw χ j (c,d)) ψ=(fun c d=>row χ j ψ (c,d)) := by
    funext c d
    exact (projected_eq χ j ψ (c,d)).symm
  rw [hj] at h
  exact h.symm

variable {α : Type*} [Fintype α]

/-- Original row-to-atom coefficients are recovered by the genuine counting Gram. -/
lemma atom_inner (A : α→ZMod q×ZMod q→ℂ) (n : α→ℝ)
    (hnorm : ∀ a b,value (fun c d=>A a (c,d)) (fun c d=>A b (c,d))=
      if a=b then (n a:ℂ) else 0)
    (p : SingularCusp χ→α→ℂ)
    (hp : ∀ j x,row χ j ψ x=∑ a : α,p j a*A a x) (a : α) (j : SingularCusp χ) :
    value (fun c d=>A a (c,d)) (fun c d=>row χ j ψ (c,d))=p j a*(n a:ℂ) := by
  have hex : (fun c d=>row χ j ψ (c,d))=(fun c d=>∑ b : α,p j b*A b (c,d)) := by
    funext c d
    exact hp j (c,d)
  rw [hex,FiniteRowProjectionGram.sum_right]
  have he (b : α) : value (fun c d=>A a (c,d)) (fun c d=>p j b*A b (c,d))=
      p j b*value (fun c d=>A a (c,d)) (fun c d=>A b (c,d)) := by
    simp only [value,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  simp only [he,hnorm]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Exact orthogonality and scale of actual cusp-to-atom coefficient columns. -/
lemma coefficient_gram (A : α→ZMod q×ZMod q→ℂ) (n : α→ℝ) (hn : ∀ a,n a≠0)
    (hnorm : ∀ a b,value (fun c d=>A a (c,d)) (fun c d=>A b (c,d))=
      if a=b then (n a:ℂ) else 0)
    (hA : ∀ a,A a∈BoundaryRowSpace.space χ ψ)
    (hprim : ∀ a x,¬Nonempty (FiniteTopRows.Row x.1 x.2)→A a x=0)
    (p : SingularCusp χ→α→ℂ)
    (hp : ∀ j x,row χ j ψ x=∑ a : α,p j a*A a x) (a b : α) :
    (∑ j : SingularCusp χ,(width χ j:ℂ)*p j a*conj (p j b))=
      if a=b then ((q:ℂ)^2*(Nat.totient q:ℂ))/(n a:ℂ) else 0 := by
  have h := AllCuspRawFrameParseval.boundary_parseval χ ψ (A a) (A b) (hA b) (hprim b)
  have he (k : α) (j : SingularCusp χ) :
      value (fun c d=>A k (c,d)) (fun c d=>raw χ j (c,d))=p j k*(n k:ℂ) :=
    (eigen_inner χ ψ (A k) (hA k) j).symm.trans (atom_inner χ ψ A n hnorm p hp k j)
  have hf (j : SingularCusp χ) :
      value (fun c d=>raw χ j (c,d)) (fun c d=>A b (c,d))=conj (p j b)*(n b:ℂ) := by
    rw [←AllCuspProjectedFrame.gram_conj,he,map_mul,conj_ofReal]
  simp only [he,hf,hnorm] at h
  have hs : (∑ j : SingularCusp χ,(width χ j:ℂ)*(p j a*(n a:ℂ))*
      (conj (p j b)*(n b:ℂ)))=
      (∑ j : SingularCusp χ,(width χ j:ℂ)*p j a*conj (p j b))*((n a:ℂ)*(n b:ℂ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs] at h
  have ha : (n a:ℂ)≠0 := ofReal_ne_zero.mpr (hn a)
  have hb : (n b:ℂ)≠0 := ofReal_ne_zero.mpr (hn b)
  apply mul_right_cancel₀ (mul_ne_zero ha hb)
  rw [h]
  split_ifs with hab
  · subst b
    field_simp
  · simp

/-- The literal original equal-scalar cusp Gram in any exhaustive orthogonal admissible atom basis.
All original width factors collapse to q²φ(q), divided by the genuine finite atom squared norms. -/
lemma matrix_eq (A : α→ZMod q×ZMod q→ℂ) (n : α→ℝ) (hn : ∀ a,n a≠0)
    (hnorm : ∀ a b,value (fun c d=>A a (c,d)) (fun c d=>A b (c,d))=
      if a=b then (n a:ℂ) else 0)
    (hA : ∀ a,A a∈BoundaryRowSpace.space χ ψ)
    (hprim : ∀ a x,¬Nonempty (FiniteTopRows.Row x.1 x.2)→A a x=0)
    (p : SingularCusp χ→α→ℂ)
    (hp : ∀ j x,row χ j ψ x=∑ a : α,p j a*A a x)
    (x y : ZMod q×ZMod q) :
    AllCuspResidueGram.matrix χ ψ ψ x y=
      ∑ a : α,((q:ℂ)^2*(Nat.totient q:ℂ)/(n a:ℂ))*A a x*conj (A a y) := by
  unfold AllCuspResidueGram.matrix
  simp only [hp,map_sum,Finset.sum_mul,Finset.mul_sum,map_mul]
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  have hr : (∑ j : SingularCusp χ,∑ a : α,∑ b : α,
      (width χ j:ℂ)*(p j a*A a x)*(conj (p j b)*conj (A b y)))=
      ∑ a : α,∑ b : α,(∑ j : SingularCusp χ,(width χ j:ℂ)*p j a*conj (p j b))*
        A a x*conj (A b y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hr]
  simp only [coefficient_gram χ ψ A n hn hnorm hA hprim p hp]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

end DirichletWeylBound.AllCuspAtomFrame

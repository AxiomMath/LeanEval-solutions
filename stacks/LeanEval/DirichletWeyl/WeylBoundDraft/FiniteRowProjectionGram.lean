module
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowScalarGramCore

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteRowProjectionGram
open Classical Complex FiniteRowScalarGram FiniteRowCharacterProjection
open scoped ComplexConjugate

lemma sum_left {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (K : ι→ZMod q→ZMod q→ℂ) (L : ZMod q→ZMod q→ℂ) :
    value (fun c d=>∑ i,K i c d) L=∑ i,value (K i) L := by
  simp only [value,map_sum,Finset.sum_mul]
  calc
    _=∑ c : ZMod q,∑ i : ι,∑ d : ZMod q,conj (K i c d)*L c d := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _=_ := Finset.sum_comm

lemma sum_right {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (K : ZMod q→ZMod q→ℂ) (L : ι→ZMod q→ZMod q→ℂ) :
    value K (fun c d=>∑ i,L i c d)=∑ i,value K (L i) := by
  simp only [value,Finset.mul_sum]
  calc
    _=∑ c : ZMod q,∑ i : ι,∑ d : ZMod q,conj (K c d)*L i c d := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _=_ := Finset.sum_comm

lemma on_eigen (q : ℕ+) (K : ZMod q→ZMod q→ℂ) (ψ : DirichletCharacter ℂ q)
    (hK : ∀ (u : (ZMod q)ˣ) c d,K ((u:ZMod q)*c) ((u:ZMod q)*d)=ψ u*K c d) :
    project q K ψ=K := by
  funext c d
  unfold project
  simp only [hK]
  have he (u : (ZMod q)ˣ) : ψ (u:ZMod q)*(ψ ((u⁻¹:(ZMod q)ˣ):ZMod q)*K c d)=K c d := by
    rw [←mul_assoc,←map_mul,←Units.val_mul,mul_inv_cancel,Units.val_one,map_one,one_mul]
  simp only [he,Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ (totient_ne_zero q),one_mul]

lemma idempotent (q : ℕ+) (K : ZMod q→ZMod q→ℂ) (ψ : DirichletCharacter ℂ q) :
    project q (project q K ψ) ψ=project q K ψ :=
  on_eigen q _ ψ (project_unit q K ψ)

lemma left_component (q : ℕ+) (K L : ZMod q→ZMod q→ℂ) (ψ : DirichletCharacter ℂ q) :
    value (project q K ψ) L=value (project q K ψ) (project q L ψ) := by
  have hs : (fun c d=>∑ φ : DirichletCharacter ℂ q,project q L φ c d)=L := by
    funext c d
    exact sum_project q L c d
  calc
    _=value (project q K ψ) (fun c d=>∑ φ : DirichletCharacter ℂ q,project q L φ c d) :=
      congrArg (value (project q K ψ)) hs.symm
    _=∑ φ : DirichletCharacter ℂ q,value (project q K ψ) (project q L φ) := sum_right _ _
    _=_ := by
      apply Finset.sum_eq_single ψ
      · intro φ _ hφ
        exact projections K L ψ φ hφ.symm
      · simp

lemma right_component (q : ℕ+) (K L : ZMod q→ZMod q→ℂ) (ψ : DirichletCharacter ℂ q) :
    value K (project q L ψ)=value (project q K ψ) (project q L ψ) := by
  have hs : (fun c d=>∑ φ : DirichletCharacter ℂ q,project q K φ c d)=K := by
    funext c d
    exact sum_project q K c d
  calc
    _=value (fun c d=>∑ φ : DirichletCharacter ℂ q,project q K φ c d) (project q L ψ) :=
      congrArg (fun F=>value F (project q L ψ)) hs.symm
    _=∑ φ : DirichletCharacter ℂ q,value (project q K φ) (project q L ψ) := sum_left _ _
    _=_ := by
      apply Finset.sum_eq_single ψ
      · intro φ _ hφ
        exact projections K L φ ψ hφ
      · simp

lemma self_adjoint (q : ℕ+) (K L : ZMod q→ZMod q→ℂ) (ψ : DirichletCharacter ℂ q) :
    value (project q K ψ) L=value K (project q L ψ) := by
  exact (left_component q K L ψ).trans (right_component q K L ψ).symm

/-- Finite residue Parseval, prior to and independent of the actual cusp-frame normalization. -/
lemma parseval (q : ℕ+) (K L : ZMod q→ZMod q→ℂ) :
    value K L=∑ ψ : DirichletCharacter ℂ q,value (project q K ψ) (project q L ψ) := by
  have hs : (fun c d=>∑ ψ : DirichletCharacter ℂ q,project q K ψ c d)=K := by
    funext c d
    exact sum_project q K c d
  calc
    _=value (fun c d=>∑ ψ : DirichletCharacter ℂ q,project q K ψ c d) L :=
      congrArg (fun F=>value F L) hs.symm
    _=∑ ψ : DirichletCharacter ℂ q,value (project q K ψ) L := sum_left _ _
    _=_ := by
      apply Finset.sum_congr rfl
      intro ψ _
      exact left_component q K L ψ

end DirichletWeylBound.FiniteRowProjectionGram

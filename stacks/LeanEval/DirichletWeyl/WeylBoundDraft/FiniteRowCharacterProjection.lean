module
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteRowCharacterProjection
open Complex

/-- Fourier projection for simultaneous unit scaling of a finite row kernel. -/
def project (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (ψ : DirichletCharacter ℂ q)
    (c d : ZMod q) : ℂ :=
  ((q:ℕ).totient:ℂ)⁻¹*∑ u : (ZMod q)ˣ,ψ (u:ZMod q)*K ((u⁻¹: (ZMod q)ˣ)*c) ((u⁻¹: (ZMod q)ˣ)*d)

lemma totient_ne_zero (q : ℕ+) : ((q:ℕ).totient:ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.mpr q.property).ne'

lemma sum_project (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (c d : ZMod q) :
    (∑ ψ : DirichletCharacter ℂ q,project q K ψ c d)=K c d := by
  classical
  simp only [project,←Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,DirichletCharacter.sum_characters_eq ℂ (n:=(q:ℕ))]
  simp only [Units.val_eq_one,ite_mul,zero_mul]
  simp [totient_ne_zero q]

lemma project_unit (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (ψ : DirichletCharacter ℂ q)
    (a : (ZMod q)ˣ) (c d : ZMod q) :
    project q K ψ ((a:ZMod q)*c) ((a:ZMod q)*d)=ψ (a:ZMod q)*project q K ψ c d := by
  classical
  unfold project
  have he := Equiv.sum_comp (Equiv.mulLeft a) (fun u : (ZMod q)ˣ=>
    ψ (u:ZMod q)*K ((u⁻¹:(ZMod q)ˣ)*((a:ZMod q)*c)) ((u⁻¹:(ZMod q)ˣ)*((a:ZMod q)*d)))
  rw [←he]
  change ((q:ℕ).totient:ℂ)⁻¹*(∑ u : (ZMod q)ˣ,ψ ((a*u: (ZMod q)ˣ):ZMod q)*
    K ((((a*u)⁻¹:(ZMod q)ˣ):ZMod q)*((a:ZMod q)*c))
      ((((a*u)⁻¹:(ZMod q)ˣ):ZMod q)*((a:ZMod q)*d)))=_
  simp only [Units.val_mul,map_mul,mul_inv_rev,Units.val_mul]
  have hs (u : (ZMod q)ˣ) :
      ((u⁻¹: (ZMod q)ˣ):ZMod q)*((a⁻¹: (ZMod q)ˣ):ZMod q)*((a:ZMod q)*c)=
        ((u⁻¹: (ZMod q)ˣ):ZMod q)*c := by simp [mul_assoc]
  have ht (u : (ZMod q)ˣ) :
      ((u⁻¹: (ZMod q)ˣ):ZMod q)*((a⁻¹: (ZMod q)ˣ):ZMod q)*((a:ZMod q)*d)=
        ((u⁻¹: (ZMod q)ˣ):ZMod q)*d := by simp [mul_assoc]
  simp only [hs,ht,mul_assoc,←Finset.mul_sum]
  ring

lemma project_nonunit (q : ℕ+) (K : ZMod q → ZMod q → ℂ)
    (hK : ∀ a c d : ZMod q,¬IsUnit a→K (a*c) (a*d)=0)
    (ψ : DirichletCharacter ℂ q) (a c d : ZMod q) (ha : ¬IsUnit a) :
    project q K ψ (a*c) (a*d)=0 := by
  classical
  unfold project
  have he (u : (ZMod q)ˣ) :
      K (((u⁻¹: (ZMod q)ˣ):ZMod q)*(a*c)) (((u⁻¹: (ZMod q)ˣ):ZMod q)*(a*d))=0 := by
    rw [mul_left_comm (((u⁻¹: (ZMod q)ˣ):ZMod q)) a c,
      mul_left_comm (((u⁻¹: (ZMod q)ˣ):ZMod q)) a d]
    exact hK a _ _ ha
  simp only [he,mul_zero,Finset.sum_const_zero]

/-- Every projection is a full residue-scaling eigenkernel, including nonunits. -/
lemma project_scaling (q : ℕ+) (K : ZMod q → ZMod q → ℂ)
    (hK : ∀ a c d : ZMod q,¬IsUnit a→K (a*c) (a*d)=0)
    (ψ : DirichletCharacter ℂ q) (a c d : ZMod q) :
    project q K ψ (a*c) (a*d)=ψ a*project q K ψ c d := by
  by_cases ha : IsUnit a
  · rcases ha with ⟨u,rfl⟩
    exact project_unit q K ψ u c d
  · rw [project_nonunit q K hK ψ a c d ha,ψ.map_nonunit ha,zero_mul]

end DirichletWeylBound.FiniteRowCharacterProjection

module

public import CFSG.Open.StatedDefs
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Reindex

public section

namespace CFSG.LeanEval.Ore.PSpOne

open CFSG.Open Matrix

/-- reindexing `Fin 2 ≃ Fin 1 ⊕ Fin 1` -/
@[expose] def e : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin (1 + 1)).symm

@[expose] def toGLsum (K : Type) [Field K] : GL (Fin 2) K →* GL (Fin 1 ⊕ Fin 1) K :=
  Units.map (Matrix.reindexAlgEquiv K K e).toMonoidHom

lemma toGLsum_coe (K : Type) [Field K] (A : GL (Fin 2) K) :
    ((toGLsum K A : GL (Fin 1 ⊕ Fin 1) K) : Matrix _ _ K) = Matrix.reindex e e (A : Matrix _ _ K) := by
  simp [toGLsum]

lemma mem_sp (K : Type) [Field K] (A : SpecialLinearGroup (Fin 2) K) :
    toGLsum K (Matrix.SpecialLinearGroup.toGL A) ∈ StatedSp 1 K := by
  unfold StatedSp
  apply Subgroup.subset_closure
  have hd : (A : Matrix (Fin 2) (Fin 2) K).det = 1 := A.2
  rw [Matrix.det_fin_two] at hd
  show (_ : Matrix _ _ K)ᵀ * _ * _ = _
  have hc : ((Matrix.SpecialLinearGroup.toGL A : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = A := rfl
  rw [toGLsum_coe, hc]
  have h0 : (finSumFinEquiv (Sum.inl (0 : Fin 1)) : Fin (1+1)) = 0 := rfl
  have h1 : (finSumFinEquiv (Sum.inr (0 : Fin 1)) : Fin (1+1)) = 1 := rfl
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, e, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks, Matrix.transpose_apply, h0, h1] <;> first | ring1 | linear_combination hd | linear_combination -hd


lemma det_of_gram (K : Type) [Field K] (g : GL (Fin 1 ⊕ Fin 1) K)
    (h : (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K)ᵀ *
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) *
      (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) =
      Matrix.fromBlocks 0 1 (-1) 0) :
    (Matrix.reindex e.symm e.symm (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K)).det = 1 := by
  have h2 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inr 0)
  rw [Matrix.det_fin_two]
  have h0 : (finSumFinEquiv (Sum.inl (0 : Fin 1)) : Fin (1+1)) = 0 := rfl
  have h1 : (finSumFinEquiv (Sum.inr (0 : Fin 1)) : Fin (1+1)) = 1 := rfl
  have e0 : e (0 : Fin 2) = Sum.inl 0 := rfl
  have e1 : e (1 : Fin 2) = Sum.inr 0 := rfl
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.fromBlocks, Matrix.transpose_apply, e0, e1] at h2 ⊢
  linear_combination h2

def f (K : Type) [Field K] : SpecialLinearGroup (Fin 2) K →* GL (Fin 1 ⊕ Fin 1) K :=
  (toGLsum K).comp Matrix.SpecialLinearGroup.toGL

def ψ (K : Type) [Field K] : SpecialLinearGroup (Fin 2) K →* StatedProj (StatedSp 1 K) :=
  (QuotientGroup.mk' _).comp ((f K).codRestrict (StatedSp 1 K) (mem_sp K))

lemma ψ_surj (K : Type) [Field K] : Function.Surjective (ψ K) := by
  intro y
  induction y using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨x, hx⟩ := x
    have : x ∈ (f K).range := by
      have hle : StatedSp 1 K ≤ (f K).range := by
        unfold StatedSp
        refine (Subgroup.closure_le _).2 fun g hg => ?_
        have hdet := det_of_gram K g hg
        refine ⟨⟨Matrix.reindex e.symm e.symm (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K), hdet⟩, ?_⟩
        apply Units.ext
        have hc : ((Matrix.SpecialLinearGroup.toGL ⟨Matrix.reindex e.symm e.symm (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K), hdet⟩ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = Matrix.reindex e.symm e.symm (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) := rfl
        simp only [f, MonoidHom.comp_apply]
        show ((toGLsum K (Matrix.SpecialLinearGroup.toGL _) : GL (Fin 1 ⊕ Fin 1) K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) = _
        rw [toGLsum_coe, hc]
        ext i j
        simp
      exact hle hx
    obtain ⟨A, hA⟩ := this
    exact ⟨A, by simp only [ψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply]; congr 1; exact Subtype.ext hA⟩


lemma scalar_coe (ι : Type) [Fintype ι] [DecidableEq ι] (K : Type) [Field K] (c : Kˣ) :
    ((Matrix.GeneralLinearGroup.scalar ι (R := K) c : GL ι K) : Matrix ι ι K) = Matrix.scalar ι (c : K) := by
  simp [Matrix.GeneralLinearGroup.scalar]

lemma ker_ψ (K : Type) [Field K] (A : SpecialLinearGroup (Fin 2) K) :
    ψ K A = 1 ↔ A ∈ Subgroup.center (SpecialLinearGroup (Fin 2) K) := by
  rw [ψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, Matrix.SpecialLinearGroup.mem_center_iff]
  change f K A ∈ StatedScalars _ K ↔ _
  unfold StatedScalars
  rw [MonoidHom.mem_range]
  have hf : ((f K A : GL (Fin 1 ⊕ Fin 1) K) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) =
      Matrix.reindex e e (A : Matrix (Fin 2) (Fin 2) K) := toGLsum_coe K _
  have hs : ∀ r : K, Matrix.reindex e e (Matrix.scalar (Fin 2) r) =
      Matrix.scalar (Fin 1 ⊕ Fin 1) r := by
    intro r
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, e.symm.injective.eq_iff]
  constructor
  · rintro ⟨x, hx⟩
    have h1 := congrArg (fun g : GL (Fin 1 ⊕ Fin 1) K => (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K)) hx
    simp only [scalar_coe, hf] at h1
    rw [← hs] at h1
    have h2 := (Matrix.reindex e e).injective h1
    refine ⟨x, ?_, h2⟩
    have hd : (A : Matrix (Fin 2) (Fin 2) K).det = 1 := A.2
    rw [← h2] at hd
    simpa [Matrix.det_fin_two, Matrix.scalar_apply, sq] using hd
  · rintro ⟨r, hr, h⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr
    refine ⟨Units.mk0 r hr0, Units.ext ?_⟩
    rw [scalar_coe, hf, ← h, hs]
    rfl


/-- `PSL₂(K) ≃* PSp₂(K)`. -/
noncomputable def pslEquiv (K : Type) [Field K] :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) K ≃* StatedProj (StatedSp 1 K) :=
  (QuotientGroup.quotientMulEquivOfEq (by
    ext A; rw [MonoidHom.mem_ker, ker_ψ] : Subgroup.center (SpecialLinearGroup (Fin 2) K) = (ψ K).ker)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (ψ K) (ψ_surj K))

end CFSG.LeanEval.Ore.PSpOne

module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Extending a hom on `SL₂(𝔽₃)` to `GL₂(𝔽₃) = SL₂(𝔽₃) ⋊ ⟨diag(1,-1)⟩`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open Matrix

/-- `diag(1,-1)` over `𝔽₃`. -/
@[expose] def Dm : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 0; 0, -1]

theorem Dm_mul_self : Dm * Dm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Dm, Matrix.mul_apply, Fin.sum_univ_two]

theorem Dm_det : Dm.det = -1 := by simp [Dm, Matrix.det_fin_two]

theorem zmod3_cases (x : ZMod 3) (h : x ≠ 0) : x = 1 ∨ x = -1 := by
  revert x; decide

theorem det_ne_one_of {g : GL (Fin 2) (ZMod 3)} (h : ¬ (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1) :
    (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = -1 := by
  have h0 : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det ≠ 0 := by
    have := g.det.ne_zero
    rwa [Matrix.GeneralLinearGroup.val_det_apply] at this
  exact (zmod3_cases _ h0).resolve_left h

/-- `diag(1,-1)` in `GL₂(𝔽₃)`. -/
@[expose] def Dgl : GL (Fin 2) (ZMod 3) :=
  ⟨Dm, Dm, Dm_mul_self, Dm_mul_self⟩

variable {G : Type*} [Group G]

/-- the lift -/
def liftGL (ρ : SpecialLinearGroup (Fin 2) (ZMod 3) →* G) (t : G) (g : GL (Fin 2) (ZMod 3)) : G :=
  if h : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1 then ρ ⟨g, h⟩
  else ρ ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm, by
    rw [Matrix.det_mul, det_ne_one_of h, Dm_det]; norm_num⟩ * t

theorem liftGL_of_det (ρ : SpecialLinearGroup (Fin 2) (ZMod 3) →* G) (t : G)
    {g : GL (Fin 2) (ZMod 3)} (h : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1) :
    liftGL ρ t g = ρ ⟨g, h⟩ := by
  simp [liftGL, h]

theorem liftGL_of_ne (ρ : SpecialLinearGroup (Fin 2) (ZMod 3) →* G) (t : G)
    {g : GL (Fin 2) (ZMod 3)} (h : ¬ (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1)
    (hp : ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm).det = 1) :
    liftGL ρ t g = ρ ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm, hp⟩ * t := by
  simp [liftGL, h]

theorem Dm_mul_Dm_mul (x : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Dm * (Dm * x) = x := by
  rw [← Matrix.mul_assoc, Dm_mul_self, Matrix.one_mul]

theorem ρ_mul_eq (ρ : SpecialLinearGroup (Fin 2) (ZMod 3) →* G) {X A B : SpecialLinearGroup (Fin 2) (ZMod 3)}
    (h : (X : Matrix (Fin 2) (Fin 2) (ZMod 3)) = A * B) : ρ X = ρ A * ρ B := by
  rw [← map_mul]; exact congrArg ρ (Subtype.ext (by simpa using h))

theorem liftGL_mul (ρ : SpecialLinearGroup (Fin 2) (ZMod 3) →* G) (t : G) (ht : t * t = 1)
    (hconj : ∀ A B : SpecialLinearGroup (Fin 2) (ZMod 3),
      (B : Matrix (Fin 2) (Fin 2) (ZMod 3)) = Dm * A * Dm → t * ρ A * t = ρ B)
    (g h : GL (Fin 2) (ZMod 3)) : liftGL ρ t (g * h) = liftGL ρ t g * liftGL ρ t h := by
  have hd : ((g * h : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)).det =
      (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det * (h : Matrix (Fin 2) (Fin 2) (ZMod 3)).det := by
    rw [Units.val_mul, Matrix.det_mul]
  have hDD := Dm_mul_self
  have hmn : ((1 : ZMod 3)) ≠ -1 := by decide
  by_cases hg : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1 <;>
    by_cases hh : (h : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1
  · have h1 : ((g * h : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1 := by
      rw [hd, hg, hh]; simp
    rw [liftGL_of_det ρ t hg, liftGL_of_det ρ t hh, liftGL_of_det ρ t h1]
    exact ρ_mul_eq ρ (by simp)
  · have hh' := det_ne_one_of hh
    have hn : ¬ ((g * h : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1 := by
      rw [hd, hg, hh']; simpa using hmn.symm
    have hp : ((h : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm).det = 1 := by
      rw [Matrix.det_mul, hh', Dm_det]; norm_num
    have hp2 : (((g * h : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm).det = 1 := by
      rw [Matrix.det_mul, hd, hg, hh', Dm_det]; norm_num
    rw [liftGL_of_det ρ t hg, liftGL_of_ne ρ t hh hp, liftGL_of_ne ρ t hn hp2,
      ρ_mul_eq ρ (X := ⟨_, hp2⟩) (A := ⟨g, hg⟩) (B := ⟨_, hp⟩) (by simp [Matrix.mul_assoc]), mul_assoc]
  · have hg' := det_ne_one_of hg
    have hn : ¬ ((g * h : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1 := by
      rw [hd, hg', hh]; simpa using hmn.symm
    have hp : ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm).det = 1 := by
      rw [Matrix.det_mul, hg', Dm_det]; norm_num
    have hp2 : (((g * h : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm).det = 1 := by
      rw [Matrix.det_mul, hd, hg', hh, Dm_det]; norm_num
    have hpc : (Dm * (h : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, hh, Dm_det]; norm_num
    rw [liftGL_of_ne ρ t hg hp, liftGL_of_det ρ t hh, liftGL_of_ne ρ t hn hp2]
    have := hconj ⟨h, hh⟩ ⟨Dm * (h : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm, hpc⟩ rfl
    rw [ρ_mul_eq ρ (X := ⟨_, hp2⟩) (A := ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm, hp⟩)
      (B := ⟨Dm * (h : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm, hpc⟩)
      (by simp [Matrix.mul_assoc, Dm_mul_Dm_mul]), ← this]
    simp only [mul_assoc, ht, mul_one]
  · have hg' := det_ne_one_of hg
    have hh' := det_ne_one_of hh
    have h1 : ((g * h : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1 := by
      rw [hd, hg', hh']; norm_num
    have hp : ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm).det = 1 := by
      rw [Matrix.det_mul, hg', Dm_det]; norm_num
    have hp' : ((h : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm).det = 1 := by
      rw [Matrix.det_mul, hh', Dm_det]; norm_num
    have hpc : (Dm * ((h : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm) * Dm).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hh', Dm_det]; norm_num
    rw [liftGL_of_ne ρ t hg hp, liftGL_of_ne ρ t hh hp', liftGL_of_det ρ t h1]
    have := hconj ⟨_, hp'⟩ ⟨_, hpc⟩ rfl
    rw [ρ_mul_eq ρ (X := ⟨_, h1⟩) (A := ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm, hp⟩)
      (B := ⟨_, hpc⟩) (by simp [Matrix.mul_assoc, Dm_mul_Dm_mul, hDD]), ← this]
    simp only [mul_assoc]

theorem exists_gl2_ext (ρ : SpecialLinearGroup (Fin 2) (ZMod 3) →* G) (t : G) (ht : t * t = 1)
    (hconj : ∀ A B : SpecialLinearGroup (Fin 2) (ZMod 3),
      (B : Matrix (Fin 2) (Fin 2) (ZMod 3)) = Dm * A * Dm → t * ρ A * t = ρ B) :
    ∃ f : GL (Fin 2) (ZMod 3) →* G,
      (∀ A : SpecialLinearGroup (Fin 2) (ZMod 3), f (SpecialLinearGroup.toGL A) = ρ A) ∧
      f Dgl = t ∧
      ∀ g, (∃ A, f g = ρ A) ∨ ∃ A, f g = ρ A * t := by
  refine ⟨MonoidHom.mk' (liftGL ρ t) (liftGL_mul ρ t ht hconj), ?_, ?_, ?_⟩
  · intro A
    show liftGL ρ t _ = _
    rw [liftGL_of_det ρ t (by simp)]
    rfl
  · show liftGL ρ t Dgl = t
    have hne : ¬ (Dgl : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1 := by
      show ¬ Dm.det = 1
      rw [Dm_det]; decide
    have hp : ((Dgl : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm).det = 1 := by
      show (Dm * Dm).det = 1
      rw [Dm_mul_self]; simp
    rw [liftGL_of_ne ρ t hne hp]
    have : (⟨(Dgl : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm, hp⟩ : SpecialLinearGroup (Fin 2) (ZMod 3)) =
        (1 : SpecialLinearGroup (Fin 2) (ZMod 3)) :=
      Subtype.ext (by show Dm * Dm = 1; exact Dm_mul_self)
    rw [this, map_one, one_mul]
  · intro g
    show (∃ A, liftGL ρ t g = ρ A) ∨ ∃ A, liftGL ρ t g = ρ A * t
    by_cases hg : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1
    · exact Or.inl ⟨_, liftGL_of_det ρ t hg⟩
    · have hp : ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) * Dm).det = 1 := by
        rw [Matrix.det_mul, det_ne_one_of hg, Dm_det]; norm_num
      exact Or.inr ⟨_, liftGL_of_ne ρ t hg hp⟩

end CFSG.LeanEval.Ore.ExcResidue.F4Three

module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinAut

/-!
# Diagonal entries of the standard Levi element (node `om_lf_spinstab`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem levGL_colX (a b : Fin m → Kˣ) (H : GL κ K) (i : Fin m) (r : OI m κ) :
    (levGL a b H : Matrix (OI m κ) (OI m κ) K) r (.inl (.inl i)) =
      if r = .inl (.inl i) then (a i : K) else 0 := by
  rw [levGL_val]
  rcases r with (j | k) | j <;> (simp [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, eq_comm]; try (split_ifs <;> simp_all))

theorem levGL_colY (a b : Fin m → Kˣ) (H : GL κ K) (i : Fin m) (r : OI m κ) :
    (levGL a b H : Matrix (OI m κ) (OI m κ) K) r (.inr i) =
      if r = .inr i then (b i : K) else 0 := by
  rw [levGL_val]
  rcases r with (j | k) | j <;> (simp [Matrix.diagonal_apply, eq_comm]; try (split_ifs <;> simp_all))

theorem levGL_rowX (a b : Fin m → Kˣ) (H : GL κ K) (i : Fin m) (q : OI m κ) :
    (levGL a b H : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) q =
      if q = .inl (.inl i) then (a i : K) else 0 := by
  rw [levGL_val]
  rcases q with (j | k) | j <;> (simp [Matrix.diagonal_apply]; try (split_ifs <;> simp_all))

theorem levGL_rowY (a b : Fin m → Kˣ) (H : GL κ K) (i : Fin m) (q : OI m κ) :
    (levGL a b H : Matrix (OI m κ) (OI m κ) K) (.inr i) q =
      if q = .inr i then (b i : K) else 0 := by
  rw [levGL_val]
  rcases q with (j | k) | j <;> (simp [Matrix.diagonal_apply]; try (split_ifs <;> simp_all))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem lev_hcol (e : ι ≃ OI m κ) (a b : Fin m → Kˣ) (H : GL κ K) (x y : ι) (j : Fin m)
    (hT : e x = .inl (.inl j)) (hF : e y = .inr j) (r : ι) :
    ((levGL a b H : Matrix (OI m κ) (OI m κ) K) (e r) (e x) = if r = x then (a j : K) else 0) ∧
    ((levGL a b H : Matrix (OI m κ) (OI m κ) K) (e r) (e y) = if r = y then (b j : K) else 0) := by
  refine ⟨?_, ?_⟩
  · rw [hT, levGL_colX, ← hT]; simp [e.injective.eq_iff]
  · rw [hF, levGL_colY, ← hF]; simp [e.injective.eq_iff]

theorem lev_hrow (e : ι ≃ OI m κ) (a b : Fin m → Kˣ) (H : GL κ K) (x y : ι) (j : Fin m)
    (hT : e x = .inl (.inl j)) (hF : e y = .inr j) (q : ι) :
    ((levGL a b H : Matrix (OI m κ) (OI m κ) K) (e x) (e q) = if q = x then (a j : K) else 0) ∧
    ((levGL a b H : Matrix (OI m κ) (OI m κ) K) (e y) (e q) = if q = y then (b j : K) else 0) := by
  refine ⟨?_, ?_⟩
  · rw [hT, levGL_rowX, ← hT]; simp [e.injective.eq_iff]
  · rw [hF, levGL_rowY, ← hF]; simp [e.injective.eq_iff]

end NikolovSegal.Quasisimple.LargeField.O

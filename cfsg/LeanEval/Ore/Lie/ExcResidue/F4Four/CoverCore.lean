module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.PendingDefs
public import LeanEval.Ore.Lie.ExcResidue.MatCover.GF4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.PairCover

/-!
# Elements of `L` as pairs of matrices with equal determinant (F4(4), Levi a)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.LeanEval.Ore.ExcResidue

variable {K : Type} [Field K]

lemma det_zD_fst (w : Kˣ) : Matrix.GeneralLinearGroup.det (zD (K := K) w).1 = w⁻¹ := by
  apply Units.ext
  simp [zD, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_diagonal, Fin.prod_univ_succ]

lemma det_zD_snd (w : Kˣ) : Matrix.GeneralLinearGroup.det (zD (K := K) w).2 = w⁻¹ := by
  apply Units.ext
  simp [zD, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_diagonal, Fin.prod_univ_succ]

lemma toGL_mk {n : ℕ} (a : GL (Fin n) K) (h : (a : Matrix (Fin n) (Fin n) K).det = 1) :
    Matrix.SpecialLinearGroup.toGL (⟨(a : Matrix (Fin n) (Fin n) K), h⟩ :
      Matrix.SpecialLinearGroup (Fin n) K) = a := by
  apply Units.ext
  rfl

lemma elt_of_det (w : Kˣ) (hgen : ∀ u : Kˣ, ∃ k : ℕ, k < 3 ∧ u = w ^ k) (g : Amb K)
    (h : Matrix.GeneralLinearGroup.det g.1 = Matrix.GeneralLinearGroup.det g.2) :
    ∃ (P : G1 K) (k : ℕ), k < 3 ∧ g = elt w (P, k) := by
  obtain ⟨k, hk, hu⟩ := hgen (Matrix.GeneralLinearGroup.det g.1)⁻¹
  have hd1 : Matrix.GeneralLinearGroup.det g.1 = (w⁻¹) ^ k := by
    rw [← inv_inv (Matrix.GeneralLinearGroup.det g.1), hu, inv_pow]
  have hd2 : Matrix.GeneralLinearGroup.det g.2 = (w⁻¹) ^ k := h ▸ hd1
  set a1 : GL (Fin 3) K := g.1 * ((zD w).1 ^ k)⁻¹ with ha1
  set a2 : GL (Fin 2) K := g.2 * ((zD w).2 ^ k)⁻¹ with ha2
  have hda1 : Matrix.GeneralLinearGroup.det a1 = 1 := by
    rw [ha1, map_mul, map_inv, map_pow, det_zD_fst, hd1, mul_inv_cancel]
  have hda2 : Matrix.GeneralLinearGroup.det a2 = 1 := by
    rw [ha2, map_mul, map_inv, map_pow, det_zD_snd, hd2, mul_inv_cancel]
  have h1 : (a1 : Matrix (Fin 3) (Fin 3) K).det = 1 := by
    have := congrArg Units.val hda1
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
  have h2 : (a2 : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    have := congrArg Units.val hda2
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
  refine ⟨(⟨(a1 : Matrix (Fin 3) (Fin 3) K), h1⟩, ⟨(a2 : Matrix (Fin 2) (Fin 2) K), h2⟩), k, hk, ?_⟩
  have e1 := toGL_mk a1 h1
  have e2 := toGL_mk a2 h2
  apply Prod.ext
  · show g.1 = Matrix.SpecialLinearGroup.toGL ⟨(a1 : Matrix (Fin 3) (Fin 3) K), h1⟩ * (zD w).1 ^ k
    rw [e1, ha1, inv_mul_cancel_right]
  · show g.2 = Matrix.SpecialLinearGroup.toGL ⟨(a2 : Matrix (Fin 2) (Fin 2) K), h2⟩ * (zD w).2 ^ k
    rw [e2, ha2, inv_mul_cancel_right]

lemma det_elt (w : Kˣ) (A : G1 K) (a : ℕ) :
    Matrix.GeneralLinearGroup.det (elt w (A, a)).1 = (w⁻¹) ^ a ∧
    Matrix.GeneralLinearGroup.det (elt w (A, a)).2 = (w⁻¹) ^ a := by
  have h1 : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A.1) = 1 := by
    apply Units.ext; simp [Matrix.GeneralLinearGroup.val_det_apply]
  have h2 : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A.2) = 1 := by
    apply Units.ext; simp [Matrix.GeneralLinearGroup.val_det_apply]
  constructor
  · show Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A.1 * (zD w).1 ^ a) = _
    rw [map_mul, map_pow, h1, det_zD_fst, one_mul]
  · show Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL A.2 * (zD w).2 ^ a) = _
    rw [map_mul, map_pow, h2, det_zD_snd, one_mul]

/-- Conversion of the pair cover (matrix level) to the `elt` form. -/
theorem cover_elt (par : Bool → Amb GF4 → Amb GF4) (w : GF4ˣ) (hgen : ∀ u : GF4ˣ, ∃ k : ℕ, k < 3 ∧ u = w ^ k)
    (src : List (G1 GF4 × ℕ)) (entries : List PEntry)
    (hent : ∀ e ∈ entries, ∃ s ∈ src, ∃ opt : Bool,
      e.S3 = ((elt w s).1 : Matrix (Fin 3) (Fin 3) GF4) ∧ e.S2 = ((elt w s).2 : Matrix (Fin 2) (Fin 2) GF4) ∧
      e.T3 = ((par opt (elt w s)).1 : Matrix (Fin 3) (Fin 3) GF4) ∧
      e.T2 = ((par opt (elt w s)).2 : Matrix (Fin 2) (Fin 2) GF4))
    (hpair : ∀ (g3 : Matrix (Fin 3) (Fin 3) GF4) (g2 : Matrix (Fin 2) (Fin 2) GF4), g3.det ≠ 0 →
      g3.det = g2.det → ∃ e ∈ entries, ∃ (P3 Pi3 Q3 Qi3 : Matrix (Fin 3) (Fin 3) GF4)
        (P2 Pi2 Q2 Qi2 : Matrix (Fin 2) (Fin 2) GF4),
        P3 * Pi3 = 1 ∧ Pi3 * P3 = 1 ∧ Q3 * Qi3 = 1 ∧ Qi3 * Q3 = 1 ∧
        P2 * Pi2 = 1 ∧ Pi2 * P2 = 1 ∧ Q2 * Qi2 = 1 ∧ Qi2 * Q2 = 1 ∧
        g3 = P3 * e.S3 * Pi3 * (Q3 * e.T3 * Qi3) ∧ g2 = P2 * e.S2 * Pi2 * (Q2 * e.T2 * Qi2) ∧
        P3.det = P2.det ∧ Q3.det = Q2.det) :
    ∀ (A : G1 GF4) (a : ℕ), a < 3 → ∃ s ∈ src, ∃ opt : Bool, ∃ P Q : G1 GF4 × ℕ,
      elt w (A, a) = elt w P * elt w s * (elt w P)⁻¹ * (elt w Q * par opt (elt w s) * (elt w Q)⁻¹) := by
  intro A a _
  obtain ⟨hd1, hd2⟩ := det_elt w A a
  have hdet : ((elt w (A, a)).1 : Matrix (Fin 3) (Fin 3) GF4).det =
      ((elt w (A, a)).2 : Matrix (Fin 2) (Fin 2) GF4).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply,
      hd1, hd2]
  obtain ⟨e, he, P3, Pi3, Q3, Qi3, P2, Pi2, Q2, Qi2, hp3, hp3', hq3, hq3', hp2, hp2', hq2, hq2',
    hg3, hg2, hdP, hdQ⟩ := hpair _ _ (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.ne_zero _) hdet
  obtain ⟨s, hs, opt, hS3, hS2, hT3, hT2⟩ := hent e he
  let p : Amb GF4 := (⟨P3, Pi3, hp3, hp3'⟩, ⟨P2, Pi2, hp2, hp2'⟩)
  let q : Amb GF4 := (⟨Q3, Qi3, hq3, hq3'⟩, ⟨Q2, Qi2, hq2, hq2'⟩)
  have hpd : Matrix.GeneralLinearGroup.det p.1 = Matrix.GeneralLinearGroup.det p.2 := by
    apply Units.ext
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdP
  have hqd : Matrix.GeneralLinearGroup.det q.1 = Matrix.GeneralLinearGroup.det q.2 := by
    apply Units.ext
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using hdQ
  obtain ⟨P, kP, -, hP⟩ := elt_of_det w hgen p hpd
  obtain ⟨Q, kQ, -, hQ⟩ := elt_of_det w hgen q hqd
  refine ⟨s, hs, opt, (P, kP), (Q, kQ), ?_⟩
  rw [← hP, ← hQ]
  apply Prod.ext
  · apply Units.ext
    simp only [Prod.fst_mul, Prod.fst_inv, Units.val_mul]
    rw [hg3, hS3, hT3]
    rfl
  · apply Units.ext
    simp only [Prod.snd_mul, Prod.snd_inv, Units.val_mul]
    rw [hg2, hS2, hT2]
    rfl

end CFSG.LeanEval.Ore.ExcResidue.F4Four

module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.CoverCore
public import LeanEval.Ore.Lie.ExcResidue.F4Four.Theta
public import LeanEval.Ore.Lie.ExcResidue.F4Four.SrcData
public import LeanEval.Ore.Lie.ExcResidue.MatCover.PairData

/-!
# F4(4), piece (e): the finite cover over `GF4`

Every element of `L` (cosets `a = 0,1,2`) is `c₀ · d₀` with `c₀ ~ s` a certified source and
`d₀ ~ partner opt s`, over `GF4` with `w = wG`.  The table is `MatCover.PairData` (300 classes).
-/

public noncomputable section

open scoped Matrix

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.LeanEval.Ore.ExcResidue CFSG.LeanEval.Ore.ExcResidue.MatCover4
  CFSG.LeanEval.Ore.ExcResidue.F4Four.Data

/-- partner via the real `theta`: `false ↦ x⁻¹`, `true ↦ θ(x⁻¹)` -/
@[expose] def partnerT {K : Type} [Field K] (opt : Bool) (x : Amb K) : Amb K :=
  if opt then theta x⁻¹ else x⁻¹

/-- the three certified sources over `GF4` -/
@[expose] def srcGF4 : List (G1 GF4 × ℕ) :=
  [((twProdC GF4 2 s0_l3, twProdC GF4 1 s0_l2), 2), ((twProdC GF4 2 s1_l3, twProdC GF4 1 s1_l2), 1),
   ((twProdC GF4 2 s2_l3, twProdC GF4 1 s2_l2), 0)]

lemma elt_fst_val (w : GF4ˣ) (P : G1 GF4) (n : ℕ) :
    ((elt w (P, n)).1 : Matrix (Fin 3) (Fin 3) GF4) =
      (P.1 : Matrix (Fin 3) (Fin 3) GF4) * (Matrix.diagonal ![1, 1, ((w⁻¹ : GF4ˣ) : GF4)]) ^ n := by
  simp [elt, incG1, zD, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_pow_eq_pow_val]

lemma elt_snd_val (w : GF4ˣ) (P : G1 GF4) (n : ℕ) :
    ((elt w (P, n)).2 : Matrix (Fin 2) (Fin 2) GF4) =
      (P.2 : Matrix (Fin 2) (Fin 2) GF4) * (Matrix.diagonal ![((w⁻¹ : GF4ˣ) : GF4), 1]) ^ n := by
  simp [elt, incG1, zD, Matrix.GeneralLinearGroup.mkOfDetNeZero, Units.val_pow_eq_pow_val]

lemma gl_inv_val {n : ℕ} (u : GL (Fin n) GF4) (T : Matrix (Fin n) (Fin n) GF4)
    (h : (u : Matrix (Fin n) (Fin n) GF4) * T = 1) :
    ((u⁻¹ : GL (Fin n) GF4) : Matrix (Fin n) (Fin n) GF4) = T := by
  calc ((u⁻¹ : GL (Fin n) GF4) : Matrix (Fin n) (Fin n) GF4)
      = ((u⁻¹ : GL (Fin n) GF4) : Matrix (Fin n) (Fin n) GF4) * ((u : Matrix (Fin n) (Fin n) GF4) * T) := by
        rw [h, Matrix.mul_one]
    _ = T := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp

lemma theta_inv_fst (x : Amb GF4) : ((theta x⁻¹).1 : Matrix (Fin 3) (Fin 3) GF4) =
    Wm * (x.1 : Matrix (Fin 3) (Fin 3) GF4)ᵀ * Wm := by
  show ((phi1 (x.1⁻¹) : GL (Fin 3) GF4) : Matrix (Fin 3) (Fin 3) GF4) = _
  rw [phi1_coe, inv_inv]

lemma theta_inv_snd (x : Amb GF4) : ((theta x⁻¹).2 : Matrix (Fin 2) (Fin 2) GF4) =
    ((x.2⁻¹ : GL (Fin 2) GF4) : Matrix (Fin 2) (Fin 2) GF4) *
      algebraMap GF4 (Matrix (Fin 2) (Fin 2) GF4) (((x.2 : Matrix (Fin 2) (Fin 2) GF4).det)⁻¹ ^ 2) := by
  show ((x.2⁻¹ * scalGL (Matrix.GeneralLinearGroup.det (x.2⁻¹) ^ 2) : GL (Fin 2) GF4) :
    Matrix (Fin 2) (Fin 2) GF4) = _
  rw [Units.val_mul, scalGL_coe, map_inv]
  congr 2
  simp [Matrix.GeneralLinearGroup.val_det_apply]

lemma hent_false (x : Amb GF4) (e : PEntryR)
    (h1 : bitMat4 3 e.S3 = (x.1 : Matrix (Fin 3) (Fin 3) GF4))
    (h2 : bitMat4 2 e.S2 = (x.2 : Matrix (Fin 2) (Fin 2) GF4))
    (h3 : bitMat4 3 e.S3 * bitMat4 3 e.T3 = 1) (h4 : bitMat4 2 e.S2 * bitMat4 2 e.T2 = 1) :
    bitMat4 3 e.T3 = ((partnerT false x).1 : Matrix (Fin 3) (Fin 3) GF4) ∧
    bitMat4 2 e.T2 = ((partnerT false x).2 : Matrix (Fin 2) (Fin 2) GF4) := by
  refine ⟨(gl_inv_val _ _ (h1 ▸ h3)).symm, (gl_inv_val _ _ (h2 ▸ h4)).symm⟩

lemma hent_true (x : Amb GF4) (e : PEntryR)
    (h1 : bitMat4 3 e.S3 = (x.1 : Matrix (Fin 3) (Fin 3) GF4))
    (h2 : bitMat4 2 e.S2 = (x.2 : Matrix (Fin 2) (Fin 2) GF4))
    (h3 : bitMat4 3 e.T3 = Wm * (bitMat4 3 e.S3)ᵀ * Wm)
    (hc : (bitMat4 2 e.S2).det ≠ 0)
    (h4 : bitMat4 2 e.S2 * bitMat4 2 e.T2 = ((bitMat4 2 e.S2).det⁻¹ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) GF4)) :
    bitMat4 3 e.T3 = ((partnerT true x).1 : Matrix (Fin 3) (Fin 3) GF4) ∧
    bitMat4 2 e.T2 = ((partnerT true x).2 : Matrix (Fin 2) (Fin 2) GF4) := by
  refine ⟨?_, ?_⟩
  · show _ = ((theta x⁻¹).1 : Matrix (Fin 3) (Fin 3) GF4)
    rw [theta_inv_fst, ← h1, h3]
  · show _ = ((theta x⁻¹).2 : Matrix (Fin 2) (Fin 2) GF4)
    rw [theta_inv_snd, ← h2]
    set c : GF4 := ((bitMat4 2 e.S2).det⁻¹ ^ 2) with hcdef
    have hc0 : c ≠ 0 := pow_ne_zero _ (inv_ne_zero hc)
    have hinv : ((x.2⁻¹ : GL (Fin 2) GF4) : Matrix (Fin 2) (Fin 2) GF4) = c⁻¹ • bitMat4 2 e.T2 := by
      apply gl_inv_val
      rw [← h2, Matrix.mul_smul, h4, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hinv, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]

/-- generator property of `wG` -/
lemma wG_gen : ∀ u : GF4ˣ, ∃ k : ℕ, k < 3 ∧ u = wG ^ k := by decide +kernel

/-- decidable per-entry check against a source `(rows3, rows2, n)` -/
@[expose] def EntOK (e : PEntryR) (r3 r2 : List ℕ) (n : ℕ) (opt : Bool) : Prop :=
  bitMat4 3 e.S3 = rowsMatG 3 r3 * (Matrix.diagonal ![1, 1, ((wG⁻¹ : GF4ˣ) : GF4)]) ^ n ∧
  bitMat4 2 e.S2 = rowsMatG 2 r2 * (Matrix.diagonal ![((wG⁻¹ : GF4ˣ) : GF4), 1]) ^ n ∧
  (if opt then bitMat4 3 e.T3 = Wm * (bitMat4 3 e.S3)ᵀ * Wm ∧ (bitMat4 2 e.S2).det ≠ 0 ∧
      bitMat4 2 e.S2 * bitMat4 2 e.T2 = ((bitMat4 2 e.S2).det⁻¹ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) GF4)
    else bitMat4 3 e.S3 * bitMat4 3 e.T3 = 1 ∧ bitMat4 2 e.S2 * bitMat4 2 e.T2 = 1)

instance (e : PEntryR) (r3 r2 : List ℕ) (n : ℕ) (opt : Bool) : Decidable (EntOK e r3 r2 n opt) := by
  unfold EntOK; infer_instance

lemma hent_of_ok (P : G1 GF4) (r3 r2 : List ℕ) (n : ℕ)
    (hP3 : (P.1 : Matrix (Fin 3) (Fin 3) GF4) = rowsMatG 3 r3)
    (hP2 : (P.2 : Matrix (Fin 2) (Fin 2) GF4) = rowsMatG 2 r2)
    (e : PEntryR) (opt : Bool) (h : EntOK e r3 r2 n opt) :
    bitMat4 3 e.S3 = ((elt wG (P, n)).1 : Matrix (Fin 3) (Fin 3) GF4) ∧
    bitMat4 2 e.S2 = ((elt wG (P, n)).2 : Matrix (Fin 2) (Fin 2) GF4) ∧
    bitMat4 3 e.T3 = ((partnerT opt (elt wG (P, n))).1 : Matrix (Fin 3) (Fin 3) GF4) ∧
    bitMat4 2 e.T2 = ((partnerT opt (elt wG (P, n))).2 : Matrix (Fin 2) (Fin 2) GF4) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : bitMat4 3 e.S3 = ((elt wG (P, n)).1 : Matrix (Fin 3) (Fin 3) GF4) := by
    rw [elt_fst_val, hP3]; exact h1
  have e2 : bitMat4 2 e.S2 = ((elt wG (P, n)).2 : Matrix (Fin 2) (Fin 2) GF4) := by
    rw [elt_snd_val, hP2]; exact h2
  refine ⟨e1, e2, ?_⟩
  cases opt
  · exact hent_false _ e e1 e2 h3.1 h3.2
  · exact hent_true _ e e1 e2 h3.1 h3.2.1 h3.2.2

lemma ok0 : EntOK (PairData.ents.getD 0 default) [52, 63, 43] [5, 11] 2 false := by decide +kernel

lemma ok1 : EntOK (PairData.ents.getD 1 default) [52, 63, 43] [5, 11] 2 true := by decide +kernel

lemma ok2 : EntOK (PairData.ents.getD 2 default) [24, 38, 37] [14, 5] 1 false := by decide +kernel

lemma ok3 : EntOK (PairData.ents.getD 3 default) [24, 38, 37] [14, 5] 1 true := by decide +kernel

lemma ok4 : EntOK (PairData.ents.getD 4 default) [48, 34, 4] [13, 2] 0 false := by decide +kernel

lemma ok5 : EntOK (PairData.ents.getD 5 default) [48, 34, 4] [13, 2] 0 true := by decide +kernel

lemma ents_toE_hent :
    ∀ e ∈ PairData.ents.map PEntryR.toE, ∃ s ∈ srcGF4, ∃ opt : Bool,
      e.S3 = ((elt wG s).1 : Matrix (Fin 3) (Fin 3) GF4) ∧ e.S2 = ((elt wG s).2 : Matrix (Fin 2) (Fin 2) GF4) ∧
      e.T3 = ((partnerT opt (elt wG s)).1 : Matrix (Fin 3) (Fin 3) GF4) ∧
      e.T2 = ((partnerT opt (elt wG s)).2 : Matrix (Fin 2) (Fin 2) GF4) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  have hlen : PairData.ents.length = 6 := by decide
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
  rw [hlen] at hi
  interval_cases i
  · refine ⟨((twProdC GF4 2 s0_l3, twProdC GF4 1 s0_l2), 2), by simp [srcGF4], false, ?_⟩
    exact hent_of_ok (_, _) [52, 63, 43] [5, 11] 2 s0_l3_mat s0_l2_mat _ false (ok0)
  · refine ⟨((twProdC GF4 2 s0_l3, twProdC GF4 1 s0_l2), 2), by simp [srcGF4], true, ?_⟩
    exact hent_of_ok (_, _) [52, 63, 43] [5, 11] 2 s0_l3_mat s0_l2_mat _ true (ok1)
  · refine ⟨((twProdC GF4 2 s1_l3, twProdC GF4 1 s1_l2), 1), by simp [srcGF4], false, ?_⟩
    exact hent_of_ok (_, _) [24, 38, 37] [14, 5] 1 s1_l3_mat s1_l2_mat _ false (ok2)
  · refine ⟨((twProdC GF4 2 s1_l3, twProdC GF4 1 s1_l2), 1), by simp [srcGF4], true, ?_⟩
    exact hent_of_ok (_, _) [24, 38, 37] [14, 5] 1 s1_l3_mat s1_l2_mat _ true (ok3)
  · refine ⟨((twProdC GF4 2 s2_l3, twProdC GF4 1 s2_l2), 0), by simp [srcGF4], false, ?_⟩
    exact hent_of_ok (_, _) [48, 34, 4] [13, 2] 0 s2_l3_mat s2_l2_mat _ false (ok4)
  · refine ⟨((twProdC GF4 2 s2_l3, twProdC GF4 1 s2_l2), 0), by simp [srcGF4], true, ?_⟩
    exact hent_of_ok (_, _) [48, 34, 4] [13, 2] 0 s2_l3_mat s2_l2_mat _ true (ok5)

theorem cover_F4four_GF4 :
    ∀ (A : G1 GF4) (a : ℕ), a < 3 → ∃ s ∈ srcGF4, ∃ opt : Bool, ∃ P Q : G1 GF4 × ℕ,
      elt wG (A, a) = elt wG P * elt wG s * (elt wG P)⁻¹ *
        (elt wG Q * partnerT opt (elt wG s) * (elt wG Q)⁻¹) := by
  have h := pair_sound PairData.cover
  refine cover_elt partnerT wG wG_gen srcGF4 _ ents_toE_hent ?_
  intro g3 g2 hd0 hd
  exact pair_cover _ h.1 (fun L3 h3 L2 h2 hd hd0 _ _ => h.2 L3 h3 L2 h2 hd hd0) g3 g2 hd0 hd

end CFSG.LeanEval.Ore.ExcResidue.F4Four

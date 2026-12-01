module

public import LeanEval.Ore.Lie.POmegaOdd.Zgrp

/-!
# Isometries fixing `e₁, f₁` are block embeddings; the Levi step
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

theorem act_coord_e (n : ℕ) {h : GL (Ix (n + 1)) K} (hh : h ∈ IsoGrp (StatedQuadOdd (n + 1) K))
    (hf : act h (f1 n) = f1 n) (y : Ix (n + 1) → K) : act h y (.inl 0) = y (.inl 0) := by
  have := Bf_act_of_mem hh y (f1 n)
  rw [hf, Bf_f1_right, Bf_f1_right] at this
  exact this

theorem act_coord_f (n : ℕ) {h : GL (Ix (n + 1)) K} (hh : h ∈ IsoGrp (StatedQuadOdd (n + 1) K))
    (he : act h (e1 n) = e1 n) (y : Ix (n + 1) → K) :
    act h y (.inr (.inl 0)) = y (.inr (.inl 0)) := by
  have := Bf_act_of_mem hh y (e1 n)
  rw [he, Bf_e1_right, Bf_e1_right] at this
  exact this

theorem e1_ee (n : ℕ) : (e1 n : Ix (n + 1) → K) ((splitEquiv n).symm (.inr false)) = 1 := by
  show (Pi.single (.inl 0) 1 : Ix (n + 1) → K) (.inl 0) = 1
  simp

theorem e1_ef (n : ℕ) : (e1 n : Ix (n + 1) → K) ((splitEquiv n).symm (.inr true)) = 0 := by
  show (Pi.single (.inl 0) 1 : Ix (n + 1) → K) (.inr (.inl 0)) = 0
  simp [Pi.single_apply]

theorem f1_fe (n : ℕ) : (f1 n : Ix (n + 1) → K) ((splitEquiv n).symm (.inr false)) = 0 := by
  show (Pi.single (.inr (.inl 0)) 1 : Ix (n + 1) → K) (.inl 0) = 0
  simp [Pi.single_apply]

theorem f1_ff (n : ℕ) : (f1 n : Ix (n + 1) → K) ((splitEquiv n).symm (.inr true)) = 1 := by
  show (Pi.single (.inr (.inl 0)) 1 : Ix (n + 1) → K) (.inr (.inl 0)) = 1
  simp

theorem symm_inl_ne_e (n : ℕ) (c : Ix n) : (splitEquiv n).symm (.inl c) ≠ (.inl 0 : Ix (n + 1)) :=
  splitEquiv_symm_ne (t := .inr false) (by simp)

theorem symm_inl_ne_f (n : ℕ) (c : Ix n) :
    (splitEquiv n).symm (.inl c) ≠ (.inr (.inl 0) : Ix (n + 1)) :=
  splitEquiv_symm_ne (t := .inr true) (by simp)

theorem mem_iso_of_embGL (n : ℕ) {g : GL (Ix n) K}
    (hg : embGL n g ∈ IsoGrp (StatedQuadOdd (n + 1) K)) : g ∈ IsoGrp (StatedQuadOdd n K) := by
  rw [mem_isoGrp]
  intro v
  let x : Ix (n + 1) → K := fun a => Sum.elim v (fun _ => 0) (splitEquiv n a)
  have hx : (fun b => x (epsIx n b)) = v := by
    ext b; simp [x, epsIx]
  have hxe : x (.inl 0) = 0 := by simp [x, splitEquiv]
  have hxf : x (.inr (.inl 0)) = 0 := by simp [x, splitEquiv]
  have h1 := Q_act_of_mem hg x
  rw [Q_split, Q_split, hxe, hxf, hx] at h1
  have hR : (fun b => act (embGL n g) x (epsIx n b)) = act g v := by
    ext b; rw [act_embGL_eps, hx]
  have hE : act (embGL n g) x (.inl 0) = x (.inl 0) := act_embGL_e n g x
  have hF : act (embGL n g) x (.inr (.inl 0)) = x (.inr (.inl 0)) := act_embGL_f n g x
  rw [hR, hE, hF, hxe, hxf] at h1
  have h1' : StatedQuadOdd n K (act g v) = StatedQuadOdd n K v := by simpa using h1
  exact h1'

theorem exists_emb_of_fix (n : ℕ) {h : GL (Ix (n + 1)) K}
    (hh : h ∈ IsoGrp (StatedQuadOdd (n + 1) K))
    (he : act h (e1 n) = e1 n) (hf : act h (f1 n) = f1 n) :
    ∃ g' ∈ IsoGrp (StatedQuadOdd n K), h = embGL n g' := by
  set H : Matrix (Ix n ⊕ Bool) (Ix n ⊕ Bool) K :=
    (h : Matrix (Ix (n + 1)) (Ix (n + 1)) K).submatrix (splitEquiv n).symm (splitEquiv n).symm with hH
  have hcolEF : ∀ (x : Bool) (c : Ix n), H (.inl c) (.inr x) = 0 := by
    intro x c
    simp only [hH, Matrix.submatrix_apply]
    rw [entry_eq_act]
    cases x
    · have : (Pi.single ((splitEquiv n).symm (.inr false)) 1 : Ix (n + 1) → K) = e1 n := rfl
      rw [this, he]
      simp [e1, Pi.single_apply, symm_inl_ne_e]
    · have : (Pi.single ((splitEquiv n).symm (.inr true)) 1 : Ix (n + 1) → K) = f1 n := rfl
      rw [this, hf]
      simp [f1, Pi.single_apply, symm_inl_ne_f]
  have hrowEF : ∀ (x : Bool) (c : Ix n), H (.inr x) (.inl c) = 0 := by
    intro x c
    simp only [hH, Matrix.submatrix_apply]
    rw [entry_eq_act]
    cases x
    · have := act_coord_e n hh hf (Pi.single ((splitEquiv n).symm (.inl c)) 1)
      show act h _ (.inl 0) = 0
      rw [this]
      simp [Pi.single_apply, (symm_inl_ne_e n c).symm]
    · have := act_coord_f n hh he (Pi.single ((splitEquiv n).symm (.inl c)) 1)
      show act h _ (.inr (.inl 0)) = 0
      rw [this]
      simp [Pi.single_apply, (symm_inl_ne_f n c).symm]
  have hdiag : ∀ x y : Bool, H (.inr x) (.inr y) = if x = y then 1 else 0 := by
    intro x y
    simp only [hH, Matrix.submatrix_apply]
    rw [entry_eq_act]
    cases y
    · have : (Pi.single ((splitEquiv n).symm (.inr false)) 1 : Ix (n + 1) → K) = e1 n := rfl
      rw [this, he]
      cases x
      · simpa using e1_ee n
      · simpa using e1_ef n
    · have : (Pi.single ((splitEquiv n).symm (.inr true)) 1 : Ix (n + 1) → K) = f1 n := rfl
      rw [this, hf]
      cases x
      · simpa using f1_fe n
      · simpa using f1_ff n
  have hblock : H = Matrix.fromBlocks H.toBlocks₁₁ 0 0 1 := by
    ext (a | a) (b | b)
    · rfl
    · simp [hcolEF]
    · simp [hrowEF]
    · simp [hdiag, Matrix.one_apply]
  have hdet : IsUnit H.toBlocks₁₁.det := by
    have h1 : IsUnit (h : Matrix (Ix (n + 1)) (Ix (n + 1)) K).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit
    have h2 : H.det = (h : Matrix (Ix (n + 1)) (Ix (n + 1)) K).det :=
      Matrix.det_submatrix_equiv_self _ _
    have h3 : H.det = H.toBlocks₁₁.det := by
      conv_lhs => rw [hblock]
      rw [Matrix.det_fromBlocks_zero₂₁]
      simp
    rwa [← h3, h2]
  have heq : h = embGL n (Matrix.GeneralLinearGroup.mk'' H.toBlocks₁₁ hdet) := by
    ext a b
    obtain ⟨s, rfl⟩ := (splitEquiv n).symm.surjective a
    obtain ⟨t, rfl⟩ := (splitEquiv n).symm.surjective b
    rw [embGL_entry]
    have : (h : Matrix (Ix (n + 1)) (Ix (n + 1)) K) ((splitEquiv n).symm s) ((splitEquiv n).symm t)
        = H s t := rfl
    rw [this]
    conv_lhs => rw [hblock]
    rfl
  exact ⟨_, mem_iso_of_embGL n (heq ▸ hh), heq⟩

/-- The middle part of a vector (coordinates at `e₁`, `f₁` removed). -/
@[expose] def wmid (n : ℕ) (x : Ix (n + 1) → K) : Ix (n + 1) → K :=
  x - x (.inl 0) • e1 n - x (.inr (.inl 0)) • f1 n

theorem decomp_mid (n : ℕ) (x : Ix (n + 1) → K) :
    x = x (.inl 0) • e1 n + x (.inr (.inl 0)) • f1 n + wmid n x := by
  unfold wmid; module

theorem wmid_e (n : ℕ) (x : Ix (n + 1) → K) : wmid n x (.inl 0) = 0 := by
  simp [wmid, e1, f1, Pi.single_apply]

theorem wmid_f (n : ℕ) (x : Ix (n + 1) → K) : wmid n x (.inr (.inl 0)) = 0 := by
  simp [wmid, e1, f1, Pi.single_apply]

theorem Q_wmid (n : ℕ) (x : Ix (n + 1) → K) :
    StatedQuadOdd (n + 1) K (wmid n x) =
      StatedQuadOdd (n + 1) K x - x (.inl 0) * x (.inr (.inl 0)) := by
  rw [Q_split n (wmid n x), Q_split n x, wmid_e, wmid_f]
  have : (fun b => wmid n x (epsIx n b)) = fun b => x (epsIx n b) := by
    ext b
    simp only [wmid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (e1 n : Ix (n + 1) → K) (epsIx n b) = 0 := by
      simp [e1, Pi.single_apply, epsIx, (symm_inl_ne_e n b).symm]
    have h2 : (f1 n : Ix (n + 1) → K) (epsIx n b) = 0 := by
      simp [f1, Pi.single_apply, epsIx, (symm_inl_ne_f n b).symm]
    rw [h1, h2]; ring
  rw [this]; ring

theorem res_e1 (n : ℕ) (b : Ix n) : (e1 n : Ix (n + 1) → K) (epsIx n b) = 0 := by
  simp [e1, Pi.single_apply, epsIx, (symm_inl_ne_e n b).symm]

theorem res_f1 (n : ℕ) (b : Ix n) : (f1 n : Ix (n + 1) → K) (epsIx n b) = 0 := by
  simp [f1, Pi.single_apply, epsIx, (symm_inl_ne_f n b).symm]

theorem Q_e1_levi (n : ℕ) : StatedQuadOdd (n + 1) K (e1 n) = 0 := by
  rw [Q_split]
  have : (fun b => (e1 n : Ix (n + 1) → K) (epsIx n b)) = 0 := funext (res_e1 n)
  rw [this]
  simp [e1, StatedQuadOdd, Pi.single_apply]

theorem Q_f1_levi (n : ℕ) : StatedQuadOdd (n + 1) K (f1 n) = 0 := by
  rw [Q_split]
  have : (fun b => (f1 n : Ix (n + 1) → K) (epsIx n b)) = 0 := funext (res_f1 n)
  rw [this]
  simp [f1, StatedQuadOdd, Pi.single_apply]

theorem Bf_f1_w (n : ℕ) (x : Ix (n + 1) → K) (hx : x (.inl 0) = 0) : Bf (f1 n) x = 0 := by
  rw [Bf_comm, Bf_f1_right, hx]

theorem Bf_e1_w (n : ℕ) (x : Ix (n + 1) → K) (hx : x (.inr (.inl 0)) = 0) : Bf (e1 n) x = 0 := by
  rw [Bf_comm, Bf_e1_right, hx]

theorem Bf_e1_f1_levi (n : ℕ) : Bf (e1 n : Ix (n + 1) → K) (f1 n) = 1 := by
  rw [Bf_f1_right]; simp [e1]

theorem Bf_f1_e1 (n : ℕ) : Bf (f1 n : Ix (n + 1) → K) (e1 n) = 1 := by
  rw [Bf_e1_right]; simp [f1]

theorem lower_move (n : ℕ) (v : Ix (n + 1) → K) (hv : StatedQuadOdd (n + 1) K v = 0)
    (hve : v (.inl 0) = 1) :
    act (eichGL (f1 n) (wmid n v) (Q_f1_levi n) (Bf_f1_w n _ (wmid_e n v))) (e1 n) = v := by
  rw [act_eichGL]
  unfold eichFun
  have hq : StatedQuadOdd (n + 1) K (wmid n v) = - v (.inr (.inl 0)) := by
    rw [Q_wmid, hv, hve]; ring
  have hb1 : Bf (e1 n : Ix (n + 1) → K) (f1 n) = 1 := Bf_e1_f1_levi n
  have hb2 : Bf (e1 n : Ix (n + 1) → K) (wmid n v) = 0 := by
    rw [Bf_comm, Bf_e1_right, wmid_f]
  rw [hb1, hb2, hq]
  conv_rhs => rw [decomp_mid n v]
  rw [hve]
  module

theorem upper_move (n : ℕ) (u : Ix (n + 1) → K) (hu : StatedQuadOdd (n + 1) K u = 0)
    (huf : u (.inr (.inl 0)) = 1) :
    act (eichGL (e1 n) (wmid n u) (Q_e1_levi n) (Bf_e1_w n _ (wmid_f n u))) (f1 n) = u := by
  rw [act_eichGL]
  unfold eichFun
  have hq : StatedQuadOdd (n + 1) K (wmid n u) = - u (.inl 0) := by
    rw [Q_wmid, hu, huf]; ring
  have hb1 : Bf (f1 n : Ix (n + 1) → K) (e1 n) = 1 := Bf_f1_e1 n
  have hb2 : Bf (f1 n : Ix (n + 1) → K) (wmid n u) = 0 := by
    rw [Bf_comm, Bf_f1_right, wmid_e]
  rw [hb1, hb2, hq]
  conv_rhs => rw [decomp_mid n u]
  rw [huf]
  module

theorem levi_step' (n : ℕ) {g : GL (Ix (n + 1)) K} (hg : g ∈ IsoGrp (StatedQuadOdd (n + 1) K))
    (hp : Bf (act g (e1 n)) (f1 n) = 1) :
    ∃ a ∈ Zlow n K, ∃ z ∈ Zup n K, ∃ g' ∈ IsoGrp (StatedQuadOdd n K),
      g = a * embGL n g' * z := by
  set v := act g (e1 n) with hv
  have hve : v (.inl 0) = 1 := by rw [← Bf_f1_right n v]; exact hp
  have hvQ : StatedQuadOdd (n + 1) K v = 0 := by rw [hv, Q_act_of_mem hg, Q_e1_levi]
  set a := eichGL (f1 n) (wmid n v) (Q_f1_levi n) (Bf_f1_w n _ (wmid_e n v)) with ha
  have haI : a ∈ IsoGrp (StatedQuadOdd (n + 1) K) := eichGL_mem_iso _ _ _ _
  have haZ : a ∈ Zlow n K := by
    simp only [Zlow, Set.mem_setOf_eq]
    exact ⟨wmid n v, wmid_e n v, Q_f1_levi n, Bf_f1_w n _ (wmid_e n v), rfl⟩
  have hav : act a (e1 n) = v := lower_move n v hvQ hve
  set g₁ := a⁻¹ * g with hg₁
  have hg₁I : g₁ ∈ IsoGrp (StatedQuadOdd (n + 1) K) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ haI) hg
  have hg₁e : act g₁ (e1 n) = e1 n := by
    rw [hg₁, act_mul, ← hv, ← hav, act_inv_act]
  set u := act g₁ (f1 n) with hu
  have huf : u (.inr (.inl 0)) = 1 := by
    rw [← Bf_e1_right n u]
    have := Bf_act_of_mem hg₁I (f1 n) (e1 n)
    rw [hg₁e, Bf_f1_e1] at this
    rw [hu]; exact this
  have huQ : StatedQuadOdd (n + 1) K u = 0 := by rw [hu, Q_act_of_mem hg₁I, Q_f1_levi]
  set z' := eichGL (e1 n) (wmid n u) (Q_e1_levi n) (Bf_e1_w n _ (wmid_f n u)) with hz'
  have hz'I : z' ∈ IsoGrp (StatedQuadOdd (n + 1) K) := eichGL_mem_iso _ _ _ _
  have hz'Z : z' ∈ Zup n K := by
    simp only [Zup, Set.mem_setOf_eq]
    exact ⟨wmid n u, wmid_f n u, Q_e1_levi n, Bf_e1_w n _ (wmid_f n u), rfl⟩
  have hz'f : act z' (f1 n) = u := upper_move n u huQ huf
  have hz'e : act z' (e1 n) = e1 n := by
    rw [hz', act_eichGL]
    unfold eichFun
    have h1 : Bf (e1 n : Ix (n + 1) → K) (e1 n) = 0 := by rw [Bf_self, Q_e1_levi]; ring
    have h2 : Bf (e1 n : Ix (n + 1) → K) (wmid n u) = 0 := Bf_e1_w n _ (wmid_f n u)
    rw [h1, h2]; simp
  set h := z'⁻¹ * g₁ with hh
  have hhI : h ∈ IsoGrp (StatedQuadOdd (n + 1) K) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hz'I) hg₁I
  have hhe : act h (e1 n) = e1 n := by
    rw [hh, act_mul, hg₁e, ← hz'e, act_inv_act]
    exact hz'e.symm ▸ rfl
  have hhf : act h (f1 n) = f1 n := by
    rw [hh, act_mul, ← hu, ← hz'f, act_inv_act]
  obtain ⟨g', hg'I, hhg'⟩ := exists_emb_of_fix n hhI hhe hhf
  refine ⟨a, haZ, embGL n g'⁻¹ * z' * (embGL n g'⁻¹)⁻¹, ?_, g', hg'I, ?_⟩
  · exact embGL_conj_Zup n (Subgroup.inv_mem _ hg'I) hz'Z
  · have e1' : g = a * (z' * h) := by
      rw [hh, hg₁]; group
    rw [e1', hhg', map_inv]
    group

end CFSG.LeanEval.Ore

module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur

/-!
# Vector version of `sur_a` (node `om_lf_survec`)

For additive maps `f_i(t) = A_i σ_i(t) − t` of `F^d` (σ_i acting coordinatewise), the sum of the
images is
everything as soon as no nonzero `y` satisfies `A_iᵀ y = σ_i(y)` for all `i` (trace duality).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix

variable {F : Type} [Field F] [Finite F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem om_dual_rep {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (f : (ι → F) →ₗ[ZMod p] ZMod p) :
    ∃ y : ι → F, ∀ v : ι → F, f v = ∑ k, Algebra.trace (ZMod p) F (y k * v k) := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have hnd := traceForm_nondegenerate (ZMod p) F
  have key : ∀ k : ι, ∃ yk : F, ∀ x : F,
      f (Pi.single k x) = Algebra.trace (ZMod p) F (yk * x) := by
    intro k
    let fk : F →ₗ[ZMod p] ZMod p := f.comp (LinearMap.single (ZMod p) (fun _ : ι => F) k)
    obtain ⟨yk, hy⟩ := (LinearMap.BilinForm.toDual _ hnd).surjective fk
    refine ⟨yk, fun x => ?_⟩
    have : fk x = Algebra.trace (ZMod p) F (yk * x) := by
      rw [← hy, LinearMap.BilinForm.toDual_def]
      simp [Algebra.traceForm_apply]
    simpa [fk] using this
  choose y hy using key
  refine ⟨y, fun v => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => hy k (v k)

theorem om_sur_vec_of_no_fixed {M : ℕ} (σ : Fin M → (F ≃+* F))
    (A : Fin M → Matrix (ι) (ι) F)
    (h : ∀ y : ι → F, y ≠ 0 → ∃ i, (A i)ᵀ *ᵥ y ≠ fun k => σ i (y k)) :
    ∀ y : ι → F, ∃ t : Fin M → (ι → F),
      y = ∑ i, (A i *ᵥ (fun k => σ i (t i k)) - t i) := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have hc := ringChar.charP F
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F _
  set p := ringChar F
  let T : (Fin M → (ι → F)) →+ (ι → F) :=
    { toFun := fun t => ∑ i, (A i *ᵥ (fun k => σ i (t i k)) - t i)
      map_zero' := by
        have h0 : (fun _ : ι => (0 : F)) = 0 := rfl
        simp [h0]
      map_add' := by
        intro s t
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : (fun k => σ i (s i k + t i k)) = (fun k => σ i (s i k)) + fun k => σ i (t i k) := by
          funext k; simp
        rw [this, Matrix.mulVec_add]
        abel }
  let TL : (Fin M → (ι → F)) →ₗ[ZMod p] (ι → F) := T.toZModLinearMap p
  by_contra hcon
  push Not at hcon
  obtain ⟨y0, hy0⟩ := hcon
  have hlt : LinearMap.range TL < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have : y0 ∈ LinearMap.range TL := by rw [htop]; trivial
    obtain ⟨t, ht⟩ := this
    exact hy0 t (ht.symm)
  obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  obtain ⟨y, hy⟩ := om_dual_rep f
  have hyne : y ≠ 0 := by
    rintro rfl
    apply hf0
    ext v
    simp [hy]
  obtain ⟨i, hi⟩ := h y hyne
  apply hi
  have hnd := traceForm_nondegenerate (ZMod p) F
  -- test on t = single i x
  have key : ∀ x : ι → F, Algebra.trace (ZMod p) F
      (((A i)ᵀ *ᵥ y) ⬝ᵥ (fun l => σ i (x l))) = Algebra.trace (ZMod p) F (y ⬝ᵥ x) := by
    intro x
    have h1 : TL (Pi.single i x : Fin M → (ι → F)) ∈ LinearMap.ker f := hfle ⟨_, rfl⟩
    rw [LinearMap.mem_ker, hy] at h1
    have e : TL (Pi.single i x : Fin M → (ι → F)) = A i *ᵥ (fun l => σ i (x l)) - x := by
      show ∑ j, (A j *ᵥ (fun k => σ j ((Pi.single i x : Fin M → (ι → F)) j k)) -
        (Pi.single i x : Fin M → (ι → F)) j) = _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have h0 : (Pi.single i x : Fin M → (ι → F)) j = 0 := Pi.single_eq_of_ne hj _
        have h1 : (fun k => σ j ((0 : ι → F) k)) = 0 := by funext k; simp
        rw [h0, h1, Matrix.mulVec_zero, sub_zero]
      · simp
    rw [e, ← map_sum] at h1
    have h2 : ∑ k, y k * ((A i *ᵥ (fun l => σ i (x l)) - x) k) =
        ((A i)ᵀ *ᵥ y) ⬝ᵥ (fun l => σ i (x l)) - y ⬝ᵥ x := by
      have := dotProduct_sub y (A i *ᵥ (fun l => σ i (x l))) x
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose] at this
      exact this
    rw [h2, map_sub] at h1
    exact sub_eq_zero.1 h1
  have htr : ∀ x : F, Algebra.trace (ZMod p) F (σ i x) = Algebra.trace (ZMod p) F x := by
    intro x
    let e : F ≃ₐ[ZMod p] F := AlgEquiv.ofRingEquiv (f := σ i) (fun r => by
      have := RingHom.congr_fun (RingHom.ext_zmod ((σ i).toRingHom.comp (algebraMap (ZMod p) F))
        (algebraMap (ZMod p) F)) r
      simpa using this)
    exact Algebra.trace_eq_of_algEquiv e x
  funext l
  have hz : ∀ z : F, Algebra.trace (ZMod p) F (((σ i).symm (((A i)ᵀ *ᵥ y) l) - y l) * z) = 0 := by
    intro z
    have k := key (Pi.single l z)
    have e1 : ((A i)ᵀ *ᵥ y) ⬝ᵥ (fun l' => σ i ((Pi.single l z : ι → F) l')) =
        ((A i)ᵀ *ᵥ y) l * σ i z := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single l]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    have e2 : y ⬝ᵥ (Pi.single l z : ι → F) = y l * z := by
      simp [dotProduct, Pi.single_apply]
    rw [e1, e2] at k
    have e3 : Algebra.trace (ZMod p) F (((A i)ᵀ *ᵥ y) l * σ i z) =
        Algebra.trace (ZMod p) F ((σ i).symm (((A i)ᵀ *ᵥ y) l) * z) := by
      calc Algebra.trace (ZMod p) F (((A i)ᵀ *ᵥ y) l * σ i z)
          = Algebra.trace (ZMod p) F (σ i ((σ i).symm (((A i)ᵀ *ᵥ y) l) * z)) := by
            rw [map_mul (σ i), RingEquiv.apply_symm_apply]
        _ = _ := htr _
    rw [e3] at k
    rw [sub_mul, map_sub, k]
    exact sub_eq_zero.2 rfl
  have h0 : (σ i).symm (((A i)ᵀ *ᵥ y) l) - y l = 0 := by
    refine hnd.1 _ fun z => ?_
    simpa [Algebra.traceForm_apply, sub_mul, map_sub] using hz z
  have := sub_eq_zero.1 h0
  exact (σ i).symm_apply_eq.1 this

theorem om_exists_lam_of_card {F α : Type} [Field F] [DecidableEq F] (L : Finset F) {M c : ℕ}
    (cc : Fin M → ℕ) (hcc : ∀ i, 0 < cc i ∧ cc i ≤ c) (Y : Finset α) (r : α → Fin M → F)
    (hcount : Y.card * c ^ M < L.card ^ M) :
    ∃ lam : Fin M → F, (∀ i, lam i ∈ L) ∧ ∀ y ∈ Y, ∃ i, lam i ^ cc i ≠ r y i := by
  classical
  let bad : α → Finset (Fin M → F) := fun y =>
    Fintype.piFinset fun i => L.filter fun x => x ^ cc i = r y i
  have hbad : ∀ y, (bad y).card ≤ c ^ M := by
    intro y
    rw [Fintype.card_piFinset]
    calc ∏ i, (L.filter fun x => x ^ cc i = r y i).card ≤ ∏ _i : Fin M, c := by
          refine Finset.prod_le_prod' fun i _ => ?_
          calc (L.filter fun x => x ^ cc i = r y i).card
              ≤ (Polynomial.nthRoots (cc i) (r y i)).toFinset.card := by
                refine Finset.card_le_card fun x hx => ?_
                rw [Finset.mem_filter] at hx
                rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (hcc i).1]
                exact hx.2
            _ ≤ Multiset.card (Polynomial.nthRoots (cc i) (r y i)) := Multiset.toFinset_card_le _
            _ ≤ cc i := Polynomial.card_nthRoots _ _
            _ ≤ c := (hcc i).2
      _ = c ^ M := by simp
  have hU : (Y.biUnion bad).card < (Fintype.piFinset fun _ : Fin M => L).card := by
    rw [Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (Y.biUnion bad).card ≤ ∑ y ∈ Y, (bad y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Y, c ^ M := Finset.sum_le_sum fun y _ => hbad y
      _ = Y.card * c ^ M := by simp
      _ < L.card ^ M := hcount
  obtain ⟨lam, hlam, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨lam, fun i => (Fintype.mem_piFinset.1 hlam) i, fun y hy => ?_⟩
  by_contra hcon
  push Not at hcon
  apply hnot
  rw [Finset.mem_biUnion]
  refine ⟨y, hy, ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_filter]
  exact ⟨(Fintype.mem_piFinset.1 hlam) i, hcon i⟩

theorem om_num_bound (d c q : ℕ) (hq : 2 ^ d * c ^ (d + 2) + 2 ≤ q) :
    q ^ d * c ^ (d + 2) < (q - 1) ^ (d + 2) := by
  have hq1 : 2 ^ d * c ^ (d + 2) < q - 1 := by omega
  have hq2 : q ≤ 2 * (q - 1) := by omega
  have h1 : q ^ d ≤ 2 ^ d * (q - 1) ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq2 d
  have hpos : 0 < (q - 1) ^ d := Nat.pow_pos (by omega)
  calc q ^ d * c ^ (d + 2) ≤ 2 ^ d * (q - 1) ^ d * c ^ (d + 2) := Nat.mul_le_mul_right _ h1
    _ = (q - 1) ^ d * (2 ^ d * c ^ (d + 2)) := by ring
    _ < (q - 1) ^ d * (q - 1) := Nat.mul_lt_mul_of_pos_left hq1 hpos
    _ ≤ (q - 1) ^ d * (q - 1) ^ 2 := by
        apply Nat.mul_le_mul_left
        calc q - 1 = (q - 1) ^ 1 := (pow_one _).symm
          _ ≤ (q - 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ = (q - 1) ^ (d + 2) := by ring

/-- **Vector `sur`.** `d + 2` slots suffice: for `|F|` large, one can choose scalars `λᵢ` such that
the maps `t ↦ λᵢ^{ccᵢ} Pᵢ σᵢ(t) − t` of `F^d` have images summing to everything. -/
theorem om_sur_vec (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℕ) : ∃ K₀ : ℕ,
    ∀ (F : Type) [Field F] [Finite F], K₀ < Nat.card F →
    ∀ (σ : Fin (Fintype.card ι + 2) → (F ≃+* F)) (P : Fin (Fintype.card ι + 2) → Matrix (ι) (ι) F),
      (∀ i, (P i).det ≠ 0) → ∀ cc : Fin (Fintype.card ι + 2) → ℕ, (∀ i, 0 < cc i ∧ cc i ≤ c) →
      ∃ lam : Fin (Fintype.card ι + 2) → F, (∀ i, lam i ≠ 0) ∧ ∀ y : ι → F,
          ∃ t : Fin (Fintype.card ι + 2) → (ι → F),
        y = ∑ i, ((lam i ^ cc i) • (P i *ᵥ fun k => σ i (t i k)) - t i) := by
  set d := Fintype.card ι with hd
  refine ⟨2 ^ d * c ^ (d + 2) + 2, fun F _ _ hF σ P hP cc hcc => ?_⟩
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have hq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  let L : Finset F := Finset.univ.erase 0
  have hLc : L.card = Fintype.card F - 1 := by simp [L, Finset.card_erase_of_mem]
  let Y : Finset (ι → F) := Finset.univ.erase 0
  have hYc : Y.card ≤ Fintype.card F ^ d := by
    calc Y.card ≤ (Finset.univ : Finset (ι → F)).card :=
        Finset.card_le_card (Finset.erase_subset _ _)
      _ = Fintype.card F ^ d := by rw [Finset.card_univ, Fintype.card_fun]
  have hcount : Y.card * c ^ (d + 2) < L.card ^ (d + 2) := by
    rw [hLc]
    calc Y.card * c ^ (d + 2) ≤ Fintype.card F ^ d * c ^ (d + 2) := Nat.mul_le_mul_right _ hYc
      _ < _ := om_num_bound d c _ (by rw [hq] at hF; omega)
  -- the unique scalar
  let r : (ι → F) → Fin (Fintype.card ι + 2) → F := fun y i =>
    if h : ∃ ρ : F, ρ • ((P i)ᵀ *ᵥ y) = fun k => σ i (y k) then h.choose else 0
  obtain ⟨lam, hlam, hgood⟩ := om_exists_lam_of_card L cc hcc Y r hcount
  have hne : ∀ i, lam i ≠ 0 := fun i => (Finset.mem_erase.1 (hlam i)).1
  refine ⟨lam, hne, ?_⟩
  have hmain := om_sur_vec_of_no_fixed σ (fun i => (lam i ^ cc i) • P i) (by
  intro y hy
  obtain ⟨i, hi⟩ := hgood y (Finset.mem_erase.2 ⟨hy, Finset.mem_univ _⟩)
  refine ⟨i, fun heq => hi ?_⟩
  have h1 : (lam i ^ cc i) • ((P i)ᵀ *ᵥ y) = fun k => σ i (y k) := by
    rw [← heq, Matrix.transpose_smul, Matrix.smul_mulVec]
  have hex : ∃ ρ : F, ρ • ((P i)ᵀ *ᵥ y) = fun k => σ i (y k) := ⟨_, h1⟩
  simp only [r, dif_pos hex]
  -- uniqueness
  have hw : (P i)ᵀ *ᵥ y ≠ 0 := by
    intro h0
    have hdet : ((P i)ᵀ).det ≠ 0 := by rw [Matrix.det_transpose]; exact hP i
    exact hy ((Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 hdet))) (by simpa using h0))
  obtain ⟨k0, hk0⟩ : ∃ k0, ((P i)ᵀ *ᵥ y) k0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw (funext hcon)
  have := congrFun h1 k0
  have h2 := congrFun hex.choose_spec k0
  simp only [Pi.smul_apply, smul_eq_mul] at this h2
  exact mul_right_cancel₀ hk0 (this.trans h2.symm))
  intro y
  obtain ⟨t, ht⟩ := hmain y
  exact ⟨t, by rw [ht]; simp only [Matrix.smul_mulVec]⟩

/-- `B` classes of coordinates (as `sur_classes`): in class `b` only the group of `d + 2` slots
`(b, ·)` is active. -/
theorem om_sur_vec_classes (ι : Type) [Fintype ι] [DecidableEq ι] (B c : ℕ) :
    ∃ K₀ : ℕ, ∀ (F : Type) [Field F] [Finite F], K₀ < Nat.card F →
    ∀ (σ : Fin (B * (Fintype.card ι + 2)) → (F ≃+* F))
      (P : Fin (B * (Fintype.card ι + 2)) → Fin B → Matrix ι ι F),
      (∀ i b, (P i b).det ≠ 0) →
      ∀ cc : Fin (B * (Fintype.card ι + 2)) → Fin B → ℕ, (∀ i b, 0 < cc i b ∧ cc i b ≤ c) →
      ∃ lam : Fin (B * (Fintype.card ι + 2)) → F, (∀ i, lam i ≠ 0) ∧
        ∀ (b : Fin B) (y : ι → F), ∃ t : Fin (B * (Fintype.card ι + 2)) → (ι → F),
          y = ∑ i, ((lam i ^ cc i b) • (P i b *ᵥ fun k => σ i (t i k)) - t i) := by
  obtain ⟨K₀, h⟩ := om_sur_vec ι c
  refine ⟨K₀, fun F _ _ hF σ P hP cc hcc => ?_⟩
  have key : ∀ b : Fin B, ∃ lam' : Fin (Fintype.card ι + 2) → F, (∀ p, lam' p ≠ 0) ∧ ∀ y : ι → F,
      ∃ t : Fin (Fintype.card ι + 2) → (ι → F),
        y = ∑ p, ((lam' p ^ cc (finProdFinEquiv (b, p)) b) •
          (P (finProdFinEquiv (b, p)) b *ᵥ fun k => σ (finProdFinEquiv (b, p)) (t p k)) - t p) := by
    intro b
    exact h F hF (fun p => σ (finProdFinEquiv (b, p))) (fun p => P (finProdFinEquiv (b, p)) b)
      (fun p => hP _ _) (fun p => cc (finProdFinEquiv (b, p)) b) (fun p => hcc _ _)
  choose lam' hlam' hsol using key
  refine ⟨fun i => lam' (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2, fun i => hlam' _ _,
      ?_⟩
  intro b y
  obtain ⟨t', ht'⟩ := hsol b y
  refine ⟨fun i => if (finProdFinEquiv.symm i).1 = b then t' (finProdFinEquiv.symm i).2 else 0, ?_⟩
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [ht']
    apply Finset.sum_congr rfl
    intro p _
    simp only [Equiv.symm_apply_apply, if_true]
  · intro b' _ hb'
    apply Finset.sum_eq_zero
    intro p _
    simp only [Equiv.symm_apply_apply, hb', if_false]
    have h0 : (fun k => σ (finProdFinEquiv (b', p)) ((0 : ι → F) k)) = 0 := by funext k; simp
    rw [h0, Matrix.mulVec_zero]; simp
  · simp

end NikolovSegal.Quasisimple.LargeField.O

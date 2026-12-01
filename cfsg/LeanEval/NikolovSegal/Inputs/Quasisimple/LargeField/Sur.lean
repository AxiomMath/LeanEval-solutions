module

public import Mathlib

/-!
# Node `lf-sur`: NS2 Lemma 7.1 ("sur") for `q = 1`

Finite-field lemma, no group theory. With `q_i = 1` the maps are
`f_{i,λ}(t) = μ_i λ^{c_i} φ_i(t) - t`.  Proof sketch (q = 1):
Case 1: some `μ_i ≠ b/φ_i(b)` ⇒ `f_{i,1}` injective hence onto.  Case 2: some fixed field
`|Fix φ_i| > c+1`: take `λ` a generator of `F^*`; a kernel element forces `λ^{c_i} ∈ {s/φ_i(s)}`,
so `|Fix φ_i^*| = |F^*/B|` divides `c_i`.  Case 3: all `|Fix φ_i| ≤ c+1`: pigeonhole gives
`i ≠ j` with the same fixed field; `φ_i = φ_j^l`; substituting `t_j = (b t)^*` (trace-like sum)
gives `(b λ^{c_i} - φ_i(b)) φ_i(t)`, onto unless `λ^{c_i} = 1` for all `λ`, i.e. `|F| ≤ c+1`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField

open Module in

theorem num1 {n c M : ℕ} (hc : 1 ≤ c) (hn : c * (c + 1) ≤ n) (hM : 2 ≤ M) :
    n * c ^ M < n ^ M := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h1 : (c * (c + 1)) ^ (k + 1) ≤ n ^ (k + 1) := Nat.pow_le_pow_left hn _
  have h2 : (c + 1) ≤ (c + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
  have h3 : c ^ (k + 2) < n ^ (k + 1) := by
    calc c ^ (k + 2) = c ^ (k + 1) * c := by ring
      _ < c ^ (k + 1) * (c + 1) := by
          have : 0 < c ^ (k + 1) := by positivity
          nlinarith
      _ ≤ c ^ (k + 1) * (c + 1) ^ (k + 1) := Nat.mul_le_mul_left _ h2
      _ = (c * (c + 1)) ^ (k + 1) := by rw [mul_pow]
      _ ≤ n ^ (k + 1) := h1
  calc n * c ^ (k + 2) < n * n ^ (k + 1) := Nat.mul_lt_mul_of_pos_left h3 hnpos
    _ = n ^ (k + 2) := by ring

theorem num2 {n c M : ℕ} (hc : 1 ≤ c) (hn : c * (2 * c + 1) ≤ n) (hM : 4 * c + 3 ≤ M) :
    n * (n + 2) * c ^ M < n ^ M := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
  have hk : 4 * c + 1 ≤ k := by omega
  have hn3 : 3 * c ≤ n := by nlinarith
  have hnpos : 0 < n := by omega
  have hc3 : c < 3 ^ c := Nat.lt_pow_self (by norm_num)
  have h2c : 2 * c ^ 2 < 3 ^ k := by
    have a1 : c ^ 2 < 3 ^ (2 * c) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left hc3 (by norm_num)
    have a2 : 3 ^ (2 * c + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a3 : 3 ^ (2 * c + 1) = 3 * 3 ^ (2 * c) := by ring
    omega
  have h3 : 3 ^ k * c ^ k ≤ n ^ k := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hn3 _
  have h4 : 2 * c ^ 2 * c ^ k < n ^ k := by
    calc 2 * c ^ 2 * c ^ k < 3 ^ k * c ^ k := by
          have : 0 < c ^ k := by positivity
          exact Nat.mul_lt_mul_of_pos_right h2c this
      _ ≤ n ^ k := h3
  have h5 : (n + 2) * c ^ (k + 2) < n ^ (k + 1) := by
    calc (n + 2) * c ^ (k + 2) ≤ (2 * n) * c ^ (k + 2) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = n * (2 * c ^ 2 * c ^ k) := by ring
      _ < n * n ^ k := Nat.mul_lt_mul_of_pos_left h4 hnpos
      _ = n ^ (k + 1) := by ring
  calc n * (n + 2) * c ^ (k + 2) = n * ((n + 2) * c ^ (k + 2)) := by ring
    _ < n * n ^ (k + 1) := Nat.mul_lt_mul_of_pos_left h5 hnpos
    _ = n ^ (k + 2) := by ring

theorem sum_surj_of_no_fixed {F : Type} [Field F] [Finite F] {ι : Type} [Fintype ι]
    (φ : ι → (F ≃+* F)) (a : ι → F)
    (h : ∀ y : F, y ≠ 0 → ∃ i, a i * y ≠ φ i y) :
    ∀ y : F, ∃ t : ι → F, y = ∑ i, (a i * φ i (t i) - t i) := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have hc := ringChar.charP F
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F _
  set p := ringChar F
  -- the additive map
  let T : (ι → F) →+ F :=
    { toFun := fun t => ∑ i, (a i * φ i (t i) - t i)
      map_zero' := by simp
      map_add' := by
        intro s t
        simp only [Pi.add_apply, map_add, mul_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring }
  let TL : (ι → F) →ₗ[ZMod p] F := T.toZModLinearMap p
  by_contra hcon
  push Not at hcon
  obtain ⟨y0, hy0⟩ := hcon
  have hlt : LinearMap.range TL < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have : y0 ∈ LinearMap.range TL := by rw [htop]; trivial
    obtain ⟨t, ht⟩ := this
    exact hy0 t (ht.symm)
  obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hnd := traceForm_nondegenerate (ZMod p) F
  obtain ⟨y, hy⟩ := (LinearMap.BilinForm.toDual _ hnd).surjective f
  have hyne : y ≠ 0 := by
    rintro rfl
    apply hf0
    rw [← hy]; simp
  have hf : ∀ x, f x = Algebra.trace (ZMod p) F (y * x) := by
    intro x
    rw [← hy, LinearMap.BilinForm.toDual_def]
    simp [Algebra.traceForm_apply]
  obtain ⟨i, hi⟩ := h y hyne
  apply hi
  -- test on t = single i x
  have key : ∀ x : F, Algebra.trace (ZMod p) F (y * (a i * φ i x - x)) = 0 := by
    intro x
    have : TL (Pi.single i x : ι → F) ∈ LinearMap.ker f := hfle ⟨_, rfl⟩
    rw [LinearMap.mem_ker, hf] at this
    have e : TL (Pi.single i x : ι → F) = a i * φ i x - x := by
      show ∑ j, (a j * φ j ((Pi.single i x : ι → F) j) - (Pi.single i x : ι → F) j) = _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    rwa [e] at this
  -- trace invariance
  have htr : ∀ x : F, Algebra.trace (ZMod p) F (φ i x) = Algebra.trace (ZMod p) F x := by
    intro x
    let e : F ≃ₐ[ZMod p] F := AlgEquiv.ofRingEquiv (f := φ i) (fun r => by
      have := RingHom.congr_fun (RingHom.ext_zmod ((φ i).toRingHom.comp (algebraMap (ZMod p) F))
        (algebraMap (ZMod p) F)) r
      simpa using this)
    exact Algebra.trace_eq_of_algEquiv e x
  have hw : a i * y - φ i y = 0 := by
    refine hnd.1 _ fun z => ?_
    have k := key ((φ i).symm z)
    have h1 : Algebra.trace (ZMod p) F (y * (a i * z - (φ i).symm z)) = 0 := by
      simpa using k
    have h2 : Algebra.trace (ZMod p) F (y * (φ i).symm z) =
        Algebra.trace (ZMod p) F (φ i y * z) := by
      rw [← htr (y * (φ i).symm z)]; simp
    rw [mul_sub, map_sub, h2] at h1
    simp only [Algebra.traceForm_apply]
    rw [sub_mul, map_sub]
    have : a i * y * z = y * (a i * z) := by ring
    rw [this]
    exact sub_eq_zero.2 (sub_eq_zero.1 h1)
  exact sub_eq_zero.1 hw

theorem exists_lam_of_card {F : Type} [Field F] [DecidableEq F] (L : Finset F) {M c : ℕ}
    (cc : Fin M → ℕ) (hcc : ∀ i, 0 < cc i ∧ cc i ≤ c) (Y : Finset F) (r : F → Fin M → F)
    (hcount : Y.card * c ^ M < L.card ^ M) :
    ∃ lam : Fin M → F, (∀ i, lam i ∈ L) ∧ ∀ y ∈ Y, ∃ i, lam i ^ cc i ≠ r y i := by
  classical
  let bad : F → Finset (Fin M → F) := fun y =>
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

theorem sur_a {F : Type} [Field F] [Finite F] {M c : ℕ} (hM : c + 1 < M)
    (hF : c * (c + 1) < Nat.card F) (φ : Fin M → (F ≃+* F)) (μ : Fin M → F)
    (hμ : ∀ i, μ i ≠ 0) (cc : Fin M → ℕ) (hcc : ∀ i, 0 < cc i ∧ cc i ≤ c) :
    ∃ lam : Fin M → F, (∀ i, lam i ≠ 0) ∧ ∀ y : F, ∃ t : Fin M → F,
      y = ∑ i, (μ i * lam i ^ cc i * φ i (t i) - t i) := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have hc1 : 1 ≤ c := by
    have h0 := hcc ⟨0, by omega⟩
    omega
  let L : Finset F := Finset.univ.erase 0
  have hLcard : L.card = Fintype.card F - 1 := by
    simp [L, Finset.card_erase_of_mem]
  have hq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hn : c * (c + 1) ≤ L.card := by
    rw [hLcard]; rw [hq] at hF
    generalize c * (c + 1) = m at *
    omega
  have hcount : L.card * c ^ M < L.card ^ M := num1 hc1 hn (by omega)
  obtain ⟨lam, hlam, hgood⟩ := exists_lam_of_card L cc hcc L
    (fun y i => φ i y / (μ i * y)) hcount
  have hne : ∀ i, lam i ≠ 0 := fun i => (Finset.mem_erase.1 (hlam i)).1
  refine ⟨lam, hne, ?_⟩
  refine sum_surj_of_no_fixed φ (fun i => μ i * lam i ^ cc i) ?_
  intro y hy
  obtain ⟨i, hi⟩ := hgood y (Finset.mem_erase.2 ⟨hy, Finset.mem_univ _⟩)
  refine ⟨i, fun heq => hi ?_⟩
  have hμi := hμ i
  field_simp
  linear_combination heq

theorem sur_b {F : Type} [Field F] [Finite F] (Fb : Subfield F) (hFb : Module.finrank Fb F = 2)
    {M c : ℕ} (hM : 2 * (2 * c + 1) < M) (hF : c * (2 * c + 1) < Nat.card Fb)
    (φ : Fin M → (F ≃+* F)) (μ : Fin M → F) (hμ : ∀ i, μ i ≠ 0) (cc : Fin M → ℕ)
    (hcc : ∀ i, 0 < cc i ∧ cc i ≤ c) :
    ∃ lam : Fin M → F, (∀ i, lam i ∈ Fb ∧ lam i ≠ 0) ∧ ∀ y : F, ∃ t : Fin M → F,
      y = ∑ i, (μ i * lam i ^ cc i * φ i (t i) - t i) := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have hc1 : 1 ≤ c := by
    have h0 := hcc ⟨0, by omega⟩
    omega
  let S : Finset F := Finset.univ.filter (· ∈ Fb)
  let L : Finset F := S.erase 0
  let Y : Finset F := Finset.univ.erase 0
  have hSc : S.card = Nat.card Fb := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h0S : (0 : F) ∈ S := by simp [S]
  have hLcard : L.card = Nat.card Fb - 1 := by
    simp [L, Finset.card_erase_of_mem h0S, hSc]
  have hYcard : Y.card = Fintype.card F - 1 := by
    simp [Y, Finset.card_erase_of_mem]
  have hFcard : Fintype.card F = Nat.card Fb ^ 2 := by
    have h := Module.card_eq_pow_finrank (K := Fb) (V := F)
    rw [hFb] at h
    rw [Nat.card_eq_fintype_card (α := Fb)]
    exact h
  have hQpos : 0 < Nat.card Fb := Nat.card_pos
  obtain ⟨n, hn'⟩ : ∃ n, Nat.card Fb = n + 1 := ⟨Nat.card Fb - 1, by omega⟩
  have hLn : L.card = n := by rw [hLcard, hn']; rfl
  have hYn : Y.card = n * (n + 2) := by
    rw [hYcard, hFcard, hn']
    have : (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
    omega
  have hcn : c * (2 * c + 1) ≤ n := by
    generalize c * (2 * c + 1) = m at *
    omega
  have hcount : Y.card * c ^ M < L.card ^ M := by
    rw [hYn, hLn]; exact num2 hc1 hcn (by omega)
  obtain ⟨lam, hlam, hgood⟩ := exists_lam_of_card L cc hcc Y
    (fun y i => φ i y / (μ i * y)) hcount
  have hmem : ∀ i, lam i ∈ Fb ∧ lam i ≠ 0 := by
    intro i
    have := Finset.mem_erase.1 (hlam i)
    refine ⟨?_, this.1⟩
    simpa [S] using this.2
  refine ⟨lam, hmem, ?_⟩
  refine sum_surj_of_no_fixed φ (fun i => μ i * lam i ^ cc i) ?_
  intro y hy
  obtain ⟨i, hi⟩ := hgood y (Finset.mem_erase.2 ⟨hy, Finset.mem_univ _⟩)
  refine ⟨i, fun heq => hi ?_⟩
  have hμi := hμ i
  field_simp
  linear_combination heq

end NikolovSegal.Quasisimple.LargeField

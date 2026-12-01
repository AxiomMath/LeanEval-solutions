module

public import LeanEval.Ore.Lie.GLCore.SplitGe4C
public import LeanEval.Ore.Lie.GLCore.SplitGe4Count

/-!
# `split_ge4`, phase B: choice of `W = span (x₁, x₂)` inside `P = D⁻¹ U`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K] {N : ℕ}

/-- `{x | m ⬝ᵥ x = 0}`. -/
@[expose] def hyp (m : Fin N → K) : Submodule K (Fin N → K) :=
  LinearMap.ker (dotProductEquiv K (Fin N) m)

theorem mem_hyp (m x : Fin N → K) : x ∈ hyp m ↔ m ⬝ᵥ x = 0 := by
  simp [hyp]

theorem N_le_finrank_inf_hyp (m1 m2 : Fin N → K) :
    N ≤ finrank K ↥(hyp m1 ⊓ hyp m2) + 2 := by
  let f : (Fin N → K) →ₗ[K] (Fin 2 → K) := Matrix.toLin' (Matrix.of ![m1, m2])
  have hker : LinearMap.ker f = hyp m1 ⊓ hyp m2 := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_inf, mem_hyp]
    constructor
    · intro h
      refine ⟨by simpa [f, Matrix.mulVec, dotProduct] using congrFun h 0,
        by simpa [f, Matrix.mulVec, dotProduct] using congrFun h 1⟩
    · rintro ⟨h1, h2⟩
      ext i; fin_cases i <;> simp [f, Matrix.mulVec, dotProduct] <;> assumption
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hker] at h
  have h2 : finrank K (LinearMap.range f) ≤ 2 := by
    calc _ ≤ finrank K (Fin 2 → K) := Submodule.finrank_le _
      _ = 2 := by simp
  simp at h
  omega


/-- `l1, l2` are independent on `P = D⁻¹ U`. -/
theorem goodL_indep_on_P {A : Matrix (Fin N) (Fin N) K} {c0 r0 l1 l2 : Fin N → K}
    (hL : GoodL A c0 r0 l1 l2) (a b : K)
    (h : ∀ x, (l1 ᵥ* (A - 1)) ⬝ᵥ x = 0 → (l2 ᵥ* (A - 1)) ⬝ᵥ x = 0 → (a • l1 + b • l2) ⬝ᵥ x = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨hli, hR1, -⟩ := hL
  have hm := mem_span_pair_of_forall _ _ _ h
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 hm
  have hmem : c • (l1 ᵥ* (A - 1)) + d • (l2 ᵥ* (A - 1)) ∈ Submodule.span K {l1, l2} := by
    rw [hcd]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have h0 := hR1 c d hmem
  rw [h0] at hcd
  have := LinearIndependent.pair_iff.1 hli a b hcd.symm
  exact this


theorem natCard_span_range_le [Finite K] {k : ℕ} (v : Fin k → (Fin N → K))
    (X : Submodule K (Fin N → K)) :
    Nat.card ↥(Submodule.span K (Set.range v) ⊓ X) ≤ Nat.card K ^ k := by
  rw [natCard_submodule]
  apply Nat.pow_le_pow_right Finite.card_pos
  calc finrank K ↥(Submodule.span K (Set.range v) ⊓ X)
      ≤ finrank K ↥(Submodule.span K (Set.range v)) := Submodule.finrank_mono inf_le_left
    _ ≤ Fintype.card (Fin k) := finrank_range_le_card v
    _ = k := Fintype.card_fin k



theorem mem_span_two {M : Type*} [AddCommGroup M] [Module K M] (v0 v1 : M) (c0 c1 : K) :
    c0 • v0 + c1 • v1 ∈ Submodule.span K (Set.range ![v0, v1]) :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

theorem mem_span_three {M : Type*} [AddCommGroup M] [Module K M] (v0 v1 v2 : M) (c0 c1 c2 : K) :
    c0 • v0 + c1 • v1 + c2 • v2 ∈ Submodule.span K (Set.range ![v0, v1, v2]) :=
  Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- Phase B. -/
theorem exists_goodW [Finite K] (h4 : 4 ≤ Nat.card K) (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1)
    (c0 r0 : Fin (2 + n) → K) (hr : r0 ≠ 0) (l1 l2 : Fin (2 + n) → K) (hL : GoodL A c0 r0 l1 l2) :
    ∃ x1 x2, GoodW A r0 l1 l2 x1 x2 := by
  classical
  have hL' := hL
  obtain ⟨hli, hR1, hR2, hR3, hR4, hR5, hR6⟩ := hL
  set D : Matrix (Fin (2 + n)) (Fin (2 + n)) K := A - 1 with hD
  let P : Submodule K (Fin (2 + n) → K) := hyp (l1 ᵥ* D) ⊓ hyp (l2 ᵥ* D)
  have hmemP : ∀ x, x ∈ P ↔ l1 ⬝ᵥ (D *ᵥ x) = 0 ∧ l2 ⬝ᵥ (D *ᵥ x) = 0 := by
    intro x; simp [P, mem_hyp, Matrix.dotProduct_mulVec]
  have hIP := goodL_indep_on_P hL'
  have hPrank : 4 ≤ finrank K P := by
    have := N_le_finrank_inf_hyp (l1 ᵥ* D) (l2 ᵥ* D)
    change 4 ≤ finrank K ↥(hyp (l1 ᵥ* D) ⊓ hyp (l2 ᵥ* D))
    omega
  set q := Nat.card K with hq
  have ht : q ^ 4 ≤ Nat.card ↥P := by
    rw [natCard_submodule P]; exact Nat.pow_le_pow_right (by omega) hPrank
  choose u1 u2 hu11 hu21 hu12 hu22 hindep using hR6
  let Bs : K → Matrix (Fin (2 + n)) (Fin (2 + n)) K := fun s => A⁻¹ - s • 1
  let Q : K → Submodule K (Fin (2 + n) → K) := fun s =>
    Submodule.span K (Set.range ![Bs s *ᵥ u1 s, Bs s *ᵥ u2 s])
  let kerD : Submodule K (Fin (2 + n) → K) := LinearMap.ker (Matrix.toLin' D)
  let U : Submodule K (Fin (2 + n) → K) := hyp l1 ⊓ hyp l2
  -- x1
  have memP : ∀ x, (l1 ᵥ* D) ⬝ᵥ x = 0 → (l2 ᵥ* D) ⬝ᵥ x = 0 → x ∈ P := fun x h1 h2 =>
    Submodule.mem_inf.2 ⟨(mem_hyp _ _).2 h1, (mem_hyp _ _).2 h2⟩
  have hP0 : ¬ P ≤ U := by
    intro hle
    have := hIP 1 0 (fun x h1 h2 => by
      have hx := hle (memP x h1 h2)
      have := (mem_hyp _ _).1 (Submodule.mem_inf.1 hx).1
      simpa using this)
    exact one_ne_zero this.1
  have hPD : ¬ P ≤ kerD := by
    intro hle
    obtain ⟨v, w, hv, hw, hl1, hl2⟩ := hR5
    have hwP : w ∈ P := by
      rw [hmemP]; rw [hD, hw]; exact ⟨hl1, hl2⟩
    have := hle hwP
    simp only [kerD, LinearMap.mem_ker, Matrix.toLin'_apply] at this
    rw [hD, hw] at this
    exact hv this
  have hPr : ¬ P ≤ hyp r0 := by
    intro hle
    apply hR4
    exact mem_span_pair_of_forall _ _ _ (fun x h1 h2 => (mem_hyp _ _).1 (hle (memP x h1 h2)))
  haveI : Fintype K := Fintype.ofFinite K
  have hcardF : (Finset.univ.filter (fun s : K => s ≠ 0)).card + 1 ≤ q := by
    have : (Finset.univ.filter (fun s : K => s ≠ 0)).card ≤ (Finset.univ.erase (0 : K)).card :=
      Finset.card_le_card (fun s hs => by simpa using hs)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
    have hq' : Fintype.card K = q := (Nat.card_eq_fintype_card).symm
    have : 1 ≤ Fintype.card K := Fintype.card_pos
    omega
  have hx1 : ∃ x1 ∈ P, x1 ∉ U ∧ x1 ∉ kerD ∧ x1 ∉ hyp r0 ∧ ∀ s : K, s ≠ 0 → x1 ∉ Q s := by
    obtain ⟨v, hv, h1, h2⟩ := exists_mem_avoid₂ P (Finset.univ : Finset (Fin 3)) ![U, kerD, hyp r0]
      (Finset.univ.filter (fun s : K => s ≠ 0)) Q (by
        set t := Nat.card ↥P with htdef
        obtain ⟨u, hu⟩ : ∃ u, t / q = u := ⟨_, rfl⟩
        have hqu : q * u ≤ t := hu ▸ Nat.mul_div_le t q
        have hu3 : q ^ 3 ≤ u := by
          rw [← hu]; apply (Nat.le_div_iff_mul_le (by omega)).2
          calc q ^ 3 * q = q ^ 4 := by ring
            _ ≤ t := ht
        have hm : ∀ S : Submodule K (Fin (2 + n) → K), ¬ P ≤ S → Nat.card ↥(S ⊓ P) - 1 ≤ u := by
          intro S hS
          have := natCard_mul_le S P (inf_lt_right.2 hS)
          have : Nat.card ↥(S ⊓ P) ≤ u := by
            rw [← hu]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
          omega
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hQ : ∀ s ∈ Finset.univ.filter (fun s : K => s ≠ 0),
            Nat.card ↥(Q s ⊓ P) - 1 ≤ q ^ 2 - 1 := fun s _ => by
          have h2 : Nat.card ↥(Q s ⊓ P) ≤ Nat.card K ^ 2 :=
            natCard_span_range_le (k := 2) ![Bs s *ᵥ u1 s, Bs s *ᵥ u2 s] P
          rw [← hq] at h2
          omega
        have hsum := Finset.sum_le_card_nsmul _ _ _ hQ
        rw [smul_eq_mul] at hsum
        have hk := hcardF
        have hb : (q ^ 2 - 1) + 1 = q ^ 2 := by
          have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
          omega
        have := arith1 q t u _ _ _ _ (q ^ 2 - 1) h4 hqu hu3 (hm U hP0) (hm kerD hPD) (hm _ hPr) hk hb
        calc _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left hsum _) 1
          _ < t := this)
    exact ⟨v, hv, by simpa using h1 0 (by simp), by simpa using h1 1 (by simp),
      by simpa using h1 2 (by simp), fun s hs => h2 s (by simpa using hs)⟩
  obtain ⟨x1, hx1P, hx1U, hx1D, hx1r, hx1Q⟩ := hx1
  set ψ : Fin (2 + n) → K := (l1 ⬝ᵥ x1) • l2 - (l2 ⬝ᵥ x1) • l1 with hψ
  have hψdot : ∀ x, ψ ⬝ᵥ x = (l1 ⬝ᵥ x1) * (l2 ⬝ᵥ x) - (l2 ⬝ᵥ x1) * (l1 ⬝ᵥ x) := by
    intro x; simp [hψ, sub_dotProduct, smul_dotProduct]
  have hψP : ¬ P ≤ hyp ψ := by
    intro hle
    have := hIP (-(l2 ⬝ᵥ x1)) (l1 ⬝ᵥ x1) (fun x h1 h2 => by
      have := (mem_hyp _ _).1 (hle (memP x h1 h2))
      rw [hψdot] at this
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination this)
    apply hx1U
    refine Submodule.mem_inf.2 ⟨(mem_hyp _ _).2 ?_, (mem_hyp _ _).2 ?_⟩
    · exact this.2
    · simpa using this.1
  let Q' : K → Submodule K (Fin (2 + n) → K) := fun s =>
    Submodule.span K (Set.range ![Bs s *ᵥ u1 s, Bs s *ᵥ u2 s, x1])
  have hx2 : ∃ x2 ∈ P, x2 ∉ hyp ψ ∧ ∀ s : K, s ≠ 0 → x2 ∉ Q' s := by
    obtain ⟨v, hv, h1, h2⟩ := exists_mem_avoid₂ P (Finset.univ : Finset Unit) (fun _ => hyp ψ)
      (Finset.univ.filter (fun s : K => s ≠ 0)) Q' (by
        set t := Nat.card ↥P with htdef
        obtain ⟨u, hu⟩ : ∃ u, t / q = u := ⟨_, rfl⟩
        have hqu : q * u ≤ t := hu ▸ Nat.mul_div_le t q
        have hu3 : q ^ 3 ≤ u := by
          rw [← hu]; apply (Nat.le_div_iff_mul_le (by omega)).2
          calc q ^ 3 * q = q ^ 4 := by ring
            _ ≤ t := ht
        have hm : Nat.card ↥(hyp ψ ⊓ P) - 1 ≤ u := by
          have := natCard_mul_le (hyp ψ) P (inf_lt_right.2 hψP)
          have : Nat.card ↥(hyp ψ ⊓ P) ≤ u := by
            rw [← hu]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
          omega
        have hQ : ∀ s ∈ Finset.univ.filter (fun s : K => s ≠ 0),
            Nat.card ↥(Q' s ⊓ P) - 1 ≤ q ^ 3 - 1 := fun s _ => by
          have h2 : Nat.card ↥(Q' s ⊓ P) ≤ Nat.card K ^ 3 :=
            natCard_span_range_le (k := 3) ![Bs s *ᵥ u1 s, Bs s *ᵥ u2 s, x1] P
          rw [← hq] at h2
          omega
        have hsum := Finset.sum_le_card_nsmul _ _ _ hQ
        rw [smul_eq_mul] at hsum
        have hb : (q ^ 3 - 1) + 1 = q ^ 3 := by
          have : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
          omega
        have := arith2 q t u _ (Finset.univ.filter (fun s : K => s ≠ 0)).card (q ^ 3 - 1) h4 hqu hu3 hm
          hcardF hb
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, smul_eq_mul, one_mul]
        calc _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left hsum _) 1
          _ < t := this)
    exact ⟨v, hv, by simpa using h1 () (by simp), fun s hs => h2 s (by simpa using hs)⟩
  obtain ⟨x2, hx2P, hx2ψ, hx2Q⟩ := hx2
  have hx1P' := (hmemP x1).1 hx1P
  have hx2P' := (hmemP x2).1 hx2P
  refine ⟨x1, x2, ?_, ⟨hx1P'.1, hx1P'.2, hx2P'.1, hx2P'.2⟩, Or.inl ?_, Or.inl ?_, ?_⟩
  · intro h
    apply hx2ψ
    rw [mem_hyp, hψdot]
    linear_combination h
  · intro h; apply hx1D
    simpa [kerD, Matrix.toLin'_apply] using h
  · intro h; apply hx1r; exact (mem_hyp _ _).2 h
  · intro s
    by_cases hs : s = 0
    · subst hs
      have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (by rw [hdet]; exact isUnit_one)
      have hUrank : 4 ≤ finrank K ↥U := by
        have := N_le_finrank_inf_hyp l1 l2
        change 4 ≤ finrank K ↥(hyp l1 ⊓ hyp l2)
        omega
      let AW : Submodule K (Fin (2 + n) → K) := Submodule.span K (Set.range ![A *ᵥ x1, A *ᵥ x2])
      have hAWr : finrank K ↥AW ≤ 2 := by
        calc _ ≤ Fintype.card (Fin 2) := finrank_range_le_card _
          _ = 2 := Fintype.card_fin 2
      obtain ⟨y1, hy1U, hy1⟩ : ∃ y ∈ U, y ∉ AW := by
        by_contra hcon; push Not at hcon
        have := Submodule.finrank_mono (show U ≤ AW from fun y hy => hcon y hy)
        omega
      let AW' : Submodule K (Fin (2 + n) → K) :=
        Submodule.span K (Set.range ![A *ᵥ x1, A *ᵥ x2, y1])
      have hAWr' : finrank K ↥AW' ≤ 3 := by
        calc _ ≤ Fintype.card (Fin 3) := finrank_range_le_card _
          _ = 3 := Fintype.card_fin 3
      obtain ⟨y2, hy2U, hy2⟩ : ∃ y ∈ U, y ∉ AW' := by
        by_contra hcon; push Not at hcon
        have := Submodule.finrank_mono (show U ≤ AW' from fun y hy => hcon y hy)
        omega
      refine ⟨y1, y2, ((mem_hyp _ _).1 (Submodule.mem_inf.1 hy1U).1),
        ((mem_hyp _ _).1 (Submodule.mem_inf.1 hy1U).2),
        ((mem_hyp _ _).1 (Submodule.mem_inf.1 hy2U).1),
        ((mem_hyp _ _).1 (Submodule.mem_inf.1 hy2U).2), ?_⟩
      intro a b e1 e2 heq
      have hA' : ∀ v, A *ᵥ (A⁻¹ *ᵥ v) = v := fun v => by
        rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
      have heq' : a • (A⁻¹ *ᵥ y1) + b • (A⁻¹ *ᵥ y2) = e1 • x1 + e2 • x2 := by simpa using heq
      have heq2 : a • y1 + b • y2 = e1 • (A *ᵥ x1) + e2 • (A *ᵥ x2) := by
        have := congrArg (fun v => A *ᵥ v) heq'
        simpa [Matrix.mulVec_add, Matrix.mulVec_smul, hA'] using this
      by_cases hb : b = 0
      · subst hb
        refine ⟨?_, rfl⟩
        by_contra ha
        apply hy1
        have : y1 = a⁻¹ • (e1 • (A *ᵥ x1) + e2 • (A *ᵥ x2)) := by
          rw [← heq2]; simp [smul_smul, inv_mul_cancel₀ ha]
        rw [this, smul_add, smul_smul, smul_smul]
        exact mem_span_two (K := K) (A *ᵥ x1) (A *ᵥ x2) _ _
      · exfalso
        apply hy2
        have : y2 = (b⁻¹ * e1) • (A *ᵥ x1) + (b⁻¹ * e2) • (A *ᵥ x2) + (-(b⁻¹ * a)) • y1 := by
          have h3 : b • y2 = e1 • (A *ᵥ x1) + e2 • (A *ᵥ x2) - a • y1 := by
            rw [← heq2]; abel
          calc y2 = b⁻¹ • (b • y2) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
            _ = b⁻¹ • (e1 • (A *ᵥ x1) + e2 • (A *ᵥ x2) - a • y1) := by rw [h3]
            _ = _ := by module
        rw [this]
        exact mem_span_three (K := K) (A *ᵥ x1) (A *ᵥ x2) y1 _ _ _
    · refine ⟨u1 s, u2 s, hu11 s, hu21 s, hu12 s, hu22 s, ?_⟩
      intro a b e1 e2 heq
      have hl := hindep s
      by_cases he2 : e2 = 0
      · subst he2
        by_cases he1 : e1 = 0
        · subst he1
          have : a • ((A⁻¹ - s • 1) *ᵥ u1 s) + b • ((A⁻¹ - s • 1) *ᵥ u2 s) = 0 := by simpa using heq
          exact LinearIndependent.pair_iff.1 hl a b this
        · exfalso; apply hx1Q s hs
          have : x1 = e1⁻¹ • (a • (Bs s *ᵥ u1 s) + b • (Bs s *ᵥ u2 s)) := by
            have h5 : a • (Bs s *ᵥ u1 s) + b • (Bs s *ᵥ u2 s) = e1 • x1 := by simpa using heq
            rw [h5, smul_smul, inv_mul_cancel₀ he1, one_smul]
          rw [this, smul_add, smul_smul, smul_smul]
          exact mem_span_two (Bs s *ᵥ u1 s) (Bs s *ᵥ u2 s) _ _
      · exfalso; apply hx2Q s hs
        have h3 : e2 • x2 = a • (Bs s *ᵥ u1 s) + b • (Bs s *ᵥ u2 s) - e1 • x1 := by
          have h5 : a • (Bs s *ᵥ u1 s) + b • (Bs s *ᵥ u2 s) = e1 • x1 + e2 • x2 := heq
          rw [h5]; abel
        have : x2 = (e2⁻¹ * a) • (Bs s *ᵥ u1 s) + (e2⁻¹ * b) • (Bs s *ᵥ u2 s) +
            (-(e2⁻¹ * e1)) • x1 := by
          calc x2 = e2⁻¹ • (e2 • x2) := by rw [smul_smul, inv_mul_cancel₀ he2, one_smul]
            _ = e2⁻¹ • (a • (Bs s *ᵥ u1 s) + b • (Bs s *ᵥ u2 s) - e1 • x1) := by rw [h3]
            _ = _ := by module
        rw [this]
        exact mem_span_three (Bs s *ᵥ u1 s) (Bs s *ᵥ u2 s) x1 _ _ _

end CFSG.LeanEval.Ore.GLCore

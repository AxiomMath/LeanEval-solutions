module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.VblockE0

/-!
# The `V`-block cover when all used automorphisms have `ε = 1`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

variable {n : ℕ} {K : Type} [Field K]

/-- the pair classes: block `0` handles `2 ≤ j ≤ n-3`, block `1` handles `j ∈ {1, n-2}`. -/
@[expose] def Spair (n : ℕ) : Fin 3 → Fin n → Prop := fun b j =>
  if b = 0 then (2 ≤ j.val ∧ j.val + 3 ≤ n) else if b = 1 then (j.val = 1 ∨ j.val + 2 = n) else False

instance (n : ℕ) (b : Fin 3) : DecidablePred (Spair n b) := by
  intro j; unfold Spair; infer_instance

theorem vblock_e1 [Fact (2 ≤ n)] (hn6 : 6 ≤ n) [Finite K] (h6 : 6 < Nat.card K) {L : ℕ}
    (t : Fin L → Kˣ) (σ : Fin L → (K ≃+* K)) (ε : Fin L → ℕ)
    (ι : Fin 3 × Fin 4 ↪ Fin L) (hι : ∀ p, ε (ι p) = 1) :
    ∃ c : Fin L → SL n K, ∀ g ∈ Vgrp n K, ∃ x : Fin L → SL n K, (∀ k, x k ∈ Vgrp n K) ∧
      g = prodFin fun k => twComm (MulAut.conj (c k) * slStd n K (t k) (σ k) (ε k)) (x k) := by
  classical
  have hn2 := Fact.out (p := 2 ≤ n)
  have hrs : revSign n K ≠ 0 := fun h => by
    have := revSign_mul_self n K; rw [h] at this; simp at this
  -- the multipliers of the three blocks
  let κ : Fin 3 → Fin 4 → K := fun b c => revSign n K * (((t (ι (b, c)))⁻¹ : Kˣ) : K)
  have hκ : ∀ b c, κ b c ≠ 0 := fun b c => mul_ne_zero hrs (by simp)
  let μ : Fin 3 → Fin 4 → K := fun b c =>
    if b = 2 then -(κ b c) else σ (ι (b, c)) (κ b c)
  let φ : Fin 3 → Fin 4 → (K ≃+* K) := fun b c =>
    if b = 2 then σ (ι (b, c)) else (σ (ι (b, c))).trans (σ (ι (b, c)))
  have hsur : ∀ b : Fin 3, ∃ lam : Fin 4 → K, (∀ c, lam c ≠ 0) ∧ ∀ y : K, ∃ w : Fin 4 → K,
      y = ∑ c, (μ b c * lam c ^ 1 * φ b c (w c) - w c) := by
    intro b
    refine sur_a (F := K) (M := 4) (c := 2) (by norm_num) (by omega)
      (fun c => φ b c) (fun c => μ b c) (fun c => ?_) (fun c => 1) (fun c => ?_)
    · simp only [μ]; split_ifs
      · exact neg_ne_zero.2 (hκ _ _)
      · exact (map_ne_zero _).2 (hκ _ _)
    · omega
  choose lam hlam hw using hsur
  choose W hW using hw
  have hne2 : (f0 n) ≠ (fl n) := fun h => by
    have := congrArg Fin.val h; simp only [f0_val, fl_val] at this; omega
  let j0 : Fin 3 × Fin 4 → Fin n := fun p => ⟨if p.1 = 1 then 2 else 1, by split_ifs <;> omega⟩
  have hj0v : ∀ p, (j0 p).val = if p.1 = 1 then 2 else 1 := fun p => rfl
  have hne : ∀ p, (f0 n) ≠ j0 p := fun p h => by
    have := congrArg Fin.val h; rw [f0_val, hj0v] at this; split_ifs at this <;> omega
  have hne' : ∀ p, (fl n) ≠ j0 p := fun p h => by
    have := congrArg Fin.val h; rw [fl_val, hj0v] at this; split_ifs at this <;> omega
  let uF : Fin 3 × Fin 4 → Kˣ := fun p => Units.mk0 (lam p.1 p.2) (hlam p.1 p.2)
  let aF : Fin 3 × Fin 4 → (Fin n → Kˣ) := fun p => aTwo (f0 n) (j0 p) (uF p) (uF p)⁻¹
  have hdet : ∀ p, ∏ i, ((aF p i : Kˣ) : K) = 1 := fun p =>
    aTwo_prod (hne p) _ _ (mul_inv_cancel _)
  let cF : Fin 3 × Fin 4 → SL n K := fun p => dSL (aF p) (hdet p) * wAnti n K
  let c : Fin L → SL n K := Function.extend ι cF (fun _ => 1)
  have hc : ∀ p, c (ι p) = cF p := fun p => ι.injective.extend_apply cF _ p
  refine ⟨c, fun g hg => ?_⟩
  have hβ : ∀ p, MulAut.conj (c (ι p)) * slStd n K (t (ι p)) (σ (ι p)) (ε (ι p)) =
      beta1 (aF p) (hdet p) (t (ι p)) (σ (ι p)) := by
    intro p; rw [hc, hι]; rfl
  have haf0 : ∀ p, aF p (f0 n) = uF p := fun p => aTwo_x _ _ _ _
  have hafj : ∀ p (x : Fin n), x ≠ f0 n → x ≠ j0 p → aF p x = 1 :=
    fun p x h1 h2 => aTwo_other h1 h2 _ _
  have hafl : ∀ p, aF p (fl n) = 1 := fun p => hafj p _ hne2.symm (hne' p)
  -- pair solutions
  have hpair : ∀ b : Fin 3, b ≠ 2 → ∀ j : Fin n, ∃ u v : Fin 4 → K,
      crow g j = ∑ c, (-(lam b c) * σ (ι (b, c)) (v c) - u c) ∧
      ccol g (Fin.rev j) = ∑ c, (-(κ b c) * σ (ι (b, c)) (u c) - v c) := by
    intro b hb j
    refine pair_solve (0 : Fin 4) (fun c => -(κ b c)) (fun c => -(lam b c)) (fun c => σ (ι (b, c)))
      (fun w => ?_) (crow g j) (ccol g (Fin.rev j))
    refine ⟨W b w, ?_⟩
    conv_lhs => rw [hW b w]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [μ, φ, hb, if_false, map_neg, RingEquiv.trans_apply, pow_one]
    ring
  choose! U V hUV using hpair
  have hrow : ∀ p (g : SL n K), g ∈ Vgrp n K → ∀ j : Fin n, Mid j →
      (j ≠ j0 p ∨ ccol g (Fin.rev j) = 0) →
      crow (beta1 (aF p) (hdet p) (t (ι p)) (σ (ι p)) g) j =
        -(lam p.1 p.2 * σ (ι p) (ccol g (Fin.rev j))) := by
    intro p g hg j hj hjj
    rw [beta1_crow _ _ _ _ _ hg j hj, haf0]
    rcases hjj with hjj | h0
    · rw [hafj p j (fun h => by subst h; simp only [Mid, f0_val] at hj; omega) hjj]; simp [uF]
    · rw [h0]; simp
  have hcol : ∀ p (g : SL n K), g ∈ Vgrp n K → ∀ j : Fin n, Mid j →
      (j ≠ j0 p ∨ crow g (Fin.rev j) = 0) →
      ccol (beta1 (aF p) (hdet p) (t (ι p)) (σ (ι p)) g) j =
        -(κ p.1 p.2 * σ (ι p) (crow g (Fin.rev j))) := by
    intro p g hg j hj hjj
    rw [beta1_ccol _ _ _ _ _ hg j hj, hafl]
    rcases hjj with hjj | h0
    · rw [hafj p j (fun h => by subst h; simp only [Mid, f0_val] at hj; omega) hjj]
      simp [κ]
    · rw [h0]; simp
  have hcz : ∀ p z, beta1 (aF p) (hdet p) (t (ι p)) (σ (ι p)) (cz z) =
      cz (-(lam p.1 p.2 * κ p.1 p.2 * σ (ι p) z)) := by
    intro p z
    rw [beta1_cz, haf0, hafl]
    simp only [uF, κ, Units.val_mk0, inv_one, Units.val_one]
    congr 2; ring
  -- the pair classes
  have hSmid : ∀ j : Fin n, Mid j → ∃ b : Fin 3, b ≠ 2 ∧ Spair n b j ∧ ∀ b', b' ≠ b → ¬ Spair n b' j := by
    intro j hj
    simp only [Mid] at hj
    by_cases h : 2 ≤ j.val ∧ j.val + 3 ≤ n
    · refine ⟨0, by decide, by simpa [Spair] using h, fun b' hb' => ?_⟩
      fin_cases b'
      · exact absurd rfl hb'
      · simp [Spair]; omega
      · simp [Spair]
    · refine ⟨1, by decide, by simp [Spair]; omega, fun b' hb' => ?_⟩
      fin_cases b'
      · simpa [Spair] using h
      · exact absurd rfl hb'
      · simp [Spair]
  have hSj0 : ∀ (p : Fin 3 × Fin 4) (j : Fin n), Spair n p.1 j →
      p.1 ≠ 2 ∧ j ≠ j0 p ∧ Fin.rev j ≠ j0 p := by
    rintro ⟨b, c⟩ j hS
    fin_cases b
    · refine ⟨by simp, fun h => ?_, fun h => ?_⟩
      · have := congrArg Fin.val h; simp [Spair, hj0v] at hS this; omega
      · have := congrArg Fin.val h; simp [Spair, hj0v, Fin.val_rev] at hS this; omega
    · refine ⟨by simp, fun h => ?_, fun h => ?_⟩
      · have := congrArg Fin.val h; simp [Spair, hj0v] at hS this; omega
      · have := congrArg Fin.val h; simp [Spair, hj0v, Fin.val_rev] at hS this; omega
    · simp [Spair] at hS
  -- the solution
  let yF : Fin 3 × Fin 4 → SL n K := fun p =>
    Vs (fun j => if Spair n p.1 j then U p.1 j p.2 else 0)
       (fun k => if Spair n p.1 (Fin.rev k) then V p.1 (Fin.rev k) p.2 else 0) 0
  let y : Fin L → SL n K := Function.extend ι yF (fun _ => 1)
  have hy : ∀ p, y (ι p) = yF p := fun p => ι.injective.extend_apply yF _ p
  have hyun : ∀ k, (¬ ∃ p, ι p = k) → y k = 1 := fun k hk =>
    Function.extend_apply' _ _ _ hk
  let m : Fin L → K → K := Function.extend ι
    (fun p z => -(lam p.1 p.2 * κ p.1 p.2 * σ (ι p) z)) (fun _ _ => 0)
  have hm : ∀ p, m (ι p) = fun z => -(lam p.1 p.2 * κ p.1 p.2 * σ (ι p) z) :=
    fun p => ι.injective.extend_apply _ _ p
  have hmun : ∀ k, (¬ ∃ p, ι p = k) → m k = fun _ => 0 := fun k hk =>
    Function.extend_apply' _ _ _ hk
  set β : Fin L → MulAut (SL n K) :=
    fun k => MulAut.conj (c k) * slStd n K (t k) (σ k) (ε k) with hβdef
  have hβ' : ∀ p, β (ι p) = beta1 (aF p) (hdet p) (t (ι p)) (σ (ι p)) := hβ
  have hcy : ∀ p j, Mid j → crow (yF p) j = if Spair n p.1 j then U p.1 j p.2 else 0 :=
    fun p j hj => crow_Vs _ _ _ j hj
  have hccy : ∀ p j, Mid j → ccol (yF p) j =
      if Spair n p.1 (Fin.rev j) then V p.1 (Fin.rev j) p.2 else 0 :=
    fun p j hj => ccol_Vs _ _ _ j hj
  have hyV : ∀ k, y k ∈ Vgrp n K := by
    intro k
    by_cases hk : ∃ p, ι p = k
    · obtain ⟨p, rfl⟩ := hk; rw [hy]; exact Vs_mem _ _ _
    · rw [hyun k hk]; exact (Vgrp n K).one_mem
  have h1 : ∀ j, Mid j → ∑ k, (crow (β k (y k)) j - crow (y k) j) = crow g j := by
    intro j hj
    have hT : ∀ k, (¬ ∃ p, ι p = k) → crow (β k (y k)) j - crow (y k) j = 0 := by
      intro k hk; rw [hyun k hk, map_one]; simp
    rw [sum_extend ι (fun k => crow (β k (y k)) j - crow (y k) j) hT]
    have hTp : ∀ p, crow (β (ι p) (y (ι p))) j - crow (y (ι p)) j =
        if Spair n p.1 j then (-(lam p.1 p.2) * σ (ι p) (V p.1 j p.2) - U p.1 j p.2) else 0 := by
      intro p
      rw [hy, hβ']
      by_cases hS : Spair n p.1 j
      · obtain ⟨hb2, hjj, hrj⟩ := hSj0 p j hS
        rw [hrow p (yF p) (Vs_mem _ _ _) j hj (Or.inl hjj), hccy p _ (rev_mid hj), Fin.rev_rev,
          if_pos hS, hcy p j hj, if_pos hS, if_pos hS]
        ring
      · have h0 : ccol (yF p) (Fin.rev j) = 0 := by
          rw [hccy p _ (rev_mid hj), Fin.rev_rev, if_neg hS]
        rw [hrow p (yF p) (Vs_mem _ _ _) j hj (Or.inr h0), h0, hcy p j hj, if_neg hS, if_neg hS]
        simp
    simp only [hTp]
    obtain ⟨b0, hb0, hSb0, hoth⟩ := hSmid j hj
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b0]
    · simp only [if_pos hSb0]
      rw [(hUV b0 hb0 j).1]
    · intro b _ hb
      simp [if_neg (hoth b hb)]
    · simp
  have h2 : ∀ k, Mid k → ∑ i, (ccol (β i (y i)) k - ccol (y i) k) = ccol g k := by
    intro k hk
    have hT : ∀ i, (¬ ∃ p, ι p = i) → ccol (β i (y i)) k - ccol (y i) k = 0 := by
      intro i hi; rw [hyun i hi, map_one]; simp
    rw [sum_extend ι (fun i => ccol (β i (y i)) k - ccol (y i) k) hT]
    have hrk := rev_mid hk
    have hTp : ∀ p, ccol (β (ι p) (y (ι p))) k - ccol (y (ι p)) k =
        if Spair n p.1 (Fin.rev k) then
          (-(κ p.1 p.2) * σ (ι p) (U p.1 (Fin.rev k) p.2) - V p.1 (Fin.rev k) p.2) else 0 := by
      intro p
      rw [hy, hβ']
      by_cases hS : Spair n p.1 (Fin.rev k)
      · obtain ⟨hb2, hjj, hrj⟩ := hSj0 p _ hS
        rw [Fin.rev_rev] at hrj
        rw [hcol p (yF p) (Vs_mem _ _ _) k hk (Or.inl hrj), hcy p _ hrk, if_pos hS,
          hccy p k hk, if_pos hS, if_pos hS]
        ring
      · have h0 : crow (yF p) (Fin.rev k) = 0 := by
          rw [hcy p _ hrk, if_neg hS]
        rw [hcol p (yF p) (Vs_mem _ _ _) k hk (Or.inr h0), h0, hccy p k hk, if_neg hS, if_neg hS]
        simp
    simp only [hTp]
    obtain ⟨b0, hb0, hSb0, hoth⟩ := hSmid (Fin.rev k) hrk
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b0]
    · simp only [if_pos hSb0]
      have := (hUV b0 hb0 (Fin.rev k)).2
      rw [Fin.rev_rev] at this
      rw [this]
    · intro b _ hb
      simp [if_neg (hoth b hb)]
    · simp
  have hcen : ∀ ζ : K, ∃ z : Fin L → K, (∀ k, ¬ (∃ p, ι p = k) → z k = 0) ∧
      ζ = ∑ k, (m k (z k) - z k) := by
    intro ζ
    let zF : Fin 3 × Fin 4 → K := fun p => if p.1 = 2 then W 2 ζ p.2 else 0
    let z : Fin L → K := Function.extend ι zF (fun _ => 0)
    have hz : ∀ p, z (ι p) = zF p := fun p => ι.injective.extend_apply zF _ p
    refine ⟨z, fun k hk => Function.extend_apply' _ _ _ hk, ?_⟩
    have hT : ∀ k, (¬ ∃ p, ι p = k) → m k (z k) - z k = 0 := by
      intro k hk; rw [hmun k hk]; have hz0 : z k = 0 := Function.extend_apply' _ _ _ hk
      simp [hz0]
    rw [sum_extend ι (fun k => m k (z k) - z k) hT]
    simp only [hz, hm]
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    conv_lhs => rw [hW 2 ζ]
    simp [μ, φ, zF]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hunused : ∀ k, (¬ ∃ p, ι p = k) → m k 0 = 0 := by
    intro k hk; rw [hmun k hk]
  exact cover_of_coords (fun k => ∃ p, ι p = k) β
    (fun k hk g hg => by
      obtain ⟨p, rfl⟩ := hk; rw [hβ']; exact beta1_stab _ _ _ _ _ hg) m
    (fun k hk a => by
      obtain ⟨p, rfl⟩ := hk; rw [hβ', hcz, hm]) hunused hcen g hg y hyV hyun h1 h2

end NikolovSegal.Quasisimple.LargeField.A

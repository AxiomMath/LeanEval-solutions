module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.VblockSolve

/-!
# The `V`-block cover when all used automorphisms have `ε = 0`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

variable {n : ℕ} {K : Type} [Field K]

theorem vblock_e0 [Fact (2 ≤ n)] [Finite K] (h6 : 6 < Nat.card K) {L : ℕ}
    (t : Fin L → Kˣ) (σ : Fin L → (K ≃+* K)) (ε : Fin L → ℕ)
    (ι : Fin 3 × Fin 4 ↪ Fin L) (hι : ∀ p, ε (ι p) = 0) :
    ∃ c : Fin L → SL n K, ∀ g ∈ Vgrp n K, ∃ x : Fin L → SL n K, (∀ k, x k ∈ Vgrp n K) ∧
      g = prodFin fun k => twComm (MulAut.conj (c k) * slStd n K (t k) (σ k) (ε k)) (x k) := by
  classical
  have hn2 := Fact.out (p := 2 ≤ n)
  -- the multipliers of the three blocks
  let μ : Fin 3 → Fin 4 → K := fun b c => if b = 1 then 1 else ((t (ι (b, c)) : Kˣ) : K)
  let cc : Fin 3 → ℕ := fun b => if b = 2 then 2 else 1
  have hsur : ∀ b : Fin 3, ∃ lam : Fin 4 → K, (∀ c, lam c ≠ 0) ∧ ∀ y : K, ∃ w : Fin 4 → K,
      y = ∑ c, (μ b c * lam c ^ (cc b) * σ (ι (b, c)) (w c) - w c) := by
    intro b
    refine sur_a (F := K) (M := 4) (c := 2) (by norm_num) (by omega)
      (fun c => σ (ι (b, c))) (fun c => μ b c) (fun c => ?_) (fun c => cc b) (fun c => ?_)
    · simp only [μ]; split_ifs <;> simp
    · simp only [cc]; split_ifs <;> omega
  choose lam hlam hw using hsur
  choose W hW using hw
  have hne : (f0 n) ≠ (fl n) := fun h => by
    have := congrArg Fin.val h; simp only [f0_val, fl_val] at this; omega
  let uF : Fin 3 × Fin 4 → Kˣ := fun p => Units.mk0 (lam p.1 p.2) (hlam p.1 p.2)
  let aF : Fin 3 × Fin 4 → (Fin n → Kˣ) := fun p => aTwo (f0 n) (fl n) (uF p) (uF p)⁻¹
  have hdet : ∀ p, ∏ i, ((aF p i : Kˣ) : K) = 1 := fun p =>
    aTwo_prod hne _ _ (mul_inv_cancel _)
  let cF : Fin 3 × Fin 4 → SL n K := fun p => dSL (aF p) (hdet p)
  let c : Fin L → SL n K := Function.extend ι cF (fun _ => 1)
  have hc : ∀ p, c (ι p) = cF p := fun p => ι.injective.extend_apply cF _ p
  refine ⟨c, fun g hg => ?_⟩
  -- the automorphisms
  have hβ : ∀ p, MulAut.conj (c (ι p)) * slStd n K (t (ι p)) (σ (ι p)) (ε (ι p)) =
      beta0 (aF p) (hdet p) (t (ι p)) (σ (ι p)) := by
    intro p; rw [hc, hι]; rfl
  have hmid : ∀ p (j : Fin n), Mid j → aF p j = 1 := by
    intro p j hj
    simp only [Mid] at hj
    refine aTwo_other (fun h => ?_) (fun h => ?_) _ _
    · have := congrArg Fin.val h; simp only [f0_val] at this; omega
    · have := congrArg Fin.val h; simp only [fl_val] at this; omega
  have haf0 : ∀ p, aF p (f0 n) = uF p := fun p => aTwo_x _ _ _ _
  have hafl : ∀ p, aF p (fl n) = (uF p)⁻¹ := fun p => aTwo_y hne.symm _ _
  have hrow : ∀ p (g : SL n K) (j : Fin n), Mid j →
      crow (beta0 (aF p) (hdet p) (t (ι p)) (σ (ι p)) g) j =
        lam p.1 p.2 * (t (ι p) : K) * σ (ι p) (crow g j) := by
    intro p g j hj
    rw [beta0_crow _ _ _ _ _ _ hj, haf0, hmid p j hj]
    simp [uF]
  have hcol : ∀ p (g : SL n K) (j : Fin n), Mid j →
      ccol (beta0 (aF p) (hdet p) (t (ι p)) (σ (ι p)) g) j = lam p.1 p.2 * σ (ι p) (ccol g j) := by
    intro p g j hj
    rw [beta0_ccol _ _ _ _ _ _ hj, hmid p j hj, hafl]
    simp [uF]
  have hcz : ∀ p z, beta0 (aF p) (hdet p) (t (ι p)) (σ (ι p)) (cz z) =
      cz (lam p.1 p.2 * lam p.1 p.2 * (t (ι p) : K) * σ (ι p) z) := by
    intro p z
    rw [beta0_cz, haf0, hafl]
    simp [uF]
  -- coordinates of the solution
  let yF : Fin 3 × Fin 4 → SL n K := fun p =>
    Vs (fun j => if p.1 = 0 then W 0 (crow g j) p.2 else 0)
       (fun j => if p.1 = 1 then W 1 (ccol g j) p.2 else 0) 0
  let y : Fin L → SL n K := Function.extend ι yF (fun _ => 1)
  have hy : ∀ p, y (ι p) = yF p := fun p => ι.injective.extend_apply yF _ p
  have hyun : ∀ k, (¬ ∃ p, ι p = k) → y k = 1 := fun k hk =>
    Function.extend_apply' _ _ _ hk
  let m : Fin L → K → K := Function.extend ι
    (fun p z => lam p.1 p.2 * lam p.1 p.2 * (t (ι p) : K) * σ (ι p) z) (fun _ _ => 0)
  have hm : ∀ p, m (ι p) = fun z => lam p.1 p.2 * lam p.1 p.2 * (t (ι p) : K) * σ (ι p) z :=
    fun p => ι.injective.extend_apply _ _ p
  have hmun : ∀ k, (¬ ∃ p, ι p = k) → m k = fun _ => 0 := fun k hk =>
    Function.extend_apply' _ _ _ hk
  set β : Fin L → MulAut (SL n K) :=
    fun k => MulAut.conj (c k) * slStd n K (t k) (σ k) (ε k) with hβdef
  have hβ' : ∀ p, β (ι p) = beta0 (aF p) (hdet p) (t (ι p)) (σ (ι p)) := hβ
  have hcy : ∀ p j, Mid j → crow (yF p) j = if p.1 = 0 then W 0 (crow g j) p.2 else 0 :=
    fun p j hj => crow_Vs _ _ _ j hj
  have hccy : ∀ p j, Mid j → ccol (yF p) j = if p.1 = 1 then W 1 (ccol g j) p.2 else 0 :=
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
    simp only [hy, hβ', hrow _ _ _ hj, hcy _ _ hj]
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Finset.sum_const_zero, if_true]
    conv_rhs => rw [hW 0 (crow g j)]
    simp [μ, cc]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : ∀ j, Mid j → ∑ k, (ccol (β k (y k)) j - ccol (y k) j) = ccol g j := by
    intro j hj
    have hT : ∀ k, (¬ ∃ p, ι p = k) → ccol (β k (y k)) j - ccol (y k) j = 0 := by
      intro k hk; rw [hyun k hk, map_one]; simp
    rw [sum_extend ι (fun k => ccol (β k (y k)) j - ccol (y k) j) hT]
    simp only [hy, hβ', hcol _ _ _ hj, hccy _ _ hj]
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Finset.sum_const_zero, if_true]
    conv_rhs => rw [hW 1 (ccol g j)]
    simp [μ, cc]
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
    simp [μ, cc, zF]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hunused : ∀ k, (¬ ∃ p, ι p = k) → m k 0 = 0 := by
    intro k hk; rw [hmun k hk]
  exact cover_of_coords (fun k => ∃ p, ι p = k) β
    (fun k hk g hg => by
      obtain ⟨p, rfl⟩ := hk; rw [hβ']; exact beta0_stab _ _ _ _ _ hg) m
    (fun k hk a => by
      obtain ⟨p, rfl⟩ := hk; rw [hβ', hcz, hm]) hunused hcen g hg y hyV hyun h1 h2

end NikolovSegal.Quasisimple.LargeField.A

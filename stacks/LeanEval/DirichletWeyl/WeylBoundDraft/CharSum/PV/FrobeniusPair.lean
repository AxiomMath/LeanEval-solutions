module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.SecondMomentSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreDetJacobi

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
#-C, finite-field part: non-constancy of `t ↦ χ_N(t) χ̄_N(t-1) χ̄_N(bt-1)` off a subfield

For `b ∈ 𝔽_{p^n} ∖ {0,1}` and `χ ≠ 1` there is a prime `P` and an embedding `σ : 𝔽_{p^n} → 𝔽_{p^{nP}}`
such that the function `g(t) = χ_N(t) χ̄_N(t-1) χ̄_N(σ b · t - 1)` is not constant on the complement of
`σ(𝔽_{p^n})` (`N = nP`).  Proof: if it were constant `c` (`|c| = 1`), the fibre sum `I_χ(σ b)` would have
absolute value `≥ q - 2 p^n`, contradicting the Weil bound `norm_fibreSum_liftChar_le`.
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

open Assembly

local notation "conj" => starRingEnd ℂ

variable {p : ℕ} [Fact p.Prime]

theorem norm_liftChar_le_one (χ : MulChar (ZMod p) ℂ) (N : ℕ) (a : GaloisField p N) :
    ‖liftChar χ N a‖ ≤ 1 := by
  classical
  by_cases ha : a = 0
  · simp [ha, MulChar.map_zero]
  · exact (norm_apply_eq_one ha).le

theorem exists_frobenius_pair_field (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (n : ℕ) (hn : 1 ≤ n)
    (b : GaloisField p n) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    ∃ (P : ℕ) (_ : P.Prime) (σ : GaloisField p n →ₐ[ZMod p] GaloisField p (n * P))
      (t t' : GaloisField p (n * P)), t ∉ Set.range σ ∧ t' ∉ Set.range σ ∧
      liftChar χ (n * P) t * conj (liftChar χ (n * P) (t - 1)) *
          conj (liftChar χ (n * P) (σ b * t - 1)) ≠
        liftChar χ (n * P) t' * conj (liftChar χ (n * P) (t' - 1)) *
          conj (liftChar χ (n * P) (σ b * t' - 1)) := by
  classical
  obtain ⟨P, hP5, hP⟩ := Nat.exists_infinite_primes 5
  have hn0 : n ≠ 0 := by omega
  set N := n * P with hN
  have hN0 : N ≠ 0 := Nat.mul_ne_zero hn0 (by omega)
  have hdvd : Module.finrank (ZMod p) (GaloisField p n) ∣
      Module.finrank (ZMod p) (GaloisField p N) := by
    rw [GaloisField.finrank p hn0, GaloisField.finrank p hN0]
    exact dvd_mul_right _ _
  obtain ⟨σa⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  obtain ⟨σ, -⟩ : ∃ σ : GaloisField p n →ₐ[ZMod p] GaloisField p N, True := ⟨σa, trivial⟩
  refine ⟨P, hP, σ, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hσinj : Function.Injective σ := σ.toRingHom.injective
  set g : GaloisField p N → ℂ := fun t => liftChar χ N t * conj (liftChar χ N (t - 1)) *
    conj (liftChar χ N (σ b * t - 1)) with hg
  have hgcon : ∀ t t', t ∉ Set.range σ → t' ∉ Set.range σ → g t = g t' := hcon
  have hq : Fintype.card (GaloisField p N) = p ^ N := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p N hN0
  have ha : Fintype.card (GaloisField p n) = p ^ n := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p n hn0
  set R : Finset (GaloisField p N) := Finset.univ.image σ with hR
  have hRc : R.card = p ^ n := by
    rw [hR, Finset.card_image_of_injective _ hσinj, Finset.card_univ, ha]
  have hRmem : ∀ t, t ∈ R ↔ t ∈ Set.range σ := by
    intro t; simp [hR]
  have hgn : ∀ t, ‖g t‖ ≤ 1 := by
    intro t
    simp only [hg, norm_mul, Complex.norm_conj]
    have h1 := norm_liftChar_le_one χ N t
    have h2 := norm_liftChar_le_one χ N (t - 1)
    have h3 := norm_liftChar_le_one χ N (σ b * t - 1)
    exact mul_le_one₀ (mul_le_one₀ h1 (norm_nonneg _) h2) (norm_nonneg _) h3
  have hGc : (Finset.univ \ R).card = p ^ N - p ^ n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hq, hRc]
  have hap : 2 ≤ p ^ n := by
    have : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have hqa : (p ^ n) ^ 5 ≤ p ^ N := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by have := (Fact.out : p.Prime).pos; omega) (by rw [hN]; nlinarith)
  have hGpos : 0 < (Finset.univ \ R).card := by
    rw [hGc]
    have : (p ^ n) ^ 5 > p ^ n := by
      calc p ^ n = (p ^ n) ^ 1 := (pow_one _).symm
        _ < (p ^ n) ^ 5 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    omega
  obtain ⟨t0, ht0⟩ := Finset.card_pos.1 hGpos
  have ht0R : t0 ∉ Set.range σ := by
    rw [← hRmem]; exact (Finset.mem_sdiff.1 ht0).2
  have h1R : (1 : GaloisField p N) ∈ Set.range σ := ⟨1, map_one σ⟩
  have hbt : ∀ t : GaloisField p N, t ∉ Set.range σ → t ≠ 0 ∧ t - 1 ≠ 0 ∧ σ b * t - 1 ≠ 0 := by
    intro t ht
    refine ⟨fun h => ht ⟨0, by simp [h]⟩, fun h => ht ?_, fun h => ht ?_⟩
    · exact ⟨1, by rw [map_one, sub_eq_zero.1 h]⟩
    · refine ⟨b⁻¹, ?_⟩
      have hσb : σ b ≠ 0 := by simpa using hb0
      rw [map_inv₀]
      have : σ b * t = 1 := sub_eq_zero.1 h
      exact (inv_eq_of_mul_eq_one_right this)
  have hc1 : ‖g t0‖ = 1 := by
    obtain ⟨h0, h1, h2⟩ := hbt t0 ht0R
    simp only [hg, norm_mul, Complex.norm_conj]
    rw [norm_apply_eq_one h0, norm_apply_eq_one h1, norm_apply_eq_one h2]
    norm_num
  -- the sum
  set S := fibreSum (liftChar χ N) (σ b) with hS
  have hSsum : S = ∑ t, g t := rfl
  have hsplit := Finset.sum_sdiff (f := g) (Finset.subset_univ R)
  have hG : ∑ t ∈ Finset.univ \ R, g t = ((Finset.univ \ R).card : ℂ) * g t0 := by
    rw [Finset.sum_congr rfl (g := fun _ => g t0) (fun t ht => hgcon t t0
      (by rw [← hRmem]; exact (Finset.mem_sdiff.1 ht).2) ht0R), Finset.sum_const, nsmul_eq_mul]
  have hRn : ‖∑ t ∈ R, g t‖ ≤ (R.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t ∈ R, ‖g t‖ ≤ ∑ _t ∈ R, (1 : ℝ) := Finset.sum_le_sum fun t _ => hgn t
      _ = R.card := by simp
  have hlow : ((p ^ N : ℕ) : ℝ) - 2 * (p ^ n : ℕ) ≤ ‖S‖ := by
    have e : S = ((Finset.univ \ R).card : ℂ) * g t0 + ∑ t ∈ R, g t := by
      rw [hSsum, ← hG, hsplit]
    have h1 : ‖((Finset.univ \ R).card : ℂ) * g t0‖ = ((Finset.univ \ R).card : ℝ) := by
      rw [norm_mul, hc1]; simp
    have h2 := norm_sub_norm_le (((Finset.univ \ R).card : ℂ) * g t0) (-(∑ t ∈ R, g t))
    rw [sub_neg_eq_add, norm_neg, ← e, h1] at h2
    rw [hGc] at h2
    rw [hRc] at hRn
    have hle : p ^ n ≤ p ^ N := le_trans (Nat.le_self_pow (by norm_num) _) hqa
    rw [Nat.cast_sub hle] at h2
    linarith
  have hweil := norm_fibreSum_liftChar_le χ hχ (N := N) (by omega) (r := σ b)
    (by simpa using hb0) (by
      intro h; apply hb1; apply hσinj; rw [h, map_one])
  -- arithmetic
  set s := Real.sqrt ((p : ℝ) ^ N) with hs
  have hss : s ^ 2 = (p : ℝ) ^ N := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have haR : (2 : ℝ) ≤ ((p ^ n : ℕ) : ℝ) := by exact_mod_cast hap
  have hqaR : (((p ^ n : ℕ) : ℝ)) ^ 5 ≤ (p : ℝ) ^ N := by exact_mod_cast hqa
  set a : ℝ := ((p ^ n : ℕ) : ℝ) with ha'
  have hqN : (((p ^ N : ℕ)) : ℝ) = (p : ℝ) ^ N := by push_cast; ring
  rw [hqN] at hlow
  have h4 : (2 * a) ^ 2 ≤ s ^ 2 := by
    rw [hss]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) haR 3, sq_nonneg a, mul_pos (by linarith : (0:ℝ) < a) (by linarith : (0:ℝ) < a)]
  have h5 : 2 * a ≤ s := by
    exact le_of_sq_le_sq h4 hs0 |>.trans_eq' rfl |> fun h => by nlinarith [abs_le_of_sq_le_sq' h4 hs0]
  nlinarith

end DirichletWeylBound.CharSum

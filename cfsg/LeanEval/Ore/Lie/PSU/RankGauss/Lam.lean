module

public import LeanEval.Ore.Lie.PSU.RankGauss.Reindex
public import LeanEval.Ore.Lie.PSU.Three.Field

/-!
# SU_n rank induction: choosing the eigenvalue

Characteristic-polynomial root counts (`roots_ncard_le`, `fix_ncard_ge`), Hilbert's Theorem 90 for `𝔽_{q²}/𝔽_q` (`hilbert90`) and existence of a suitable eigenvalue `exists_lam`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix Polynomial CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] [Finite K] {q : ℕ} (σ : K →+* K)
  (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2)

theorem eval_charpoly_eq {k : ℕ} (a : Matrix (Fin k) (Fin k) K) (x : K) :
    a.charpoly.eval x = (Matrix.scalar (Fin k) x - a).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.charmatrix_apply, h, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem spec_of_eval {k : ℕ} (a : Matrix (Fin k) (Fin k) K) {x : K} (hx : a.charpoly.eval x ≠ 0)
    (v : Fin k → K) (hv : v ᵥ* a = x • v) : v = 0 := by
  rw [eval_charpoly_eq] at hx
  apply Matrix.eq_zero_of_vecMul_eq_zero hx
  rw [Matrix.vecMul_sub, hv]
  ext i
  simp [Matrix.vecMul, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem roots_ncard_le {k : ℕ} (a : Matrix (Fin k) (Fin k) K) :
    {x : K | a.charpoly.eval x = 0}.ncard ≤ k := by
  have hne : a.charpoly ≠ 0 := (Matrix.charpoly_monic a).ne_zero
  have := ncard_eval_zero_le a.charpoly hne
  rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this

include hσ hσσ hK in
theorem fix_ncard_ge (hq : 3 ≤ q) : q - 1 ≤ {f : K | f ≠ 0 ∧ σ f = f}.ncard := by
  have h1 : q ≤ Nat.card (trace σ).range := card_range_trace σ hσ hK hq
  have hsub : ((trace σ).range : Set K) ⊆ {x : K | σ x = x} := by
    rintro x ⟨y, rfl⟩
    show σ (trace σ y) = trace σ y
    simp [trace_apply, map_add, hσσ, add_comm]
  have h2 : q ≤ {x : K | σ x = x}.ncard := by
    have h1' : q ≤ ((trace σ).range : Set K).ncard := by rw [← Nat.card_coe_set_eq]; exact h1
    exact h1'.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
  have h3 : {x : K | σ x = x} ⊆ insert 0 {f : K | f ≠ 0 ∧ σ f = f} := by
    intro x hx
    by_cases h0 : x = 0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, hx⟩
  have := Set.ncard_le_ncard h3 (Set.toFinite _)
  have h4 := Set.ncard_insert_le (0 : K) {f : K | f ≠ 0 ∧ σ f = f}
  omega

include hσ hK in
theorem hilbert90 (hq : 3 ≤ q) (d : K) (hd : d * σ d = 1) : ∃ c : Kˣ, (c : K) * d = σ (c : K) := by
  classical
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcard : Nat.card Kˣ = q ^ 2 - 1 := by rw [Nat.card_units, hK]
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [← hcard]; exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨m, hm⟩ := (mem_powers_iff_mem_zpowers).2 (hg (Units.mk0 d hd0))
  have hm' : g ^ m = Units.mk0 d hd0 := hm
  have hu : (Units.mk0 d hd0) ^ (q + 1) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [pow_succ', ← hσ]; exact hd
  have hdvd : (q + 1) * (q - 1) ∣ m * (q + 1) := by
    have hfac : (q + 1) * (q - 1) = q ^ 2 - 1 := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      have : (r + 1) ^ 2 = (r + 1 + 1) * (r + 1 - 1) + 1 := by
        simp only [Nat.add_sub_cancel]; ring
      omega
    rw [hfac, ← hord, orderOf_dvd_iff_pow_eq_one, pow_mul, hm']
    exact hu
  have hdvd2 : (q - 1) ∣ m := by
    have : (q + 1) * (q - 1) ∣ (q + 1) * m := by rwa [mul_comm m] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
  obtain ⟨t, rfl⟩ := hdvd2
  refine ⟨g ^ t, ?_⟩
  have key : (g ^ t) * (g ^ ((q - 1) * t)) = (g ^ t) ^ q := by
    rw [← pow_add, ← pow_mul]
    congr 1
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [hm'] at key
  have := congrArg (fun u : Kˣ => (u : K)) key
  simp only [Units.val_mul, Units.val_mk0, Units.val_pow_eq_pow_val] at this
  rw [hσ]; exact this

include hσ hσσ hK in
theorem exists_lam {k : ℕ} (hq : 2 * k + 4 ≤ q) (a : GL (Fin k) K) (d : K) (hd : d * σ d = 1) :
    ∃ lam : Kˣ, (lam : K) * d = σ (lam : K) ∧
      (∀ v : Fin k → K, v ᵥ* (a : Matrix (Fin k) (Fin k) K) = (lam : K) • v → v = 0) ∧
      (∀ v : Fin k → K, v ᵥ* (a : Matrix (Fin k) (Fin k) K) = (σ (lam : K))⁻¹ • v → v = 0) ∧
      (lam : K) ≠ (σ (lam : K))⁻¹ := by
  classical
  obtain ⟨c, hc⟩ := hilbert90 σ hσ hK (by omega) d hd
  set cp := (a : Matrix (Fin k) (Fin k) K).charpoly with hcp
  set F : Set K := {f : K | f ≠ 0 ∧ σ f = f} with hF
  have hFcard : q - 1 ≤ F.ncard := fix_ncard_ge σ hσ hσσ hK (by omega)
  have hσc : σ (c : K) ≠ 0 := (map_ne_zero σ).2 c.ne_zero
  by_contra hcon
  push Not at hcon
  have hsub : F ⊆ {f : K | f ∈ F ∧ cp.eval ((c : K) * f) = 0} ∪
      ({f : K | f ∈ F ∧ cp.eval ((σ (c : K) * f)⁻¹) = 0} ∪
        {f : K | (c : K) * σ (c : K) * f ^ 2 = 1}) := by
    intro f hf
    obtain ⟨hf0, hfσ⟩ := hf
    set lam : Kˣ := Units.mk0 ((c : K) * f) (mul_ne_zero c.ne_zero hf0) with hlam
    have hlamK : (lam : K) = (c : K) * f := rfl
    have hσlam : σ (lam : K) = σ (c : K) * f := by rw [hlamK, map_mul, hfσ]
    have h1 : (lam : K) * d = σ (lam : K) := by
      rw [hσlam, hlamK]
      calc (c : K) * f * d = ((c : K) * d) * f := by ring
        _ = σ (c : K) * f := by rw [hc]
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hnot
    obtain ⟨n1, n2, n3⟩ := hnot
    have s1 : ∀ v : Fin k → K, v ᵥ* (a : Matrix (Fin k) (Fin k) K) = (lam : K) • v → v = 0 :=
      fun v hv => spec_of_eval _ (by rw [hlamK]; exact fun h => n1 ⟨⟨hf0, hfσ⟩, h⟩) v hv
    have s2 : ∀ v : Fin k → K, v ᵥ* (a : Matrix (Fin k) (Fin k) K) = (σ (lam : K))⁻¹ • v → v = 0 :=
      fun v hv => spec_of_eval _ (by rw [hσlam]; exact fun h => n2 ⟨⟨hf0, hfσ⟩, h⟩) v hv
    have s3 : (lam : K) ≠ (σ (lam : K))⁻¹ := by
      intro h
      apply n3
      have h' : (c : K) * f = (σ (c : K) * f)⁻¹ := by rw [← hσlam, ← hlamK]; exact h
      have hne : σ (c : K) * f ≠ 0 := mul_ne_zero hσc hf0
      calc (c : K) * σ (c : K) * f ^ 2 = ((c : K) * f) * (σ (c : K) * f) := by ring
        _ = 1 := by rw [h']; exact inv_mul_cancel₀ hne
    exact s3 (hcon lam h1 s1 s2)
  have b1 : {f : K | f ∈ F ∧ cp.eval ((c : K) * f) = 0}.ncard ≤ k := by
    refine le_trans (Set.ncard_le_ncard_of_injOn (fun f => (c : K) * f) ?_ ?_ (Set.toFinite _))
      (roots_ncard_le (a : Matrix (Fin k) (Fin k) K))
    · intro f hf; exact hf.2
    · intro f _ g _ h
      exact mul_left_cancel₀ c.ne_zero h
  have b2 : {f : K | f ∈ F ∧ cp.eval ((σ (c : K) * f)⁻¹) = 0}.ncard ≤ k := by
    refine le_trans (Set.ncard_le_ncard_of_injOn (fun f => (σ (c : K) * f)⁻¹) ?_ ?_ (Set.toFinite _))
      (roots_ncard_le (a : Matrix (Fin k) (Fin k) K))
    · intro f hf; exact hf.2
    · intro f _ g _ h
      have := inv_injective h
      exact mul_left_cancel₀ hσc this
  have b3 : {f : K | (c : K) * σ (c : K) * f ^ 2 = 1}.ncard ≤ 2 := by
    set e : K := ((c : K) * σ (c : K))⁻¹ with he
    have hdeg : ((X : K[X]) ^ 2 - C e).natDegree = 2 := natDegree_X_pow_sub_C
    have hne : ((X : K[X]) ^ 2 - C e) ≠ 0 := by
      intro h
      rw [h] at hdeg
      simp at hdeg
    have hsub3 : {f : K | (c : K) * σ (c : K) * f ^ 2 = 1} ⊆
        {f : K | ((X : K[X]) ^ 2 - C e).eval f = 0} := by
      intro f hf
      simp only [Set.mem_setOf_eq] at hf ⊢
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      rw [sub_eq_zero, he]
      exact eq_inv_of_mul_eq_one_right hf
    refine le_trans (Set.ncard_le_ncard hsub3 (Set.toFinite _)) ?_
    refine le_trans (ncard_eval_zero_le _ hne) ?_
    exact hdeg.le
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_union_le {f : K | f ∈ F ∧ cp.eval ((c : K) * f) = 0}
    ({f : K | f ∈ F ∧ cp.eval ((σ (c : K) * f)⁻¹) = 0} ∪ {f : K | (c : K) * σ (c : K) * f ^ 2 = 1})
  have h3 := Set.ncard_union_le {f : K | f ∈ F ∧ cp.eval ((σ (c : K) * f)⁻¹) = 0}
    {f : K | (c : K) * σ (c : K) * f ^ 2 = 1}
  omega

end CFSG.LeanEval.Ore.SUn

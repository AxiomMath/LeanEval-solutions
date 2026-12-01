module

public import LeanEval.Ore.Lie.F4.GaussH2Defs

/-!
# H2′ base case, ingredient 1: a non-degenerate index is fixed by one `x_j`-conjugation.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  Polynomial

variable {τ : Tag} {K : Type} [Field K]

theorem exists_notMem_finset' [Finite K] (S : Finset K) (h : S.card < Nat.card K) :
    ∃ w, w ∉ S := by
  classical
  by_contra hcon
  push Not at hcon
  haveI := Fintype.ofFinite K
  have : (Finset.univ : Finset K) ⊆ S := fun w _ => hcon w
  have h2 := Finset.card_le_card this
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h2
  omega

/-- A cell element `V T U` with `V = y_j(c) n`, `U = q x_j(b)` and `T⁻¹ x_j T = x_j(ε' ·)` such that
`(b, c, ε') ≠ (0, 0, 1)` has a conjugate with nonzero `j`-th `U⁺` simple coordinate. -/
theorem fix_nondegenerate [Finite K] (hq : 3 < Nat.card K) (j : Fin τ.rank)
    {V T U n : ModGL τ K} {c b : K} (hT : T ∈ torusGroup τ K) (hn : n ∈ NegRad τ K j)
    (hV : V = yUnit τ K j c * n) (hU : Coord τ K j U b) (ε' : Kˣ)
    (hε' : ∀ x, T⁻¹ * xUnit τ K j x * T⁻¹⁻¹ = xUnit τ K j ((ε' : K) * x))
    (hnd : ¬ (b = 0 ∧ c = 0 ∧ (ε' : K) = 1)) :
    ∃ kk ∈ adjointGroup τ K, GoodAt (kk * (V * T * U) * kk⁻¹) {j} := by
  classical
  obtain ⟨q, hqR, hUq⟩ := hU
  obtain ⟨P, hP⟩ : ∃ P : K[X], P = C b + C (b * c + (ε' : K) - 1) * X - C c * X ^ 2 := ⟨_, rfl⟩
  have hPne : P ≠ 0 := by
    intro h0
    have h0' : P.coeff 0 = b := by
      rw [hP]; simp [coeff_add, coeff_sub, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
    have h1' : P.coeff 1 = b * c + (ε' : K) - 1 := by
      rw [hP]; simp [coeff_add, coeff_sub, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_one]
    have h2' : P.coeff 2 = -c := by
      rw [hP]; simp [coeff_add, coeff_sub, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_one]
    rw [h0, coeff_zero] at h0' h1' h2'
    apply hnd
    have hb : b = 0 := h0'.symm
    have hc : c = 0 := neg_eq_zero.1 h2'.symm
    refine ⟨hb, hc, ?_⟩
    rw [hb, hc] at h1'
    have : (ε' : K) - 1 = 0 := by simpa using h1'.symm
    exact sub_eq_zero.1 this
  have hPdeg : P.natDegree ≤ 2 := by rw [hP]; compute_degree!
  obtain ⟨s, hs⟩ : ∃ s : K, s ∉ ({-c⁻¹} ∪ P.roots.toFinset : Finset K) := by
    refine exists_notMem_finset' _ ?_
    have h1 : P.roots.toFinset.card ≤ 2 :=
      (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)
    have h2 : ({-c⁻¹} ∪ P.roots.toFinset : Finset K).card ≤ 3 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]; omega
    omega
  have hs1 : s ≠ -c⁻¹ := fun e => hs (by simp [e])
  have hsP : P.eval s ≠ 0 := fun e => hs (by
    simp only [Finset.mem_union]; right
    exact Multiset.mem_toFinset.2 ((mem_roots hPne).2 e))
  have hν : 1 + s * c ≠ 0 := by
    by_cases hc : c = 0
    · simp [hc]
    · intro e; apply hs1; field_simp; linear_combination e
  obtain ⟨n'', hn'', hX⟩ := stepX j hT hn hV hν ε' hε'
  obtain ⟨a, ha⟩ : ∃ a : K, a = (ε' : K) * (s / (1 + s * c)) := ⟨_, rfl⟩
  rw [← ha] at hX
  refine ⟨xUnit τ K j s, xUnit_mem_adjointGroup j s, ?_⟩
  have hconj : xUnit τ K j s * (V * T * U) * (xUnit τ K j s)⁻¹ =
      xUnit τ K j s * (V * T * U) * xUnit τ K j (-s) := by rw [xUnit_neg]
  rw [hconj, hX]
  have hUpos : U ∈ posUnipotent τ K := by
    rw [hUq]; exact mul_mem (Rad_le_pos j hqR) (xUnit_mem_pos j _)
  refine ⟨yUnit τ K j (c / (1 + s * c)) * n'', T * torusElt τ K j (Units.mk0 (1 + s * c) hν),
    xUnit τ K j a * U * xUnit τ K j (-s), mul_mem (yUnit_mem_neg j _) (NegRad_le_neg j hn''),
    mul_mem hT (torusElt_mem_torusGroup j _),
    mul_mem (mul_mem (xUnit_mem_pos j _) hUpos) (xUnit_mem_pos j _), rfl, ?_⟩
  intro i hi
  rw [Finset.mem_singleton] at hi
  subst hi
  refine ⟨a + b - s, ?_, ?_⟩
  · have hN : a + b - s = P.eval s / (1 + s * c) := by
      rw [ha, hP]; simp; field_simp; ring
    rw [hN]; exact div_ne_zero hsP hν
  · refine ⟨xUnit τ K i a * q * (xUnit τ K i a)⁻¹, conj_mem_Rad (xUnit_mem_levi i a) hqR, ?_⟩
    rw [hUq, xUnit_neg]
    have : xUnit τ K i (a + b - s) = xUnit τ K i a * xUnit τ K i b * (xUnit τ K i s)⁻¹ := by
      rw [← xUnit_neg, ← xUnit_add, ← xUnit_add]; congr 1; ring
    rw [this]; group

end CFSG.LeanEval.Ore.Chev

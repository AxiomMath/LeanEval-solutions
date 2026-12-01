module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Decomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Bridge
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LieOut.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Num

/-! # Types ²E6, ³D4 (node `pw-lie-tw`; see `tasks/pw-lie-tw.md`) -/

public noncomputable section

namespace NikolovSegal.PowerWidth

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial
  NikolovSegal.Quasisimple.LargeField NikolovSegal.Quasisimple.LargeField.TwE TauCeti

theorem sl2Diag_pow_eq (F : Type) [Field F] (u : Fˣ) (n : ℕ) :
    sl2Diag F u ^ n = sl2Diag F (u ^ n) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ, mul_comm]

theorem sl2Diag_pow_eq_one (F : Type) [Field F] (u : Fˣ) (n : ℕ) (h : u ^ n = 1) :
    sl2Diag F u ^ n = 1 := by
  rw [sl2Diag_pow_eq, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

section

variable {t : TwistTag} {K : Type} [Field K] [Finite K] {σ : K ≃+* K}

/-- `tw_torus` with the order of the torus element controlled. -/
theorem tw_torus_order (sg : Bool) (a : Fin t.foldedTag.rank) (lam : (TwF t K σ a)ˣ) :
    ∃ h : TwC t K σ, (∀ c : TwF t K σ a,
      h * twRoot t K σ sg a c * h⁻¹ = twRoot t K σ sg a (((lam : TwF t K σ a)) ^ 2 * c)) ∧
      ∀ e : ℕ, lam ^ e = 1 → h ^ e = 1 := by
  cases sg
  · refine ⟨orbitRankOneHomFixed t K σ.toRingHom a (sl2Diag _ lam), fun c => ?_, fun e he => ?_⟩
    · rw [twRoot_eq, twRoot_eq, ← map_inv, ← map_mul, ← map_mul]
      simp only [Bool.false_eq_true, if_false]
      congr 1
      rw [mul_inv_eq_iff_eq_mul, sl2Diag_mul_upper]
    · rw [← map_pow, sl2Diag_pow_eq_one _ _ _ he, map_one]
  · refine ⟨orbitRankOneHomFixed t K σ.toRingHom a (sl2Diag _ lam⁻¹), fun c => ?_, fun e he => ?_⟩
    · rw [twRoot_eq, twRoot_eq, ← map_inv, ← map_mul, ← map_mul]
      simp only [if_true]
      congr 1
      rw [mul_inv_eq_iff_eq_mul, sl2Diag_mul_lower, inv_inv]
    · rw [← map_pow, sl2Diag_pow_eq_one _ _ _ (by rw [inv_pow, he, inv_one]), map_one]

theorem twRoot_isPowProd (q : ℕ) (hq : 0 < q) (t : TwistTag) :
    ∃ K₀ : ℕ, ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K), (∀ a, K₀ < Nat.card (TwF t K σ a)) →
      ∀ (sg : Bool) (a : Fin t.foldedTag.rank) (c : TwF t K σ a),
        IsPowProd q 2 (twRoot t K σ sg a c) := by
  obtain ⟨K₁, hK₁⟩ := exists_coprime_dvd_large q 2 hq
  refine ⟨K₁, fun K _ _ σ hK sg a c => ?_⟩
  by_cases hp : ringChar (TwF t K σ a) ∣ q
  · letI : Fintype (TwF t K σ a) := Fintype.ofFinite _
    haveI : CharP (TwF t K σ a) (ringChar (TwF t K σ a)) := ringChar.charP _
    obtain ⟨n, hpr, hn⟩ := FiniteField.card (TwF t K σ a) (ringChar (TwF t K σ a))
    obtain ⟨e, hedvd, hecop, he3⟩ := hK₁ (ringChar (TwF t K σ a)) n hpr hp (by
      rw [← hn, ← Nat.card_eq_fintype_card]; exact hK a)
    have hcard : Nat.card (TwF t K σ a)ˣ = ringChar (TwF t K σ a) ^ (n : ℕ) - 1 := by
      rw [Nat.card_units, Nat.card_eq_fintype_card, hn]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (TwF t K σ a)ˣ)
    have hog : orderOf g = Nat.card (TwF t K σ a)ˣ := orderOf_eq_card_of_forall_mem_zpowers hg
    have hedvd' : e ∣ Nat.card (TwF t K σ a)ˣ := hcard ▸ hedvd
    obtain ⟨m, hm⟩ := hedvd'
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hm; have := Nat.card_pos (α := (TwF t K σ a)ˣ); omega
      · exact h
    set lam : (TwF t K σ a)ˣ := g ^ m with hlam
    have hol : orderOf lam = e := by
      rw [hlam, orderOf_pow_of_dvd hm0.ne' (by rw [hog, hm]; exact Dvd.intro_left _ rfl), hog, hm]
      rw [Nat.mul_div_cancel _ hm0]
    have hlamd : lam ^ 2 ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [hol] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    obtain ⟨h, hact, hord⟩ := tw_torus_order (σ := σ) sg a lam
    have hh : h ^ e = 1 := hord e (by rw [← hol]; exact pow_orderOf_eq_one lam)
    have ht : Nat.Coprime (orderOf h) q :=
      Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hh) hecop
    refine isPowProd_two_of_scalar (twRoot t K σ sg a) (twRoot_add sg a) h
      (((lam : TwF t K σ a)) ^ 2) ?_ (fun s => hact s) ht c
    intro h1
    apply hlamd
    apply Units.ext
    simpa using h1
  · exact (isPowProd_one_of_additive (twRoot t K σ sg a) (twRoot_add sg a) hp c).mono
      (by norm_num)

theorem powWidth_twC (q : ℕ) (hq : 0 < q) (t : TwistTag) :
    ∃ N K₀ : ℕ, ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K),
      (∀ a, K₀ < Nat.card (TwF t K σ a)) → PowWidthLE (TwC t K σ) q N := by
  obtain ⟨N, hN⟩ := tw_decomp t
  obtain ⟨K₀, hK₀⟩ := twRoot_isPowProd q hq t
  refine ⟨N * 2, K₀, fun K _ _ σ hK x => ?_⟩
  obtain ⟨a, sg, g, hg⟩ := hN K σ
  obtain ⟨c, hc⟩ := hg x
  have : IsProdOf {y : TwC t K σ | IsPowProd q 2 y} N x :=
    ⟨fun j => g j * twRoot t K σ (sg j) (a j) (c j) * (g j)⁻¹,
      fun j => (hK₀ K σ hK (sg j) (a j) (c j)).conj (g j), hc⟩
  exact this.isPowProd (fun y hy => hy)

end

theorem typeTw_powWidth (q : ℕ) (hq : 0 < q) : ∃ h : ℕ, LieGoodOutside q h
    (fun i => (∃ q', i = .twistedE6 q') ∨ (∃ q', i = .trialityD4 q')) := by
  obtain ⟨N6, K6, h6⟩ := powWidth_twC q hq TwistTag.E6
  obtain ⟨N4, K4, h4⟩ := powWidth_twC q hq TwistTag.D4
  set K₀ := max K6 K4 with hK₀
  have hfin := Quasisimple.LieOut.finite_primePower K₀
  refine ⟨max N6 N4,
    ((fun q' => LieTypeIndex.twistedE6 q') '' {q' | q'.card ≤ K₀}) ∪
      ((fun q' => LieTypeIndex.trialityD4 q') '' {q' | q'.card ≤ K₀}),
    (hfin.image _).union (hfin.image _), ?_⟩
  intro d hd hdE
  obtain ⟨t, K, _, _, σ, hcard, hσ, ⟨e⟩⟩ := tw_bridge d hd
  have hK : K₀ < d.fieldOrder := by
    by_contra hle
    push Not at hle
    apply hdE
    rcases hd with ⟨q', hq'⟩ | ⟨q', hq'⟩
    · have : d.fieldOrder = q'.card := by
        simp only [ValidLieTypeIndex.fieldOrder, hq', LieTypeIndex.fieldOrder_twistedE6]
      exact Or.inl ⟨q', (by show q'.card ≤ K₀; rw [← this]; exact hle), hq'.symm⟩
    · have : d.fieldOrder = q'.card := by
        simp only [ValidLieTypeIndex.fieldOrder, hq', LieTypeIndex.fieldOrder_trialityD4]
      exact Or.inr ⟨q', (by show q'.card ≤ K₀; rw [← this]; exact hle), hq'.symm⟩
  have hF : ∀ a, K₀ < Nat.card (TwF t K σ a) := fun a =>
    lt_of_lt_of_le hK (tw_card_orbitField_ge t K σ _ hcard hσ a)
  refine PowWidthLE.of_mulEquiv e.symm ?_
  cases t
  · exact (h6 K σ fun a => lt_of_le_of_lt (le_max_left _ _) (hF a)).mono (le_max_left _ _)
  · exact (h4 K σ fun a => lt_of_le_of_lt (le_max_right _ _) (hF a)).mono (le_max_right _ _)

end NikolovSegal.PowerWidth

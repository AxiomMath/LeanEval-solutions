module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Classification
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Index
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Small
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Zeta
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.InnerBdd
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Quasirandom
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.QSAssembly

/-!
# NS12 Theorem T1 from the classification (assembly, NS12 §4.1.6)

Split on `S̄ = S/Z(S)` with `Quasisimple.simple_cases` (as in the Nikolov–Segal development's
`Quasisimple/QSAssembly.lean`, `twistedCoverQS_of_classification`, which is the model):
* `|S̄| ≤ c₀` (includes sporadic, `A₅, A₆`): `|S| ≤ c₀^(c₀³+1)` (`card_le_of_perfect_center`),
  `robust_small` with `λ = 1`, `m = 2` (`isQuasirandom_two`);
* `S̄ ≅ A_n` (`n ≥ 7`) or Lie type with `q ≤ K`: `|Aut S : Inn S| ≤ n_out`
  (`qsasm_outer_index_le`, `alt_outer_index_le`, `lie_outer_index_le`), so `robust_inner_bdd` and
  `Robust.top_of_normal_index` give `Robust ⊤ n_out² D_in (1/2) c`; `m = M` from
  `exists_isQuasirandom_of_card_quot_center`, `twistLam M ≤ c`;
* Lie type with `q > K`: `lieLargeFieldCase_of_classification'`.
Then take `D` = max, `ε` = min and use `Robust.mono`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `T1`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), §4.1.6.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

open NikolovSegal.Quasisimple

variable {S : Type u} [Group S]

/-- For every `c > 0` there is `M ≥ 3` with `λ(M) = M^(-3/5) ≤ c`. -/
theorem exists_twistLam_le {c : ℝ} (hc : 0 < c) : ∃ M : ℕ, 3 ≤ M ∧ twistLam M ≤ c := by
  refine ⟨⌈(c⁻¹) ^ 2⌉₊ + 3, by omega, ?_⟩
  set M : ℕ := ⌈(c⁻¹) ^ 2⌉₊ + 3 with hM
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈(c⁻¹) ^ 2⌉₊]
  have hMc : (c⁻¹) ^ 2 ≤ M := by
    rw [hM]; push_cast
    linarith [Nat.le_ceil ((c⁻¹) ^ 2)]
  have h1 : c⁻¹ ≤ (M : ℝ) ^ ((3 : ℝ) / 5) := by
    have h2 : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (M : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have h3 : c⁻¹ ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hMc
    exact h3.trans h2
  have h0 : (0 : ℝ) < (M : ℝ) ^ ((3 : ℝ) / 5) := by positivity
  have h3M : 3 ≤ M := by omega
  simp only [twistLam, h3M, if_true]
  rw [Real.rpow_neg (by positivity), inv_le_comm₀ h0 hc]
  exact h1

/-- `λ(2) = 1`. -/
theorem twistLam_two : twistLam 2 = 1 := by simp [twistLam]

/-- `|S/Z| ≤ |S|`. -/
theorem card_quot_le (S : Type u) [Group S] [Finite S] :
    Nat.card (S ⧸ Subgroup.center S) ≤ Nat.card S :=
  Nat.le_of_dvd Nat.card_pos (Subgroup.card_quotient_dvd_card _)

/-- Inner automorphisms form a normal subgroup of `Aut S`. -/
theorem conj_range_normal (S : Type u) [Group S] : (MulAut.conj (G := S)).range.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨g, rfl⟩ φ
  refine ⟨φ g, ?_⟩
  ext x
  simp [MulAut.conj_apply]

/-- The case of bounded outer automorphism group (NS12 §4.1.6). -/
theorem robust_top_of_outer [Finite S] {n Din : ℕ} {c : ℝ} {M : ℕ} (hM : twistLam M ≤ c)
    (hin : Robust (MulAut.conj (G := S)).range Din (1 / 2) c)
    (hidx : (MulAut.conj (G := S)).range.index ≤ n) :
    Robust (⊤ : Subgroup (MulAut S)) (n ^ 2 * Din) (1 / 2) (twistLam M) :=
  (Robust.top_of_normal_index (conj_range_normal S) hidx hin).mono_lam hM

/-- Small groups: `m = 2`. -/
theorem good_of_small {S : Type u} [Group S] (hp : commutator S = ⊤) {D D₀ : ℕ}
    {ε ε₀ : ℝ} [Finite S] (h : Robust (⊤ : Subgroup (MulAut S)) D₀ ε₀ 1) (hD : D₀ ≤ D)
    (hε : ε ≤ ε₀) :
    ∃ m : ℕ, 2 ≤ m ∧ IsQuasirandom S m ∧ Robust (⊤ : Subgroup (MulAut S)) D ε (twistLam m) :=
  ⟨2, le_rfl, isQuasirandom_two hp, by rw [twistLam_two]; exact h.mono hD hε⟩

/-- Bounded outer automorphisms: `m = M`. -/
theorem good_of_outer {S : Type u} [Group S] [Finite S] {n Din D M : ℕ} {ε c : ℝ}
    (hM3 : 3 ≤ M) (hM : twistLam M ≤ c) (hq : IsQuasirandom S M)
    (hin : Robust (MulAut.conj (G := S)).range Din (1 / 2) c)
    (hidx : (MulAut.conj (G := S)).range.index ≤ n) (hD : n ^ 2 * Din ≤ D) (hε : ε ≤ 1 / 2) :
    ∃ m : ℕ, 2 ≤ m ∧ IsQuasirandom S m ∧ Robust (⊤ : Subgroup (MulAut S)) D ε (twistLam m) :=
  ⟨M, by omega, hq, (robust_top_of_outer hM hin hidx).mono hD hε⟩

/-- **NS12 Theorem T1** from the classification. -/
theorem twistedQuasisimple_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    TwistedQuasisimple.{u} := by
  obtain ⟨B, hB⟩ := exists_card_sporadic_le
  obtain ⟨Din, hDin, c, hc, h2⟩ := robust_inner_bdd (collisionBounded_of_classification hCFSG)
  obtain ⟨M, hM3, hMc⟩ := exists_twistLam_le hc
  obtain ⟨K, N₁, D₁, ε₁, hε₁, hL⟩ := lieLargeFieldCase_of_classification' hCFSG
  obtain ⟨NM, hNM⟩ := exists_isQuasirandom_of_card_quot_center.{u} M
  obtain ⟨Nout, hNout0, hNout⟩ := lie_outer_index_le K
  set c0 := max 360 (max B (max N₁ NM)) with hc0
  have hc360 : 360 ≤ c0 := le_max_left _ _
  have hcB : B ≤ c0 := (le_max_left _ _).trans (le_max_right _ _)
  have hc1 : N₁ ≤ c0 := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hc3 : NM ≤ c0 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨D₀, ε₀, hε₀, h0⟩ :=
    robust_small (twistedCoverQS_of_classification hCFSG) (c0 ^ (c0 ^ 3 + 1))
  set n := max 2 Nout with hn
  set D := max D₀ (max (n ^ 2 * Din) D₁) with hD
  set ε := min ε₀ (min (1 / 2) ε₁) with hε
  have hεpos : 0 < ε := lt_min hε₀ (lt_min (by norm_num) hε₁)
  have hεa : ε ≤ ε₀ := min_le_left _ _
  have hεb : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hDa : D₀ ≤ D := le_max_left _ _
  have hDb : n ^ 2 * Din ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDc : D₁ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine twistedQuasisimple_of_robust ⟨ε, hεpos, D, ?_⟩
  -- the small case
  have small : ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
      Nat.card (S ⧸ Subgroup.center S) ≤ c0 → ∃ m : ℕ, 2 ≤ m ∧ IsQuasirandom S m ∧
        Robust (⊤ : Subgroup (MulAut S)) D ε (twistLam m) := fun S _ _ hQ hc =>
    good_of_small hQ.1 (h0 S hQ (card_le_of_perfect_center hQ.1 hc)) hDa hεa
  -- the bounded outer case
  have outer : ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
      c0 < Nat.card (S ⧸ Subgroup.center S) →
      (MulAut.conj (G := S)).range.index ≤ n → ∃ m : ℕ, 2 ≤ m ∧ IsQuasirandom S m ∧
        Robust (⊤ : Subgroup (MulAut S)) D ε (twistLam m) := fun S _ _ hQ hc hi =>
    good_of_outer hM3 hMc (hNM S hQ (lt_of_le_of_lt hc3 hc)) (h2 S hQ) hi hDb hεb
  have key := simple_cases hCFSG
    (fun T _ => ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
      (S ⧸ Subgroup.center S ≃* T) → ∃ m : ℕ, 2 ≤ m ∧ IsQuasirandom S m ∧
        Robust (⊤ : Subgroup (MulAut S)) D ε (twistLam m))
    (fun e h S _ _ hQ e' => h S hQ (e'.trans e.symm))
    ?_ ?_ ?_
  · intro S _ _ hQ
    obtain ⟨hp, hs⟩ := hQ
    haveI : Finite (S ⧸ Subgroup.center S) := inferInstance
    exact key (S ⧸ Subgroup.center S) ⟨inferInstance, hs, qsasm_not_comm_quot hp hs⟩ S ⟨hp, hs⟩
      (MulEquiv.refl _)
  · intro m hm S _ _ hQ e
    have e' : S ⧸ Subgroup.center S ≃* alternatingGroup (Fin m) := e.trans MulEquiv.ulift
    by_cases h7 : 7 ≤ m
    · by_cases hc : Nat.card (S ⧸ Subgroup.center S) ≤ c0
      · exact small S hQ hc
      · have hi := (qsasm_outer_index_le hQ.1 e').trans (alt_outer_index_le h7)
        exact outer S hQ (not_le.mp hc) (hi.trans (le_max_left _ _))
    · apply small S hQ
      rw [Nat.card_congr e.toEquiv]
      exact (qsasm_card_alt_le (by omega) hm).trans hc360
  · intro d S _ _ hQ e
    haveI : Finite d.Group := (lie_isNonabSimple d).1
    have e' : S ⧸ Subgroup.center S ≃* d.Group := e.trans MulEquiv.ulift
    by_cases hd : d.fieldOrder ≤ K
    · by_cases hc : Nat.card (S ⧸ Subgroup.center S) ≤ c0
      · exact small S hQ hc
      · have hi := (qsasm_outer_index_le hQ.1 e').trans (hNout d hd)
        exact outer S hQ (not_le.mp hc) (hi.trans (le_max_right _ _))
    · by_cases hc : Nat.card (S ⧸ Subgroup.center S) ≤ c0
      · exact small S hQ hc
      · have hN : N₁ < Nat.card S :=
          lt_of_le_of_lt hc1 (lt_of_lt_of_le (not_le.mp hc) (card_quot_le S))
        obtain ⟨m, hm, hq, hr⟩ := hL d (not_le.mp hd) S hQ e' hN
        exact ⟨m, by omega, hq, (hr.mono hDc hεc)⟩
  · intro s S _ _ hQ e
    apply small S hQ
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Equiv.ulift]
    exact (hB s).trans hcB

end NikolovSegal.KeyThm.T1

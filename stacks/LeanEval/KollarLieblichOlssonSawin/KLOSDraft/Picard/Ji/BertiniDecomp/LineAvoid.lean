module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

set_option maxSynthPendingDepth 3

/-!
# A general line misses a closed cone of codimension `≥ 2` (algebraic core of Ji Lemma 2.13)
-/

@[expose] public noncomputable section

open MvPolynomial

universe u v

namespace KLOS.Ji.LineAvoid

/-- A `k`-algebra map from a polynomial ring in `n` variables to a finitely generated `k`-algebra of
Krull dimension `< n` is not injective (transcendence degree). -/
theorem not_injective_of_ringKrullDim_lt {k : Type u} [Field k] {σ : Type} [Finite σ]
    {B : Type v} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (h : ringKrullDim B < (Nat.card σ : WithBot ℕ∞)) (φ : MvPolynomial σ k →ₐ[k] B) :
    ¬ Function.Injective φ := by
  classical
  intro hinj
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI : Nontrivial B := by
    by_contra hB
    rw [not_nontrivial_iff_subsingleton] at hB
    exact one_ne_zero (hinj (Subsingleton.elim (φ 1) (φ 0)))
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing B (⊥ : Ideal B)
  by_cases H : ∃ P ∈ (⊥ : Ideal B).minimalPrimes, Ideal.comap φ P = ⊥
  · obtain ⟨P, hP, hcomap⟩ := H
    haveI : P.IsPrime := hP.1.1
    let φ' : MvPolynomial σ k →ₐ[k] B ⧸ P := (Ideal.Quotient.mkₐ k P).comp φ
    have hinj' : Function.Injective φ' := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      have : φ p ∈ P := by
        simpa [φ', Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] using hp
      have : p ∈ Ideal.comap φ P := this
      rw [hcomap] at this
      simpa using this
    haveI : IsDomain (B ⧸ P) := Ideal.Quotient.isDomain P
    have hai : AlgebraicIndependent k (fun i => φ' (X i)) := by
      rw [algebraicIndependent_iff_injective_aeval]
      have : (aeval fun i => φ' (X i)) = φ' := (MvPolynomial.aeval_unique φ').symm
      rw [this]; exact hinj'
    haveI : Algebra.FiniteType k (B ⧸ P) := (inferInstance : Algebra.FiniteType k B).of_surjective
      (Ideal.Quotient.mkₐ k P) Ideal.Quotient.mk_surjective
    let K := FractionRing (B ⧸ P)
    have hai' : AlgebraicIndependent k (fun i => algebraMap (B ⧸ P) K (φ' (X i))) :=
      hai.map' (f := IsScalarTower.toAlgHom k (B ⧸ P) K) (IsFractionRing.injective _ _)
    have hcard : Cardinal.lift.{v} (Cardinal.mk σ) ≤ Cardinal.lift.{0} (Algebra.trdeg k K) :=
      hai'.lift_cardinalMk_le_trdeg
    have hdim := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u, v, v, 0} k (B ⧸ P) K).1
    have h1 : (Nat.card σ : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ P) := by
      rw [hdim]
      have : ((Nat.card σ : ℕ) : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg k K) := by
        have h2 : Cardinal.toENat (Cardinal.lift.{v} (Cardinal.mk σ)) ≤
            Cardinal.toENat (Cardinal.lift.{0} (Algebra.trdeg k K)) :=
          Cardinal.toENat.monotone' hcard
        rw [Cardinal.toENat_lift, Cardinal.toENat_lift] at h2
        haveI := Fintype.ofFinite σ
        rwa [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card, Cardinal.toENat_nat] at h2
      exact_mod_cast this
    exact absurd (lt_of_le_of_lt (h1.trans (ringKrullDim_quotient_le P)) h) (lt_irrefl _)
  · push Not at H
    have hp : ∀ P ∈ (⊥ : Ideal B).minimalPrimes, ∃ p : MvPolynomial σ k, φ p ∈ P ∧ p ≠ 0 := by
      intro P hP
      obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (H P hP)
      exact ⟨p, hp, hp0⟩
    choose p hpP hp0 using hp
    let q : MvPolynomial σ k := ∏ P ∈ hfin.toFinset.attach, p P.1 (hfin.mem_toFinset.1 P.2)
    have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun P _ => hp0 _ _
    have hqP : ∀ P ∈ (⊥ : Ideal B).minimalPrimes, φ q ∈ P := by
      intro P hP
      have hmem : (⟨P, hfin.mem_toFinset.2 hP⟩ : hfin.toFinset) ∈ hfin.toFinset.attach :=
        Finset.mem_attach _ _
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun P : hfin.toFinset => p P.1 (hfin.mem_toFinset.1 P.2)) hmem
      show φ q ∈ P
      have : q = p P hP * c := hc
      rw [this, map_mul]
      exact Ideal.mul_mem_right _ _ (hpP P hP)
    have hrad : φ q ∈ (⊥ : Ideal B).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      exact (Submodule.mem_sInf).2 fun P hP => hqP P hP
    obtain ⟨m, hm⟩ := hrad
    have : q ^ m = 0 := hinj (by simpa [map_pow] using hm)
    exact hq0 (pow_eq_zero_iff'.1 this).1 |>.elim

theorem lt_two_mul_of_add_two_le (N : ℕ) (d : WithBot ℕ∞) (hd : d + 2 ≤ (N : WithBot ℕ∞)) :
    d + ((N + 1 : ℕ) : WithBot ℕ∞) < ((N + N : ℕ) : WithBot ℕ∞) := by
  induction d using WithBot.recBotCoe with
  | bot => simp
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h0 : ((⊤ : ℕ∞) : WithBot ℕ∞) + 2 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by norm_cast
      rw [h0] at hd
      have h' : (⊤ : ℕ∞) ≤ (N : ℕ∞) := by exact_mod_cast hd
      exact ENat.coe_ne_top N (top_le_iff.1 h')
    | coe n =>
      have h2 : n + 2 ≤ N := by
        have h1 : ((n : ℕ) : WithBot ℕ∞) + 2 ≤ (N : WithBot ℕ∞) := by simpa using hd
        exact_mod_cast h1
      have : ((n + (N + 1) : ℕ) : WithBot ℕ∞) < ((N + N : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast (by omega : n + (N + 1) < N + N)
      exact_mod_cast this

/-- **Chart statement**: if `S ⊆ kᴺ` has Zariski closure of dimension `≤ N - 2`, then for a general
pair `(s, t)` no point `s + β t` lies in `S`. -/
theorem exists_poly_chart {k : Type u} [Field k] {N : ℕ} (S : Set (Fin N → k))
    (hdim : ringKrullDim (MvPolynomial (Fin N) k ⧸ MvPolynomial.vanishingIdeal k S) + 2 ≤ N) :
    ∃ F : MvPolynomial (Fin N ⊕ Fin N) k, F ≠ 0 ∧
      ∀ (s t : Fin N → k) (β : k), eval (Sum.elim s t) F ≠ 0 → s + β • t ∉ S := by
  classical
  let J := MvPolynomial.vanishingIdeal k S
  let R := MvPolynomial (Fin N) k ⧸ J
  let B := MvPolynomial (Fin N ⊕ Unit) R
  haveI : Algebra.FiniteType k R :=
    (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin N) k)).of_surjective
      (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have hB : ringKrullDim B < (Nat.card (Fin N ⊕ Fin N) : WithBot ℕ∞) := by
    have e : ringKrullDim B = ringKrullDim R + ((N + 1 : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
      simp
    rw [e]
    simpa using lt_two_mul_of_add_two_le N _ hdim
  let φ : MvPolynomial (Fin N ⊕ Fin N) k →ₐ[k] B :=
    aeval (Sum.elim (fun i => C (Ideal.Quotient.mk J (X i)) - X (Sum.inr ()) * X (Sum.inl i))
      (fun i => X (Sum.inl i)))
  obtain ⟨F, hF0, hF⟩ : ∃ F, φ F = 0 ∧ F ≠ 0 := by
    have := not_injective_of_ringKrullDim_lt hB φ
    rw [injective_iff_map_eq_zero] at this
    push Not at this
    exact this
  refine ⟨F, hF, fun s t β hne hmem => hne ?_⟩
  have hJ : ∀ p ∈ J, aeval (s + β • t) p = 0 := fun p hp =>
    (MvPolynomial.mem_vanishingIdeal_iff.1 hp) _ hmem
  let evR : R →ₐ[k] k := Ideal.Quotient.liftₐ J (aeval (s + β • t)) hJ
  let ψ : B →ₐ[k] k := aevalTower evR (Sum.elim t (fun _ => β))
  have hC : ∀ r : R, ψ (C r) = evR r := fun r => aevalTower_C evR _ r
  have hX : ∀ i, ψ (X i) = Sum.elim t (fun _ => β) i := fun i => aevalTower_X evR _ i
  have hψφ : ψ.comp φ = aeval (Sum.elim s t) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    cases i with
    | inl i =>
      simp only [AlgHom.comp_apply, φ, aeval_X, Sum.elim_inl, map_sub, map_mul, hC, hX,
        Sum.elim_inr]
      show (aeval (s + β • t)) (MvPolynomial.X i) - β * t i = s i
      rw [aeval_X]
      simp
    | inr i =>
      simp only [AlgHom.comp_apply, φ, aeval_X, Sum.elim_inr]
      exact hX _
  have := congrArg (fun g => g F) hψφ
  simp only [AlgHom.comp_apply, hF0, map_zero] at this
  rw [← MvPolynomial.coe_aeval_eq_eval]
  exact this.symm

open KLOS.Bertini in
/-- **A general line misses a closed cone of codimension `≥ 2`.**  If `S ⊆ W` is stable under
nonzero scalars and the Zariski closure of its coordinates in `𝔸ᴺ` has dimension `≤ N - 2`, then for
a general pair `(s, t)` no point `a s + b t`, `(a, b) ≠ 0`, lies in `S`. -/
theorem isGeneral_line_avoid {k : Type u} [Field k] {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (S : Set W) (hS : ∀ w ∈ S, ∀ c : k, c ≠ 0 → c • w ∈ S)
    (hdim : ringKrullDim (MvPolynomial (Fin (Module.finrank k W)) k ⧸
        MvPolynomial.vanishingIdeal k (coords (k := k) '' S)) + 2 ≤
      (Module.finrank k W : WithBot ℕ∞)) :
    IsGeneral (k := k) (V := W × W)
      (fun st => ∀ a b : k, (a, b) ≠ (0, 0) → a • st.1 + b • st.2 ∉ S) := by
  classical
  set N := Module.finrank k W with hN
  let S0 : Set (Fin N → k) := coords (k := k) '' S
  have hcoords_add : ∀ x y : W, coords (k := k) (x + y) = coords x + coords y := by
    intro x y; ext i; simp [coords]
  have hcoords_smul : ∀ (c : k) (x : W), coords (k := k) (c • x) = c • coords x := by
    intro c x; ext i; simp [coords]
  obtain ⟨F₁, hF₁, hF₁S⟩ := exists_poly_chart S0 hdim
  let F₂ : MvPolynomial (Fin N ⊕ Fin N) k := rename Sum.swap F₁
  have hF₂ : F₂ ≠ 0 := fun h =>
    hF₁ ((rename_injective _ Sum.swap_leftInverse.injective) (by simpa [F₂] using h))
  have hF₂S : ∀ (s t : Fin N → k) (β : k), eval (Sum.elim s t) F₂ ≠ 0 → t + β • s ∉ S0 := by
    intro s t β h
    refine hF₁S t s β ?_
    have : eval (Sum.elim s t) F₂ = eval (Sum.elim t s) F₁ := by
      have hc : (Sum.elim s t ∘ Sum.swap) = Sum.elim t s := by
        ext i; cases i <;> rfl
      simp only [F₂, eval_rename, hc]
    rwa [this] at h
  let F := F₁ * F₂
  have hF : F ≠ 0 := mul_ne_zero hF₁ hF₂
  let b₀ := Module.finBasis k W
  let b' : Module.Basis (Fin N ⊕ Fin N) k (W × W) := b₀.prod b₀
  obtain ⟨G, hG0, hG⟩ := KLOS.Bertini.exists_poly_of_basis (Module.finBasis k (W × W)) b' F hF
  refine ⟨G, hG0, fun st hst a b hab hmem => ?_⟩
  have hrepr : ⇑(b'.repr st) = Sum.elim (coords (k := k) st.1) (coords (k := k) st.2) := by
    ext i; cases i with
    | inl i => simp [b', coords, b₀, Module.Basis.prod_repr_inl]
    | inr i => simp [b', coords, b₀, Module.Basis.prod_repr_inr]
  have hne : eval (Sum.elim (coords (k := k) st.1) (coords (k := k) st.2)) F ≠ 0 := by
    rw [← hrepr, ← hG]; exact hst
  have hne1 : eval (Sum.elim (coords (k := k) st.1) (coords (k := k) st.2)) F₁ ≠ 0 :=
    fun h => hne (by simp [F, h])
  have hne2 : eval (Sum.elim (coords (k := k) st.1) (coords (k := k) st.2)) F₂ ≠ 0 :=
    fun h => hne (by simp [F, h])
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl; exact hab (by simp [ha])
    subst ha
    have h1 : b⁻¹ • (b • st.2) ∈ S := hS _ (by simpa using hmem) _ (inv_ne_zero hb)
    rw [inv_smul_smul₀ hb] at h1
    refine hF₂S _ _ 0 hne2 ?_
    simpa using ⟨st.2, h1, rfl⟩
  · have h1 : a⁻¹ • (a • st.1 + b • st.2) ∈ S := hS _ hmem _ (inv_ne_zero ha)
    refine hF₁S _ _ (a⁻¹ * b) hne1 ⟨_, h1, ?_⟩
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [hcoords_add, hcoords_smul]

end KLOS.Ji.LineAvoid

end

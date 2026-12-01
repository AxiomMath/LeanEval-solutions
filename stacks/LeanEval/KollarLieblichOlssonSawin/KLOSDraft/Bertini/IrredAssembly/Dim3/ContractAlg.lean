module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Henselian
public import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness
public import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness.Noetherian

set_option maxSynthPendingDepth 3

/-!
# Generic flatness and heights of points over a general point of the plane (dim3, step C, algebra)

For a domain `R` of finite type over `k`, and `r₁, r₂ ∈ R` algebraically independent over `k`,
there is a nonzero polynomial `G ∈ k[x,y]` such that for `G(a,b) ≠ 0` every prime of `R`
containing `r₁ - a` and `r₂ - b` has height at least `2` (generic flatness + going down).
-/

@[expose] public noncomputable section

open MvPolynomial

universe u

namespace KLOS.Bertini.Dim3

variable {k : Type u} [Field k]

/-- The maximal ideal `(x - a, y - b)` of `k[x,y]` has height at least `2`. -/
theorem two_le_height_ker_eval (a b : k) :
    (2 : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval (![a, b] : Fin 2 → k))).height := by
  classical
  let ev1 : MvPolynomial (Fin 2) k →+* Polynomial k :=
    (MvPolynomial.aeval (R := k) (S₁ := Polynomial k) ![Polynomial.C a, Polynomial.X]).toRingHom
  have hev : ∀ q, MvPolynomial.eval (![a, b] : Fin 2 → k) q = Polynomial.eval b (ev1 q) := by
    intro q
    have : MvPolynomial.eval (![a, b] : Fin 2 → k) = (Polynomial.evalRingHom b).comp ev1 :=
      MvPolynomial.ringHom_ext (fun r => by simp [ev1])
        (fun i => by fin_cases i <;> simp [ev1])
    exact congrArg (fun F => F q) this
  set m := RingHom.ker (MvPolynomial.eval (![a, b] : Fin 2 → k)) with hm
  set p := RingHom.ker ev1 with hp
  haveI : p.IsPrime := RingHom.ker_isPrime ev1
  haveI : m.IsPrime := RingHom.ker_isPrime _
  have hX0 : (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 2) k) ∈ p := by
    simp [hp, RingHom.mem_ker, ev1]
  have hX0ne : (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin 2) k) ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (![a + 1, 0] : Fin 2 → k)) h
    simp at this
  have hbot : (⊥ : Ideal (MvPolynomial (Fin 2) k)) < p :=
    bot_lt_iff_ne_bot.2 fun h => hX0ne (by simpa [h] using hX0)
  have hpm : p < m := by
    refine lt_of_le_of_ne (fun q hq => ?_) (fun h => ?_)
    · rw [hm, RingHom.mem_ker, hev]
      have : ev1 q = 0 := hq
      simp [this]
    · have h1 : (MvPolynomial.X 1 - MvPolynomial.C b : MvPolynomial (Fin 2) k) ∈ m := by
        simp [hm, RingHom.mem_ker]
      rw [← h] at h1
      have : ev1 (MvPolynomial.X 1 - MvPolynomial.C b) = 0 := h1
      simp [ev1] at this
      exact Polynomial.X_sub_C_ne_zero b this
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hpm
  calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
    _ ≤ (⊥ : Ideal (MvPolynomial (Fin 2) k)).height + 1 + 1 := add_le_add_left (add_le_add_left zero_le 1) 1
    _ ≤ p.height + 1 := by gcongr
    _ ≤ m.height := h2

/-- **Generic flatness step.** For `R` a domain of finite type over `k` and `r₁, r₂ ∈ R`
algebraically independent, there is `0 ≠ G ∈ k[x,y]` such that whenever `G(a,b) ≠ 0`, every prime
of `R` containing `r₁ - a` and `r₂ - b` has height at least `2` (it contracts to the maximal ideal
`(x-a,y-b)` of `k[x,y]`, away from `G`, and `k[x,y]_G → R_G` is free hence flat). -/
theorem exists_poly_two_le_height {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] (r₁ r₂ : R) (hind : AlgebraicIndependent k ![r₁, r₂]) :
    ∃ G : MvPolynomial (Fin 2) k, G ≠ 0 ∧
      ∀ a b : k, MvPolynomial.eval (![a, b] : Fin 2 → k) G ≠ 0 →
      ∀ P : Ideal R, P.IsPrime → r₁ - algebraMap k R a ∈ P → r₂ - algebraMap k R b ∈ P →
        (2 : ℕ∞) ≤ P.height := by
  classical
  let φ : (MvPolynomial (Fin 2) k) →ₐ[k] R := MvPolynomial.aeval ![r₁, r₂]
  have hφ : Function.Injective φ := hind
  letI : Algebra (MvPolynomial (Fin 2) k) R := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin 2) k) R :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  haveI : Algebra.FiniteType (MvPolynomial (Fin 2) k) R :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ R
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨G, hG0, hfree⟩ := Module.exists_ne_zero_free_localizedModule_away
    (R := (MvPolynomial (Fin 2) k)) (S := R) (M := R)
  refine ⟨G, hG0, fun a b hab P hP h1 h2 => ?_⟩
  set m : Ideal (MvPolynomial (Fin 2) k) := RingHom.ker (MvPolynomial.eval (![a, b] : Fin 2 → k)) with hm
  haveI : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩)
  have hmP : m = Ideal.comap (algebraMap (MvPolynomial (Fin 2) k) R) P := by
    refine Ideal.IsMaximal.eq_of_le inferInstance (Ideal.comap_ne_top _ hP.ne_top) (fun q hq => ?_)
    have hq' : MvPolynomial.eval (![a, b] : Fin 2 → k) q = 0 := hq
    let ψ1 : (MvPolynomial (Fin 2) k) →ₐ[k] R ⧸ P := (Ideal.Quotient.mkₐ k P).comp φ
    let ψ2 : (MvPolynomial (Fin 2) k) →ₐ[k] R ⧸ P := (Algebra.ofId k (R ⧸ P)).comp (MvPolynomial.aeval (![a, b] : Fin 2 → k))
    have : ψ1 = ψ2 := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [ψ1, ψ2]
        simp [φ]
        exact (Ideal.Quotient.eq.2 h1)
      · simp only [ψ1, ψ2]
        simp [φ]
        exact (Ideal.Quotient.eq.2 h2)
    have h3 : ψ1 q = 0 := by
      rw [this]
      simp only [ψ2, AlgHom.comp_apply]
      have : MvPolynomial.aeval (![a, b] : Fin 2 → k) q = 0 := hq'
      simp [this]
    show φ q ∈ P
    exact (Ideal.Quotient.eq_zero_iff_mem (I := P)).1 h3
  have hGm : G ∉ m := by simpa [hm, RingHom.mem_ker] using hab
  have hdisj : Disjoint (Submonoid.powers G : Set (MvPolynomial (Fin 2) k)) (m : Set (MvPolynomial (Fin 2) k)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hGm (Ideal.IsPrime.mem_of_pow_mem inferInstance n hn)
  let Rf := Localization (Submonoid.powers G)
  let Mf := Localization (Algebra.algebraMapSubmonoid R (Submonoid.powers G))
  haveI : IsLocalizedModule (Submonoid.powers G)
      (IsScalarTower.toAlgHom (MvPolynomial (Fin 2) k) R Mf).toLinearMap := by
    rw [isLocalizedModule_iff_isLocalization]; infer_instance
  have hfreeM : Module.Free Rf Mf := hfree Rf Mf (IsScalarTower.toAlgHom (MvPolynomial (Fin 2) k) R Mf).toLinearMap
  haveI : Algebra.HasGoingDown Rf Mf := Algebra.HasGoingDown.of_flat
  haveI : IsNoetherianRing Rf := inferInstance
  haveI : IsNoetherianRing Mf :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid R (Submonoid.powers G)) Mf inferInstance
  have hm' : (Ideal.map (algebraMap (MvPolynomial (Fin 2) k) Rf) m).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers G) Rf m inferInstance hdisj
  have hdisjP : Disjoint (Algebra.algebraMapSubmonoid R (Submonoid.powers G) : Set R) (P : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩ hn
    have : G ^ n ∈ m := by
      rw [hmP]; simpa using hn
    exact hGm (Ideal.IsPrime.mem_of_pow_mem inferInstance n this)
  have hQ : (Ideal.map (algebraMap R Mf) P).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Algebra.algebraMapSubmonoid R (Submonoid.powers G))
      Mf P hP hdisjP
  have hQP : Ideal.under R (Ideal.map (algebraMap R Mf) P) = P :=
    IsLocalization.comap_map_of_isPrime_disjoint (Algebra.algebraMapSubmonoid R (Submonoid.powers G))
      Mf hP hdisjP
  have hm'm : Ideal.under (MvPolynomial (Fin 2) k) (Ideal.map (algebraMap (MvPolynomial (Fin 2) k) Rf) m) = m :=
    IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers G) Rf inferInstance hdisj
  haveI : (Ideal.map (algebraMap R Mf) P).LiesOver (Ideal.map (algebraMap (MvPolynomial (Fin 2) k) Rf) m) := by
    constructor
    set Q := Ideal.map (algebraMap R Mf) P
    have hq : Ideal.under (MvPolynomial (Fin 2) k) (Ideal.under Rf Q) = m := by
      have e : Ideal.under (MvPolynomial (Fin 2) k) (Ideal.under Rf Q) = Ideal.under (MvPolynomial (Fin 2) k) Q := by
        simp only [Ideal.under, Ideal.comap_comap]
        congr 1
        exact (IsScalarTower.algebraMap_eq _ Rf Mf).symm
      rw [e]
      have e2 : Ideal.under (MvPolynomial (Fin 2) k) Q = Ideal.under (MvPolynomial (Fin 2) k) (Ideal.under R Q) := by
        simp only [Ideal.under, Ideal.comap_comap]
        congr 1
      rw [e2, hQP, hmP]
    have := IsLocalization.map_comap (Submonoid.powers G) Rf (Ideal.under Rf Q)
    rw [hq] at this
    exact this
  have h4 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (Ideal.map (algebraMap (MvPolynomial (Fin 2) k) Rf) m) (Ideal.map (algebraMap R Mf) P)
  have h5 : (Ideal.map (algebraMap (MvPolynomial (Fin 2) k) Rf) m).height = m.height := by
    rw [← IsLocalization.height_under (Submonoid.powers G) (Ideal.map (algebraMap (MvPolynomial (Fin 2) k) Rf) m), hm'm]
  have h6 : (Ideal.map (algebraMap R Mf) P).height = P.height := by
    rw [← IsLocalization.height_under (Algebra.algebraMapSubmonoid R (Submonoid.powers G))
      (Ideal.map (algebraMap R Mf) P), hQP]
  calc (2 : ℕ∞) ≤ m.height := two_le_height_ker_eval a b
    _ = (Ideal.map (algebraMap (MvPolynomial (Fin 2) k) Rf) m).height := h5.symm
    _ ≤ _ := le_self_add
    _ = P.height := by rw [← h4, h6]

end KLOS.Bertini.Dim3

end

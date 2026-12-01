module

public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedDefs

set_option maxSynthPendingDepth 3

/-!
# Field-theoretic lemmas for the core of Bertini's theorem

* `isAlgebraic_of_perfectRing_of_essFiniteType`: a perfect field that is finitely generated over a
  field `F` is algebraic over `F`.  (Every element is a `p`-th power, so `d(y^p) = p y^{p-1} dy = 0`
  kills `Ω[κ⁄F]`; hence `κ` is formally unramified, so separable algebraic, over `F` by
  `Algebra.FormallyUnramified.isSeparable`.)
* `perfectRing_of_formallyUnramified_of_mem_range_frobenius`: if `κ` is finitely generated over a
  perfect field `F`, and `F[T] → κ`, `Tᵢ ↦ uᵢ`, is formally unramified, and all `uᵢ` are `p`-th powers
  in `κ`, then `κ` is perfect.  (Proof: `Algebra.FormallyUnramified.of_comp` makes `κ` formally
  unramified over the subfield `F(u)`, hence finite separable over it
  (`Algebra.FormallyUnramified.iff_isSeparable`); but `F(u) ⊆ κᵖ` since `F = Fᵖ` and `uᵢ ∈ κᵖ`, so
  `κ/κᵖ` is separable and purely inseparable, i.e. trivial.)
* `not_isPthPower_sum_pow`: in `Frac(κ[z₁..z_N])` the element `∑ uᵢ zᵢ^q`, `q = pᵉ`, `e ≥ 1`, is not a
  `p`-th power as soon as some `uᵢ ∉ κᵖ`.  (A `p`-th power `w^p` in the fraction field of the UFD
  `κ[z]` that lies in `κ[z]` is `w'^p` with `w' ∈ κ[z]`, i.e. has all coefficients in `κᵖ`
  and all exponents divisible by `p`.)
-/

@[expose] public noncomputable section

universe u v

namespace KLOS

theorem isAlgebraic_of_perfectRing_of_essFiniteType {F : Type u} {κ : Type v} [Field F] [Field κ]
    [Algebra F κ] [Algebra.EssFiniteType F κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    [PerfectRing κ p] : Algebra.IsAlgebraic F κ := by
  have hD : ∀ x : κ, KaehlerDifferential.D F κ x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := surjective_frobenius κ p x
    rw [frobenius_def, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul κ, CharP.cast_eq_zero,
      zero_smul]
  have hsub : Subsingleton Ω[κ⁄F] := by
    have h := KaehlerDifferential.span_range_derivation F κ
    have hr : Set.range (KaehlerDifferential.D F κ) ⊆ {0} := by
      rintro _ ⟨x, rfl⟩
      exact hD x
    rw [(Submodule.span_eq_bot (R := κ)).mpr fun x hx => hr hx] at h
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ (⊥ : Submodule κ Ω[κ⁄F]) := h ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Submodule κ Ω[κ⁄F]) := h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]
  have : Algebra.FormallyUnramified F κ := ⟨hsub⟩
  have := Algebra.FormallyUnramified.isSeparable F κ
  infer_instance

theorem perfectRing_of_formallyUnramified_of_mem_range_frobenius {F : Type u} {κ : Type v}
    [Field F] [Field κ] [Algebra F κ] [Algebra.EssFiniteType F κ] (p : ℕ) [Fact p.Prime]
    [CharP κ p] [PerfectRing F p] {ι : Type} (u : ι → κ)
    (hu : (MvPolynomial.aeval u : MvPolynomial ι F →ₐ[F] κ).toRingHom.FormallyUnramified)
    (hp : ∀ i, u i ∈ Set.range (frobenius κ p)) : PerfectRing κ p := by
  obtain ⟨L, hL⟩ : ∃ L : Subfield κ, L = (frobenius κ p).fieldRange := ⟨_, rfl⟩
  have hmem : ∀ x : κ, x ∈ L ↔ x ∈ Set.range (frobenius κ p) := by
    intro x; rw [hL, RingHom.mem_fieldRange]; rfl
  have hF : ∀ f : F, algebraMap F κ f ∈ L := by
    intro f
    obtain ⟨g, rfl⟩ := (PerfectRing.bijective_frobenius (R := F) (p := p)).2 f
    rw [hmem, map_pow]
    exact ⟨algebraMap F κ g, rfl⟩
  letI : Algebra F L := ((algebraMap F κ).codRestrict L hF).toAlgebra
  haveI : IsScalarTower F L κ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let u' : ι → L := fun i => ⟨u i, (hmem _).2 (hp i)⟩
  have hcomp : (MvPolynomial.aeval u : MvPolynomial ι F →ₐ[F] κ).toRingHom =
      (algebraMap L κ).comp (MvPolynomial.aeval u' : MvPolynomial ι F →ₐ[F] L).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [u', ← IsScalarTower.algebraMap_apply]
    · intro i; simp [u']; rfl
  rw [hcomp] at hu
  have h1 : (algebraMap L κ).FormallyUnramified := RingHom.FormallyUnramified.of_comp hu
  have : Algebra.FormallyUnramified L κ := RingHom.formallyUnramified_algebraMap.mp h1
  have : Algebra.EssFiniteType L κ := Algebra.EssFiniteType.of_comp F L κ
  have : Algebra.IsSeparable L κ := Algebra.FormallyUnramified.isSeparable L κ
  haveI : CharP L p := (Algebra.charP_iff L κ p).mpr inferInstance
  have : IsPurelyInseparable L κ := by
    rw [isPurelyInseparable_iff_pow_mem L p]
    intro x
    refine ⟨1, ⟨⟨x ^ p, (hmem _).2 ⟨x, rfl⟩⟩, ?_⟩⟩
    simp; rfl
  refine PerfectRing.ofSurjective κ p fun x => ?_
  obtain ⟨⟨y, hy⟩, rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable L κ x
  obtain ⟨z, hz⟩ := (hmem y).1 hy
  exact ⟨z, hz⟩

theorem not_isPthPower_sum_pow {κ : Type u} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    {ι : Type} [Fintype ι] (e : ℕ) (he : 1 ≤ e) (u : ι → κ)
    (hu : ∃ i, u i ∉ Set.range (frobenius κ p))
    (w : FractionRing (MvPolynomial ι κ)) :
    algebraMap (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ))
      (∑ i, MvPolynomial.C (u i) * MvPolynomial.X i ^ (p ^ e)) ≠ w ^ p := by
  classical
  intro hw
  obtain ⟨i, hi⟩ := hu
  have hint : IsIntegral (MvPolynomial ι κ) w :=
    IsIntegral.of_pow (Fact.out : p.Prime).pos (hw ▸ isIntegral_algebraMap)
  obtain ⟨v, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← map_pow] at hw
  have hv := IsFractionRing.injective (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) hw
  let ψ : MvPolynomial ι κ →+* Polynomial κ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then Polynomial.X else 0)
  have hψ := congrArg ψ hv
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  simp only [map_sum, map_mul, map_pow, ψ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    apply_ite (· ^ (p ^ e)), zero_pow hpe, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hψ
  set f := MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then Polynomial.X else 0) v
  have hc := congrArg (fun g => Polynomial.coeff g (p ^ (e - 1) * p)) hψ
  rw [← Polynomial.map_frobenius_expand p f, Polynomial.coeff_map, Polynomial.coeff_expand_mul
    (Fact.out : p.Prime).pos, ← pow_succ, Nat.sub_add_cancel he, Polynomial.coeff_C_mul_X_pow,
    if_pos rfl] at hc
  exact hi ⟨_, hc.symm⟩

end KLOS

end

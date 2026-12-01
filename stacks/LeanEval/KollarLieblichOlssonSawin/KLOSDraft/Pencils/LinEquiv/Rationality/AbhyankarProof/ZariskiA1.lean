module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.Defs
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.KrullDimension.Regular

set_option maxSynthPendingDepth 3

/-!
# Abhyankar, step 5, node A1: the quotient of `S[y/x]` by `x`
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

namespace A1

open IsLocalRing

variable {K : Type v} [Field K]

theorem isRelPrime_of_span (S : Subring K) [IsLocalRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 2) (x y : S)
    (hspan : maximalIdeal S = Ideal.span {x, y}) : IsRelPrime x y := by
  intro d hdx hdy
  by_contra hd
  have hle : maximalIdeal S ≤ Ideal.span {d} := by
    rw [hspan, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr hdx
    · exact Ideal.mem_span_singleton.mpr hdy
  have hge : Ideal.span {d} ≤ maximalIdeal S := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hd
  have heq : maximalIdeal S = Ideal.span {d} := le_antisymm hle hge
  have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)
  rw [hdim, heq] at h1
  have h2 : (Ideal.span {d}).spanFinrank ≤ 1 := by
    simpa using Submodule.spanFinrank_span_le_ncard_of_finite (R := S) (s := {d}) (Set.finite_singleton d)
  have h3 : (Ideal.span {d}).spanFinrank = 2 := by exact_mod_cast h1
  omega

open Polynomial

/-- The evaluation map `S[T] → K`, `T ↦ y / x`. -/
def phi (S : Subring K) (x y : S) : S[X] →+* K :=
  Polynomial.eval₂RingHom S.subtype ((y : K) / x)

@[simp] theorem phi_C (S : Subring K) (x y a : S) : phi S x y (Polynomial.C a) = a := by
  show eval₂ S.subtype _ _ = _
  simp

@[simp] theorem phi_X (S : Subring K) (x y : S) : phi S x y Polynomial.X = (y : K) / x := by
  show eval₂ S.subtype _ _ = _
  simp

theorem natDegree_sub_leading_le {R : Type*} [CommRing R] (f : R[X]) (n : ℕ)
    (hf : f.natDegree ≤ n + 1) : (f - Polynomial.C (f.coeff (n + 1)) * Polynomial.X ^ (n + 1)).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_sub, coeff_C_mul_X_pow]
  by_cases h : N = n + 1
  · subst h; simp
  · have : f.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h, this]

theorem exists_mul_phi (S : Subring K) (x y : S) (hx : (x : K) ≠ 0) :
    ∀ (n : ℕ) (f : S[X]), f.natDegree ≤ n → ∃ s : S, (s : K) = (x : K) ^ n * phi S x y f := by
  intro n
  induction n with
  | zero =>
    intro f hf
    rw [eq_C_of_natDegree_le_zero hf]
    exact ⟨f.coeff 0, by simp [phi]⟩
  | succ n ih =>
    intro f hf
    obtain ⟨s, hs⟩ := ih _ (natDegree_sub_leading_le f n hf)
    refine ⟨x * s + f.coeff (n + 1) * y ^ (n + 1), ?_⟩
    have hf' : f = (f - Polynomial.C (f.coeff (n + 1)) * Polynomial.X ^ (n + 1)) + C (f.coeff (n + 1)) * Polynomial.X ^ (n + 1) := by
      ring
    conv_rhs => rw [hf']
    simp only [map_add, map_mul, map_pow, phi_C, phi_X] at hs ⊢
    push_cast
    have e : (x : K) ^ (n + 1) * ((y : K) / x) ^ (n + 1) = (y : K) ^ (n + 1) := by
      rw [← mul_pow, mul_div_cancel₀ _ hx]
    linear_combination (x : K) * hs - ((f.coeff (n + 1) : S) : K) * e

theorem phi_gen (S : Subring K) (x y : S) (hx : (x : K) ≠ 0) :
    phi S x y (Polynomial.C x * Polynomial.X - Polynomial.C y) = 0 := by
  simp only [map_sub, map_mul, phi_C, phi_X]
  field_simp
  simp

theorem mem_span_gen_of_phi_eq_zero (S : Subring K) [DecompositionMonoid S] (x y : S) (hx : (x : K) ≠ 0)
    (hrel : IsRelPrime x y) :
    ∀ (n : ℕ) (f : S[X]), f.natDegree ≤ n → phi S x y f = 0 →
      f ∈ Ideal.span {Polynomial.C x * Polynomial.X - Polynomial.C y} := by
  intro n
  induction n with
  | zero =>
    intro f hf h0
    rw [eq_C_of_natDegree_le_zero hf] at h0 ⊢
    rw [phi_C] at h0
    have : f.coeff 0 = 0 := Subtype.ext h0
    rw [this]; simp
  | succ n ih =>
    intro f hf h0
    obtain ⟨s, hs⟩ := exists_mul_phi S x y hx n _ (natDegree_sub_leading_le f n hf)
    set a := f.coeff (n + 1) with ha
    have hphi : phi S x y (f - Polynomial.C a * Polynomial.X ^ (n + 1)) =
        - (a : K) * ((y : K) / x) ^ (n + 1) := by
      have := h0
      rw [show f = (f - Polynomial.C a * Polynomial.X ^ (n + 1)) + Polynomial.C a * Polynomial.X ^ (n + 1) by ring,
        map_add, map_mul, map_pow, phi_C, phi_X] at this
      linear_combination this
    have hmul : a * y ^ (n + 1) = (-s) * x := by
      apply Subtype.ext
      push_cast
      have e : (x : K) ^ (n + 1) * ((y : K) / x) ^ (n + 1) = (y : K) ^ (n + 1) := by
        rw [← mul_pow, mul_div_cancel₀ _ hx]
      have e2 : (s : K) = (x : K) ^ n * (-(a : K) * ((y : K) / x) ^ (n + 1)) := by rw [hs, hphi]
      linear_combination (x : K) * e2 - (a : K) * e
    have hdvd : x ∣ a := by
      have : x ∣ a * y ^ (n + 1) := ⟨-s, by rw [hmul]; ring⟩
      exact (hrel.pow_right).dvd_of_dvd_mul_right this
    obtain ⟨b, hb⟩ := hdvd
    have hg : (f - Polynomial.C b * Polynomial.X ^ n *
        (Polynomial.C x * Polynomial.X - Polynomial.C y)).natDegree ≤ n := by
      have : f - Polynomial.C b * Polynomial.X ^ n * (Polynomial.C x * Polynomial.X - Polynomial.C y)
          = (f - Polynomial.C a * Polynomial.X ^ (n + 1)) + Polynomial.C (b * y) * Polynomial.X ^ n := by
        rw [hb]; simp only [map_mul]; ring
      rw [this]
      exact (natDegree_add_le _ _).trans (max_le (natDegree_sub_leading_le f n hf)
        (natDegree_C_mul_X_pow_le _ _))
    have hg0 : phi S x y (f - Polynomial.C b * Polynomial.X ^ n *
        (Polynomial.C x * Polynomial.X - Polynomial.C y)) = 0 := by
      rw [map_sub, h0, map_mul, phi_gen S x y hx]; simp
    have := ih _ hg hg0
    have h2 : Polynomial.C b * Polynomial.X ^ n *
        (Polynomial.C x * Polynomial.X - Polynomial.C y) ∈
        Ideal.span {Polynomial.C x * Polynomial.X - Polynomial.C y} :=
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have := Ideal.add_mem _ this h2
    simpa using this

theorem phi_mem_closure (S : Subring K) (x y : S) (f : S[X]) :
    phi S x y f ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x}) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact Subring.add_mem _ hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, phi_C, phi_X]
    have hy : (y : K) / x ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x}) :=
      Subring.subset_closure (Or.inr rfl)
    have ha : (a : K) ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x}) :=
      Subring.subset_closure (Or.inl a.2)
    exact Subring.mul_mem _ ha (Subring.pow_mem _ hy _)

theorem exists_phi_eq (S : Subring K) (x y : S) {z : K}
    (hz : z ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x})) : ∃ f : S[X], phi S x y f = z := by
  have : Subring.closure ((S : Set K) ∪ {(y : K) / x}) ≤ (phi S x y).range := by
    rw [Subring.closure_le]
    rintro w (hw | hw)
    · exact ⟨Polynomial.C ⟨w, hw⟩, by simp⟩
    · rw [Set.mem_singleton_iff] at hw
      exact ⟨Polynomial.X, by simp [hw]⟩
  exact this hz

theorem exists_theta (S : Subring K) [IsLocalRing S] [DecompositionMonoid S] (x y : S)
    (hx : (x : K) ≠ 0) (hrel : IsRelPrime x y) (hspan : maximalIdeal S = Ideal.span {x, y}) :
    ∃ θ : Subring.closure ((S : Set K) ∪ {(y : K) / x}) →+* Polynomial (ResidueField S),
      (∀ z : S, θ ⟨z, Subring.subset_closure (Or.inl z.2)⟩ = Polynomial.C (residue S z)) ∧
      θ ⟨(y : K) / x, Subring.subset_closure (Or.inr rfl)⟩ = Polynomial.X ∧
      Function.Surjective θ ∧
      RingHom.ker θ = Ideal.span {(⟨x, Subring.subset_closure (Or.inl x.2)⟩ :
        Subring.closure ((S : Set K) ∪ {(y : K) / x}))} := by
  set S1 := Subring.closure ((S : Set K) ∪ {(y : K) / x}) with hS1
  let φ' : S[X] →+* S1 := (phi S x y).codRestrict S1 (phi_mem_closure S x y)
  have hφ'val : ∀ f, ((φ' f : S1) : K) = phi S x y f := fun f => rfl
  have hφ'surj : Function.Surjective φ' := by
    rintro ⟨z, hz⟩
    obtain ⟨f, hf⟩ := exists_phi_eq S x y hz
    exact ⟨f, Subtype.ext hf⟩
  have hφ'C : ∀ a : S, φ' (Polynomial.C a) = ⟨a, Subring.subset_closure (Or.inl a.2)⟩ :=
    fun a => Subtype.ext (by rw [hφ'val, phi_C])
  have hφ'X : φ' Polynomial.X = ⟨(y : K) / x, Subring.subset_closure (Or.inr rfl)⟩ :=
    Subtype.ext (by rw [hφ'val, phi_X])
  have hkerφ' : RingHom.ker φ' = Ideal.span {Polynomial.C x * Polynomial.X - Polynomial.C y} := by
    apply le_antisymm
    · intro f hf
      have : phi S x y f = 0 := by
        have := congrArg Subtype.val (RingHom.mem_ker.mp hf)
        simpa [hφ'val] using this
      exact mem_span_gen_of_phi_eq_zero S x y hx hrel f.natDegree f le_rfl this
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      exact Subtype.ext (by rw [hφ'val]; exact phi_gen S x y hx)
  let ψ : S[X] →+* (ResidueField S)[X] := Polynomial.mapRingHom (residue S)
  have hψsurj : Function.Surjective ψ := Polynomial.map_surjective _ (residue_surjective)
  have hxm : x ∈ maximalIdeal S := by rw [hspan]; exact Ideal.subset_span (by simp)
  have hym : y ∈ maximalIdeal S := by rw [hspan]; exact Ideal.subset_span (by simp)
  have hgen : Polynomial.C x * Polynomial.X - Polynomial.C y ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker]
    have h1 : residue S x = 0 := (residue_eq_zero_iff x).mpr hxm
    have h2 : residue S y = 0 := (residue_eq_zero_iff y).mpr hym
    simp [ψ, h1, h2]
  have hle : RingHom.ker φ' ≤ RingHom.ker ψ := by
    rw [hkerφ', Ideal.span_le, Set.singleton_subset_iff]
    exact hgen
  obtain ⟨θ, hθ⟩ : ∃ θ : S1 →+* (ResidueField S)[X], θ.comp φ' = ψ := by
    refine ⟨RingHom.liftOfSurjective φ' hφ'surj ⟨ψ, hle⟩, ?_⟩
    refine RingHom.ext fun f => ?_
    exact RingHom.liftOfSurjective_comp_apply φ' hφ'surj ⟨ψ, hle⟩ f
  have hθf : ∀ f, θ (φ' f) = ψ f := fun f => RingHom.congr_fun hθ f
  have hres : ∀ a : S, ψ (Polynomial.C a) = Polynomial.C (residue S a) := fun a => by simp [ψ]
  have hx0 : residue S x = 0 := (residue_eq_zero_iff x).mpr hxm
  refine ⟨θ, fun z => ?_, ?_, ?_, ?_⟩
  · rw [← hφ'C z, hθf, hres]
  · rw [← hφ'X, hθf]; simp [ψ]
  · intro p
    obtain ⟨f, hf⟩ := hψsurj p
    exact ⟨φ' f, by rw [hθf, hf]⟩
  · apply le_antisymm
    · intro s hs
      obtain ⟨f, rfl⟩ := hφ'surj s
      rw [RingHom.mem_ker, hθf] at hs
      have hf : f ∈ RingHom.ker ψ := hs
      have h1 : RingHom.ker ψ ≤ Ideal.span {Polynomial.C x,
          Polynomial.C x * Polynomial.X - Polynomial.C y} := by
        rw [show ψ = Polynomial.mapRingHom (residue S) from rfl, Polynomial.ker_mapRingHom,
          IsLocalRing.ker_residue, hspan, Ideal.map_span, Ideal.span_le]
        rintro w ⟨v, (hv | hv), rfl⟩
        · rw [hv]; exact Ideal.subset_span (by simp)
        · have : Polynomial.C y = Polynomial.C x * Polynomial.X -
              (Polynomial.C x * Polynomial.X - Polynomial.C y) := by ring
          rw [SetLike.mem_coe, hv, this]
          exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
            (Ideal.subset_span (by simp))
      have h2 : Ideal.span {Polynomial.C x, Polynomial.C x * Polynomial.X - Polynomial.C y} ≤
          Ideal.comap φ' (Ideal.span {(⟨x, Subring.subset_closure (Or.inl x.2)⟩ : S1)}) := by
        rw [Ideal.span_le]
        rintro w (rfl | rfl)
        · rw [SetLike.mem_coe, Ideal.mem_comap, hφ'C]; exact Ideal.mem_span_singleton_self _
        · rw [SetLike.mem_coe, Ideal.mem_comap]
          have : φ' (Polynomial.C x * Polynomial.X - Polynomial.C y) = 0 :=
            RingHom.mem_ker.mp (hkerφ' ▸ Ideal.mem_span_singleton_self _)
          rw [this]; exact Ideal.zero_mem _
      exact h2 (h1 hf)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, ← hφ'C,
        hθf, hres, hx0]
      simp

end A1

open IsLocalRing

variable {K : Type v} [Field K]

theorem quadTransform_A1 (S : Subring K) [IsLocalRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 2) (x y : S) (hx : (x : K) ≠ 0)
    (hspan : maximalIdeal S = Ideal.span {x, y}) :
    ∃ (hx1 : (x : K) ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x}))
      (hy1 : (y : K) / x ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x}))
      (hS1 : ∀ z : S, (z : K) ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x})),
      Ideal.IsPrime (Ideal.span {(⟨x, hx1⟩ : Subring.closure ((S : Set K) ∪ {(y : K) / x}))}) ∧
      ∃ e : (Subring.closure ((S : Set K) ∪ {(y : K) / x}) ⧸
            Ideal.span {(⟨x, hx1⟩ : Subring.closure ((S : Set K) ∪ {(y : K) / x}))}) ≃+*
          Polynomial (ResidueField S),
        (∀ z : S, e (Ideal.Quotient.mk _ ⟨z, hS1 z⟩) = Polynomial.C (residue S z)) ∧
        e (Ideal.Quotient.mk _ ⟨(y : K) / x, hy1⟩) = Polynomial.X := by
  haveI : UniqueFactorizationMonoid S := IsRegularLocalRing.uniqueFactorizationMonoid S
  have hrel := A1.isRelPrime_of_span S hdim x y hspan
  obtain ⟨θ, hθS, hθy, hθsurj, hθker⟩ := A1.exists_theta S x y hx hrel hspan
  refine ⟨Subring.subset_closure (Or.inl x.2), Subring.subset_closure (Or.inr rfl),
    fun z => Subring.subset_closure (Or.inl z.2), ?_, ?_⟩
  · rw [← hθker]
    exact RingHom.ker_isPrime θ
  · let e := (Ideal.quotEquivOfEq hθker.symm).trans (RingHom.quotientKerEquivOfSurjective hθsurj)
    refine ⟨e, fun z => ?_, ?_⟩
    · simpa [e] using hθS z
    · simpa [e] using hθy

end KLOS.Abh

end

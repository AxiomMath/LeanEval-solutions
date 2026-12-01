module

public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The auxiliary prime `ℓ` and transported characters (BLUEPRINT-CS.md, node K0)

For a prime `p` we choose a prime `ℓ > p` with `ℓ ≡ 1 [MOD p - 1]`. Then `ℚ_[ℓ]` contains all
`(p-1)`-th roots of unity (Hensel), there is a field embedding `ι : ℚ_[ℓ] →+* ℂ`, and every
multiplicative character of a finite field `K` with values in `ℂ` and `|K| - 1 ∣ ℓ - 1` has a unique
lift to a character with values in `ℚ_[ℓ]`.
-/

@[expose] public section

open Polynomial

namespace DirichletWeylBound.CharSum

/-- An auxiliary prime `ℓ > p` with `ℓ ≡ 1 mod (p - 1)`. -/
theorem exists_aux_prime (p : ℕ) (hp : 2 ≤ p) : ∃ ℓ, ℓ.Prime ∧ p < ℓ ∧ ℓ ≡ 1 [MOD p - 1] :=
  Nat.exists_prime_gt_modEq_one p (by omega)

section Roots

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Hensel lifting of roots of unity: if `n ∣ ℓ - 1` then `ℤ_[ℓ]` contains a primitive `n`-th
root of unity. -/
theorem PadicInt.exists_isPrimitiveRoot {n : ℕ} (hn : n ∣ ℓ - 1) :
    ∃ z : ℤ_[ℓ], IsPrimitiveRoot z n := by
  have hℓ : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := zero_dvd_iff.mp hn
    omega
  have hnℓ : n < ℓ := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hn) (by omega)
  -- a primitive `n`-th root in `ZMod ℓ`
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hcard : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have hog : orderOf g = ℓ - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  obtain ⟨k, hk⟩ := hn
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have hor : orderOf (g ^ k) = n := by
    rw [orderOf_pow_of_dvd hk0 (by rw [hog, hk]; exact dvd_mul_left k n), hog, hk]
    simp [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]
  set r : ZMod ℓ := ((g ^ k : (ZMod ℓ)ˣ) : ZMod ℓ) with hr
  have hrprim : IsPrimitiveRoot r n := by
    have := IsPrimitiveRoot.orderOf (g ^ k)
    rw [hor] at this
    exact (IsPrimitiveRoot.coe_units_iff).mpr this
  have hr0 : r ≠ 0 := hrprim.ne_zero hn0
  have hnZ : (n : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  -- Hensel
  let π : ℤ_[ℓ] →+* ZMod ℓ := PadicInt.toZMod
  have hker : ∀ x : ℤ_[ℓ], π x = 0 → ‖x‖ < 1 := by
    intro x hx
    have : x ∈ RingHom.ker π := hx
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this
    exact PadicInt.not_isUnit_iff.mp this
  have hunit : ∀ x : ℤ_[ℓ], π x ≠ 0 → ‖x‖ = 1 := by
    intro x hx
    refine PadicInt.isUnit_iff.mp ?_
    by_contra h
    apply hx
    have : x ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := h
    rw [← PadicInt.ker_toZMod] at this
    exact this
  set a : ℤ_[ℓ] := ((r.val : ℕ) : ℤ_[ℓ])
  have hπa : π a = r := by simp [a, π]
  let F : Polynomial ℤ_[ℓ] := X ^ n - 1
  have hF : F.aeval a = a ^ n - 1 := by simp [F]
  have hF' : F.derivative.aeval a = (n : ℤ_[ℓ]) * a ^ (n - 1) := by
    simp [F, Polynomial.derivative_X_pow]
  have h1 : ‖F.derivative.aeval a‖ = 1 := by
    apply hunit
    rw [hF', map_mul, map_pow, hπa, map_natCast]
    exact mul_ne_zero hnZ (pow_ne_zero _ hr0)
  have h2 : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [h1, hF, one_pow]
    apply hker
    rw [map_sub, map_pow, hπa, hrprim.pow_eq_one, map_one, sub_self]
  obtain ⟨z, hz, hza, -, -⟩ := hensels_lemma h2
  have hπz : π z = r := by
    have : ‖z - a‖ < 1 := h1 ▸ hza
    have h3 : z - a ∈ RingHom.ker π := by
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PadicInt.not_isUnit_iff]
      exact this
    rw [RingHom.mem_ker, map_sub, hπa, sub_eq_zero] at h3
    exact h3
  have hzn : z ^ n = 1 := by simpa [F, sub_eq_zero] using hz
  refine ⟨z, ?_⟩
  refine ⟨hzn, fun l hl => hrprim.dvd_of_pow_eq_one l ?_⟩
  rw [← hπz, ← map_pow, hl, map_one]

/-- If `n ∣ ℓ - 1` then `ℚ_[ℓ]` contains a primitive `n`-th root of unity. -/
theorem exists_isPrimitiveRoot_padic {n : ℕ} (hn : n ∣ ℓ - 1) :
    ∃ ζ : ℚ_[ℓ], IsPrimitiveRoot ζ n := by
  obtain ⟨z, hz⟩ := PadicInt.exists_isPrimitiveRoot hn
  exact ⟨(z : ℚ_[ℓ]), hz.map_of_injective (f := (PadicInt.Coe.ringHom : ℤ_[ℓ] →+* ℚ_[ℓ]))
    Subtype.val_injective⟩

/-- `ℚ_[ℓ]` has enough `n`-th roots of unity when `n ∣ ℓ - 1`. -/
theorem hasEnoughRootsOfUnity_padic {n : ℕ} [NeZero n] (hn : n ∣ ℓ - 1) :
    HasEnoughRootsOfUnity ℚ_[ℓ] n :=
  ⟨exists_isPrimitiveRoot_padic hn, rootsOfUnity.isCyclic _ _⟩

end Roots

section Embedding

open Cardinal

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem cardinalMk_padic_le : #ℚ_[ℓ] ≤ 𝔠 := by
  have hsurj : Function.Surjective (Padic.mk : PadicSeq ℓ → ℚ_[ℓ]) := Quotient.mk'_surjective
  refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
  have : #(PadicSeq ℓ) ≤ #(ℕ → ℚ) :=
    Cardinal.mk_le_of_injective (f := fun f : PadicSeq ℓ => (f : ℕ → ℚ)) Subtype.val_injective
  refine this.trans ?_
  simp [Cardinal.power_def]

/-- There is a field embedding `ℚ_[ℓ] →+* ℂ` (non-constructive: both fields have an algebraic
closure of cardinality `𝔠` and characteristic zero). -/
theorem nonempty_padic_ringHom_complex : Nonempty (ℚ_[ℓ] →+* ℂ) := by
  let L := AlgebraicClosure ℚ_[ℓ]
  have h1 : 𝔠 ≤ #ℚ_[ℓ] := continuum_le_cardinal_of_nontriviallyNormedField _
  have h2 : #L ≤ 𝔠 := by
    have := Algebraic.cardinalMk_le_max ℚ_[ℓ] L
    have e : #{ x : L // IsAlgebraic ℚ_[ℓ] x } = #L :=
      Cardinal.mk_congr (Equiv.subtypeUnivEquiv (fun x => Algebra.IsAlgebraic.isAlgebraic x))
    rw [e] at this
    refine this.trans ?_
    rw [max_eq_left (aleph0_le_continuum.trans h1)]
    exact cardinalMk_padic_le ℓ
  have h3 : 𝔠 ≤ #L := h1.trans (Cardinal.mk_le_of_injective (algebraMap ℚ_[ℓ] L).injective)
  have h4 : #L = #ℂ := by rw [Cardinal.mk_complex]; exact le_antisymm h2 h3
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ)
    (aleph0_lt_continuum.trans_le h3) (Cardinal.eq.mp h4)
  exact ⟨(e : L →+* ℂ).comp (algebraMap ℚ_[ℓ] L)⟩

end Embedding

section Transport

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)

/-- Every `n`-th root of unity of `ℂ` (`n ∣ ℓ - 1`, `n ≠ 0`) comes from `ℚ_[ℓ]` along any
embedding `ι`: the map `μ_n(ℚ_[ℓ]) → μ_n(ℂ)` is bijective. -/
theorem mem_range_of_pow_eq_one {n : ℕ} (hn0 : n ≠ 0) (hn : n ∣ ℓ - 1) {w : ℂ} (hw : w ^ n = 1) :
    w ∈ Set.range ι := by
  haveI : NeZero n := ⟨hn0⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padic hn
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one hw
  exact ⟨ζ ^ i, by simp⟩

variable {K : Type*} [Field K] [Fintype K]

theorem MulChar.apply_mem_range (hK : Fintype.card K - 1 ∣ ℓ - 1) (χ : MulChar K ℂ) (x : K) :
    χ x ∈ Set.range ι := by
  by_cases hx : x = 0
  · subst hx
    rw [MulChar.map_zero]
    exact ⟨0, map_zero ι⟩
  · refine mem_range_of_pow_eq_one ι (by have := Fintype.one_lt_card (α := K); omega) hK ?_
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one x hx, map_one]

/-- The unique lift of a `ℂ`-valued multiplicative character of a finite field `K` with
`|K| - 1 ∣ ℓ - 1` to a `ℚ_[ℓ]`-valued character, along an embedding `ι : ℚ_[ℓ] →+* ℂ`. -/
noncomputable def MulChar.adicLift (hK : Fintype.card K - 1 ∣ ℓ - 1) (χ : MulChar K ℂ) :
    MulChar K ℚ_[ℓ] where
  toFun x := Function.invFun ι (χ x)
  map_one' := by
    rw [MulChar.map_one, ← map_one ι]
    exact Function.leftInverse_invFun ι.injective 1
  map_mul' x y := by
    obtain ⟨a, ha⟩ := MulChar.apply_mem_range ι hK χ x
    obtain ⟨b, hb⟩ := MulChar.apply_mem_range ι hK χ y
    rw [map_mul, ← ha, ← hb, ← map_mul, Function.leftInverse_invFun ι.injective,
      Function.leftInverse_invFun ι.injective, Function.leftInverse_invFun ι.injective]
  map_nonunit' x hx := by
    rw [χ.map_nonunit hx, ← map_zero ι]
    exact Function.leftInverse_invFun ι.injective 0

theorem MulChar.ι_adicLift (hK : Fintype.card K - 1 ∣ ℓ - 1) (χ : MulChar K ℂ) (x : K) :
    ι (MulChar.adicLift ι hK χ x) = χ x := by
  obtain ⟨a, ha⟩ := MulChar.apply_mem_range ι hK χ x
  change ι (Function.invFun ι (χ x)) = χ x
  rw [← ha, Function.leftInverse_invFun ι.injective]

/-- The lift is the unique character with `ι ∘ ψ = χ`. -/
theorem MulChar.adicLift_unique (hK : Fintype.card K - 1 ∣ ℓ - 1) (χ : MulChar K ℂ)
    (ψ : MulChar K ℚ_[ℓ]) (h : ∀ x, ι (ψ x) = χ x) : ψ = MulChar.adicLift ι hK χ := by
  ext x
  exact ι.injective ((h x).trans (MulChar.ι_adicLift ι hK χ x).symm)

theorem MulChar.adicLift_mul (hK : Fintype.card K - 1 ∣ ℓ - 1) (χ ψ : MulChar K ℂ) :
    MulChar.adicLift ι hK (χ * ψ) = MulChar.adicLift ι hK χ * MulChar.adicLift ι hK ψ :=
  (MulChar.adicLift_unique ι hK _ _ fun x => by
    simp [MulChar.coeToFun_mul, map_mul, MulChar.ι_adicLift]).symm

theorem MulChar.adicLift_one (hK : Fintype.card K - 1 ∣ ℓ - 1) :
    MulChar.adicLift ι hK (1 : MulChar K ℂ) = 1 :=
  (MulChar.adicLift_unique ι hK _ _ fun x => by
    by_cases hx : IsUnit x
    · rw [MulChar.one_apply hx, MulChar.one_apply hx, map_one]
    · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx, map_zero]).symm

end Transport

end DirichletWeylBound.CharSum

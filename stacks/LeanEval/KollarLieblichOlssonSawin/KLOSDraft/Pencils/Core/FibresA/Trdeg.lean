module

public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Fields of transcendence degree one

For a field `E` of transcendence degree one over `k`, every element is algebraic over `k[a]` for a
transcendental `a`; hence a subring of `E` which is integrally closed in `E` and in which all
nonzero polynomials in `a` are units is all of `E`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Pencils

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

theorem isAlgebraic_adjoin_of_trdeg_eq_one (hE : Algebra.trdeg k E = 1) {a : E}
    (ha : Transcendental k a) (z : E) : IsAlgebraic (Algebra.adjoin k {a}) z := by
  by_contra h
  have hx : AlgebraicIndependent k (fun _ : Unit => a) :=
    algebraicIndependent_unique_type_iff.2 ha
  have hr : Set.range (fun _ : Unit => a) = {a} := Set.range_const
  have h2 := (hx.option_iff_transcendental z).2 (by rw [hr]; exact h)
  have := h2.lift_cardinalMk_le_trdeg
  rw [hE] at this
  simp at this

/-- `S` as a `k`-subalgebra. -/
def subringToSubalgebra (S : Subring E) (hk : ∀ c : k, algebraMap k E c ∈ S) : Subalgebra k E :=
  { S with algebraMap_mem' := hk }

theorem adjoin_le_subring {S : Subring E} (hk : ∀ c : k, algebraMap k E c ∈ S) {a : E}
    (haS : a ∈ S) (x : E) (hx : x ∈ Algebra.adjoin k {a}) : x ∈ S :=
  (Algebra.adjoin_le (S := subringToSubalgebra S hk) (Set.singleton_subset_iff.2 haS)) hx

theorem mem_of_units {S : Subring E} (hE : Algebra.trdeg k E = 1)
    (hk : ∀ c : k, algebraMap k E c ∈ S) (hint : ∀ z : E, IsIntegral S z → z ∈ S)
    {a : E} (haS : a ∈ S) (ha : Transcendental k a)
    (hunit : ∀ g : k[X], g ≠ 0 → ∃ u ∈ S, aeval a g * u = 1) (z : E) : z ∈ S := by
  obtain ⟨P, hP0, hPz⟩ := isAlgebraic_adjoin_of_trdeg_eq_one hE ha z
  set A := Algebra.adjoin k {a} with hA
  let ι : A →+* S := (A.val : A →+* E).codRestrict S
    (fun x => adjoin_le_subring hk haS x x.2)
  have hι : ∀ x : A, ((ι x : S) : E) = x := fun x => rfl
  have hP' : aeval z (P.map ι) = 0 := by
    rw [aeval_def, eval₂_map]
    have : (algebraMap S E).comp ι = algebraMap A E := by ext x; rfl
    rw [this]; simpa [aeval_def] using hPz
  have hlc : (P.map ι).leadingCoeff = ι P.leadingCoeff := by
    rw [leadingCoeff_map_of_injective]
    intro x y h; exact Subtype.ext (by have := congrArg (fun w : S => (w : E)) h; exact this)
  have hint' := isIntegral_leadingCoeff_smul (P.map ι) z hP'
  rw [hlc] at hint'
  have hmem := hint _ hint'
  -- the leading coefficient is `aeval a g` for some `g ≠ 0`
  have hℓ0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  obtain ⟨g, hg⟩ : ∃ g : k[X], aeval a g = (P.leadingCoeff : E) := by
    have : (P.leadingCoeff : E) ∈ Algebra.adjoin k {a} := P.leadingCoeff.2
    exact (AlgHom.mem_range _).1
      ((SetLike.ext_iff.1 (Algebra.adjoin_singleton_eq_range_aeval k a) _).1 this)
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hℓ0
    apply Subtype.ext
    simpa using hg.symm
  obtain ⟨u, huS, hu⟩ := hunit g hg0
  rw [hg] at hu
  have : z = (ι P.leadingCoeff • z : E) * u := by
    rw [Subring.smul_def]
    show z = ((P.leadingCoeff : E) * z) * u
    calc z = z * ((P.leadingCoeff : E) * u) := by rw [hu, mul_one]
      _ = _ := by ring
  rw [this]
  exact S.mul_mem hmem huS

theorem isIntegral_subring_of_adjoin {S : Subring E} (hk : ∀ c : k, algebraMap k E c ∈ S)
    {a : E} (haS : a ∈ S) {w : E} (hw : IsIntegral (Algebra.adjoin k {a}) w) : IsIntegral S w := by
  set A := Algebra.adjoin k {a} with hA
  let ι : A →+* S := (A.val : A →+* E).codRestrict S
    (fun x => adjoin_le_subring hk haS x x.2)
  obtain ⟨p, hpm, hp⟩ := hw
  refine ⟨p.map ι, hpm.map ι, ?_⟩
  rw [eval₂_map]
  have : (algebraMap S E).comp ι = algebraMap A E := by ext x; rfl
  rw [this]; exact hp

theorem isUnit_mk_iff {F : Type*} [Field F] (R : Subring F) (x : F) (hx : x ∈ R) :
    IsUnit (⟨x, hx⟩ : R) ↔ x ≠ 0 ∧ x⁻¹ ∈ R := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h.exists_right_inv
    have h1 : x * (u : F) = 1 := by simpa using congrArg Subtype.val hu
    have hx0 : x ≠ 0 := by rintro rfl; simp at h1
    refine ⟨hx0, ?_⟩
    have : x⁻¹ = (u : F) := inv_eq_of_mul_eq_one_right h1
    rw [this]; exact u.2
  · rintro ⟨hx0, hinv⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hinv⟩, Subtype.ext ?_⟩
    simp [hx0]

theorem isUnit_comap {F L : Type*} [Field F] [Field L] (f : L →+* F) (R : Subring F) (y : L)
    (hy : f y ∈ R) (h : IsUnit (⟨f y, hy⟩ : R)) : IsUnit (⟨y, hy⟩ : R.comap f) := by
  obtain ⟨h0, h1⟩ := (isUnit_mk_iff R _ hy).1 h
  refine (isUnit_mk_iff (R.comap f) y hy).2 ⟨?_, ?_⟩
  · rintro rfl; simp at h0
  · show f y⁻¹ ∈ R
    rw [map_inv₀]; exact h1

instance isLocalRing_comap {F L : Type*} [Field F] [Field L] (f : L →+* F) (R : Subring F)
    [IsLocalRing R] : IsLocalRing (R.comap f) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  have hx : f x.1 ∈ R := x.2
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨_, hx⟩ : R) with h | h
  · exact Or.inl (isUnit_comap f R x.1 hx h)
  · right
    have hx1 : f (1 - x.1) ∈ R := by rw [map_sub, map_one]; exact R.sub_mem R.one_mem hx
    have := isUnit_comap f R (1 - x.1) hx1 (by
      convert h using 1
      exact Subtype.ext (by simp))
    convert this using 1

end KLOS.Pencils

end

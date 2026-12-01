module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Local

set_option maxSynthPendingDepth 3

/-!
# Classification of local integrally closed subrings of a trdeg-one field

`E` a field of transcendence degree one over `k` (char 0), `V ≠ E` a valuation subring containing
`k`, `R ⊆ V` a local subring containing `k`, integrally closed in `E`. Then either `R = V` or
every element of `R` is algebraic over `k`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Pencils

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

theorem ValuationSubring.mem_of_isIntegral' (V : ValuationSubring E) {z : E}
    (hz : IsIntegral V.toSubring z) : z ∈ V := by
  have : IsIntegrallyClosed V := inferInstance
  haveI : IsFractionRing V E := inferInstance
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := E)).1 hz
  exact y.2

theorem ValuationSubring.mul_mem_nonunits' (V : ValuationSubring E) {x y : E} (hx : x ∈ V)
    (hy : y ∈ V.nonunits) : x * y ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  have := (V.valuation_le_one_iff x).2 hx
  calc V.valuation x * V.valuation y ≤ 1 * V.valuation y := by gcongr
    _ < 1 := by simpa using hy

/-- Residue field of a vertical valuation ring is algebraic. -/
theorem exists_poly_mem_nonunits (hE : Algebra.trdeg k E = 1) (V : ValuationSubring E)
    (hV : V ≠ ⊤) (hkV : ∀ c : k, algebraMap k E c ∈ V) {u : E} (hu : u ∈ V) :
    ∃ g : k[X], g ≠ 0 ∧ aeval u g ∈ V.nonunits := by
  by_contra h
  push Not at h
  have hmem : ∀ g : k[X], aeval u g ∈ V := fun g =>
    adjoin_le_subring (S := V.toSubring) hkV hu _ (by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨g, rfl⟩)
  have hunit : ∀ g : k[X], g ≠ 0 → ∃ w ∈ V.toSubring, aeval u g * w = 1 := by
    intro g hg
    have h1 := h g hg
    rw [ValuationSubring.mem_nonunits_iff_or] at h1
    push Not at h1
    exact ⟨(aeval u g)⁻¹, h1.2, mul_inv_cancel₀ h1.1⟩
  have hu_tr : Transcendental k u := by
    intro hal
    obtain ⟨g, hg0, hg⟩ := hal
    have := h g hg0
    rw [hg] at this
    exact this V.nonunits.zero_mem
  have hall := mem_of_units (S := V.toSubring) hE hkV
    (fun z hz => ValuationSubring.mem_of_isIntegral' V hz) hu hu_tr hunit
  apply hV
  rw [eq_top_iff]
  intro z _
  exact hall z

/-- Domination: a local subring `R ⊆ V` has its nonunits inside the nonunits of `V`. -/
theorem nonunit_mem_nonunits (hE : Algebra.trdeg k E = 1) (V : ValuationSubring E)
    (hV : V ≠ ⊤) (hkV : ∀ c : k, algebraMap k E c ∈ V) (R : Subring E) [IsLocalRing R]
    (hk : ∀ c : k, algebraMap k E c ∈ R) (hRV : R ≤ V.toSubring) {r : E} (hr : r ∈ R)
    (hnu : ¬ IsUnit (⟨r, hr⟩ : R)) : r ∈ V.nonunits := by
  by_contra hrn
  have hrV : r ∈ V := hRV hr
  have hr0 : r ≠ 0 := by
    rintro rfl; exact hrn V.nonunits.zero_mem
  have hrinv : r⁻¹ ∈ V := by
    rw [ValuationSubring.mem_nonunits_iff_or] at hrn
    push Not at hrn
    exact hrn.2
  -- a polynomial of minimal degree with `aeval r g ∈ nonunits`
  have hex : ∃ n : ℕ, ∃ g : k[X], g ≠ 0 ∧ g.natDegree = n ∧ aeval r g ∈ V.nonunits := by
    obtain ⟨g, hg0, hg⟩ := exists_poly_mem_nonunits hE V hV hkV hrV
    exact ⟨_, g, hg0, rfl, hg⟩
  classical
  obtain ⟨g, hg0, hgn, hg⟩ := Nat.find_spec hex
  have hmin : ∀ g' : k[X], g' ≠ 0 → g'.natDegree < Nat.find hex → aeval r g' ∉ V.nonunits :=
    fun g' hg' hlt h' => Nat.find_min hex hlt ⟨g', hg', rfl, h'⟩
  have hc0 : g.coeff 0 ≠ 0 := by
    intro hc
    have hdec : X * divX g = g := by
      have := X_mul_divX_add g
      rw [hc] at this; simpa using this
    have hg1 : divX g ≠ 0 := by
      intro h0; rw [h0] at hdec; simp at hdec; exact hg0 hdec.symm
    have hlt : (divX g).natDegree < Nat.find hex := by
      rw [← hgn, natDegree_divX_eq_natDegree_tsub_one]
      have : g.natDegree ≠ 0 := by
        intro h0
        rw [natDegree_eq_zero] at h0
        obtain ⟨c, rfl⟩ := h0
        simp at hc
        exact hg0 (by simp [hc])
      omega
    apply hmin _ hg1 hlt
    have h2 : aeval r g = r * aeval r (divX g) := by
      have := congrArg (aeval r) hdec
      simp only [map_mul, aeval_X] at this
      exact this.symm
    have : aeval r (divX g) = r⁻¹ * aeval r g := by
      rw [h2, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
    rw [this]
    exact ValuationSubring.mul_mem_nonunits' V hrinv hg
  -- decompose `g = C g₀ + X * divX g`
  have hdec : aeval r g = algebraMap k E (g.coeff 0) + r * aeval r (divX g) := by
    have := congrArg (aeval r) (X_mul_divX_add g)
    simp only [map_add, map_mul, aeval_X, aeval_C] at this
    rw [← this]; ring
  set g0 := algebraMap k E (g.coeff 0) with hg0def
  have hg0ne : g0 ≠ 0 := by
    simpa [hg0def] using hc0
  have hg0V : g0⁻¹ ∈ V := by
    have : g0⁻¹ = algebraMap k E (g.coeff 0)⁻¹ := by simp [hg0def]
    rw [this]; exact hkV _
  have hmemR : ∀ h : k[X], aeval r h ∈ R := fun h =>
    adjoin_le_subring hk hr _ (by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨h, rfl⟩)
  set c := g0⁻¹ * aeval r (divX g) with hcdef
  have hcR : c ∈ R := by
    refine R.mul_mem ?_ (hmemR _)
    have : g0⁻¹ = algebraMap k E (g.coeff 0)⁻¹ := by simp [hg0def]
    rw [this]; exact hk _
  -- `w = 1 + r c` lies in the nonunits of `V`
  have hw : 1 + r * c = g0⁻¹ * aeval r g := by
    rw [hdec, hcdef]; field_simp
  have hwn : 1 + r * c ∈ V.nonunits := by
    rw [hw]; exact ValuationSubring.mul_mem_nonunits' V hg0V hg
  -- but it is a unit of the local ring `R`
  have hwR : 1 + r * c ∈ R := R.add_mem R.one_mem (R.mul_mem hr hcR)
  have hunitw : IsUnit (⟨1 + r * c, hwR⟩ : R) := by
    have h1 : (⟨1 + r * c, hwR⟩ : R) = 1 - (-(⟨r, hr⟩ * ⟨c, hcR⟩) : R) := by
      apply Subtype.ext; simp
    rw [h1]
    apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
    rw [mem_nonunits_iff]
    intro hu
    apply hnu
    have : IsUnit (⟨r, hr⟩ * ⟨c, hcR⟩ : R) := by simpa using hu
    exact (isUnit_of_mul_isUnit_left this)
  obtain ⟨hw0, hw1⟩ := (isUnit_mk_iff R _ hwR).1 hunitw
  have := hRV hw1
  rw [ValuationSubring.mem_nonunits_iff_or] at hwn
  rcases hwn with h | h
  · exact hw0 h
  · exact h (by simpa using this)

/-- **Classification.** Either `R = V` or `R` consists of elements algebraic over `k`. -/
theorem eq_or_algebraic [CharZero k] (hE : Algebra.trdeg k E = 1) (V : ValuationSubring E)
    (hV : V ≠ ⊤) (hkV : ∀ c : k, algebraMap k E c ∈ V) (R : Subring E) [IsLocalRing R]
    (hk : ∀ c : k, algebraMap k E c ∈ R) (hint : ∀ z : E, IsIntegral R z → z ∈ R)
    (hRV : R ≤ V.toSubring) : R = V.toSubring ∨ ∀ r ∈ R, IsAlgebraic k r := by
  by_cases hex : ∃ a, ∃ haR : a ∈ R, a ≠ 0 ∧ ¬ IsUnit (⟨a, haR⟩ : R)
  · left
    obtain ⟨a, haR, ha0, hnu⟩ := hex
    have ha : Transcendental k a := by
      intro hal
      apply hnu
      refine (isUnit_mk_iff R a haR).2 ⟨ha0, ?_⟩
      exact adjoin_le_subring hk haR _ (hal.isIntegral.inv_mem_adjoin)
    have hVR := valuationRing_of_nonunit hE R hk hint haR ha hnu
    refine le_antisymm hRV fun z hz => ?_
    by_contra hzR
    have hz0 : z ≠ 0 := by rintro rfl; exact hzR R.zero_mem
    have hzinv : z⁻¹ ∈ R := (hVR z).resolve_left hzR
    have hnu' : ¬ IsUnit (⟨z⁻¹, hzinv⟩ : R) := by
      intro hu
      obtain ⟨-, h2⟩ := (isUnit_mk_iff R _ hzinv).1 hu
      rw [inv_inv] at h2
      exact hzR h2
    have := nonunit_mem_nonunits hE V hV hkV R hk hRV hzinv hnu'
    rw [ValuationSubring.inv_mem_nonunits_iff] at this
    rcases this with h | h
    · exact hz0 h
    · exact h hz
  · right
    push Not at hex
    intro r hr
    by_contra hal
    have hunit : ∀ g : k[X], g ≠ 0 → ∃ u ∈ R, aeval r g * u = 1 := by
      intro g hg
      have hgR : aeval r g ∈ R := adjoin_le_subring hk hr _ (by
        rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨g, rfl⟩)
      have hne : aeval r g ≠ 0 := fun h0 => hal ⟨g, hg, h0⟩
      have hu := hex _ hgR hne
      obtain ⟨-, h2⟩ := (isUnit_mk_iff R _ hgR).1 hu
      exact ⟨(aeval r g)⁻¹, h2, mul_inv_cancel₀ hne⟩
    have hall := mem_of_units hE hk hint hr hal hunit
    apply hV
    rw [eq_top_iff]
    intro z _
    exact hRV (hall z)

/-- A local integrally closed subring containing a transcendental element is all of `E` or a
valuation ring of `E`. -/
theorem top_or_valuationRing [CharZero k] (hE : Algebra.trdeg k E = 1) (R : Subring E)
    [IsLocalRing R] (hk : ∀ c : k, algebraMap k E c ∈ R) (hint : ∀ z : E, IsIntegral R z → z ∈ R)
    (htr : ∃ r ∈ R, Transcendental k r) : R = ⊤ ∨ ∀ z : E, z ∈ R ∨ z⁻¹ ∈ R := by
  obtain ⟨r, hr, hrt⟩ := htr
  by_cases hex : ∃ a, ∃ haR : a ∈ R, a ≠ 0 ∧ ¬ IsUnit (⟨a, haR⟩ : R)
  · right
    obtain ⟨a, haR, ha0, hnu⟩ := hex
    have ha : Transcendental k a := by
      intro hal
      apply hnu
      refine (isUnit_mk_iff R a haR).2 ⟨ha0, ?_⟩
      exact adjoin_le_subring hk haR _ (hal.isIntegral.inv_mem_adjoin)
    exact valuationRing_of_nonunit hE R hk hint haR ha hnu
  · left
    push Not at hex
    have hunit : ∀ g : k[X], g ≠ 0 → ∃ u ∈ R, aeval r g * u = 1 := by
      intro g hg
      have hgR : aeval r g ∈ R := adjoin_le_subring hk hr _ (by
        rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨g, rfl⟩)
      have hne : aeval r g ≠ 0 := fun h0 => hrt ⟨g, hg, h0⟩
      have hu := hex _ hgR hne
      obtain ⟨-, h2⟩ := (isUnit_mk_iff R _ hgR).1 hu
      exact ⟨(aeval r g)⁻¹, h2, mul_inv_cancel₀ hne⟩
    have hall := mem_of_units hE hk hint hr hrt hunit
    rw [eq_top_iff]
    intro z _
    exact hall z

end KLOS.Pencils

end

module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HorocycleFundamentalDomain
open UpperHalfPlane MeasureTheory Set HyperbolicQuotient
open scoped Pointwise MatrixGroups

/-- A complete half-open horocycle strip, including every positive height. -/
def strip (L : ℝ) : Set ℍ := {z | 0≤z.re ∧ z.re<L}

lemma measurable_strip (L : ℝ) : MeasurableSet (strip L) :=
  (isClosed_le continuous_const continuous_re).measurableSet.inter
    (isOpen_lt continuous_re continuous_const).measurableSet

variable {G : Type*} [Group G] [MulAction G ℍ]
  (σ : SL2) (L : ℝ) (hL : 0<L) (a : ℤ → G)
  (ha0 : a 0=1) (has : Function.Surjective a)
  (hact : ∀ (n : ℤ) (z : ℍ), a n • (σ • z) = σ • (((n:ℝ)*L) +ᵥ z))

include hL hact in
lemma covers (z : ℍ) : ∃ g : G, g • z ∈ σ • strip L := by
  let w : ℍ := σ⁻¹ • z
  let n : ℤ := -⌊w.re/L⌋
  have hw : ((n:ℝ)*L) +ᵥ w ∈ strip L := by
    have h1 := (le_div_iff₀ hL).mp (Int.floor_le (w.re/L))
    have h2 := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (w.re/L))
    change 0≤(n:ℝ)*L+w.re ∧ (n:ℝ)*L+w.re<L
    dsimp [n]
    push_cast
    constructor <;> nlinarith
  refine ⟨a n,?_⟩
  have hz : z=σ • w := by simp [w]
  rw [hz,hact]
  exact ⟨_,hw,rfl⟩

include hL ha0 has hact in
lemma eq_one (g : G) {z : ℍ} (hz : z ∈ σ • strip L)
    (hgz : g • z ∈ σ • strip L) : g=1 := by
  obtain ⟨n,rfl⟩ := has g
  obtain ⟨w,hw,rfl⟩ := hz
  obtain ⟨v,hv,he⟩ := hgz
  rw [hact] at he
  have hve : v=((n:ℝ)*L) +ᵥ w := MulAction.injective σ he
  subst v
  change 0≤w.re ∧ w.re<L at hw
  change 0≤(n:ℝ)*L+w.re ∧ (n:ℝ)*L+w.re<L at hv
  have hn1 : (n:ℝ)<1 := by nlinarith
  have hn2 : -1<(n:ℝ) := by nlinarith
  have hn : n=0 := by
    have h1 : n<1 := by exact_mod_cast hn1
    have h2 : -1<n := by exact_mod_cast hn2
    omega
  simpa only [hn] using ha0

variable [MeasurableConstSMul G ℍ] [SMulInvariantMeasure G ℍ volume]

include hL ha0 has hact in
/-- A genuine fundamental domain for an effective cyclic parabolic action, with the
period and cusp conjugation retained exactly. No truncation in height is used. -/
lemma fundamental : IsFundamentalDomain G (σ • strip L) volume := by
  have hm : MeasurableSet (σ • strip L) :=
    (measurable_strip L).const_smul (Matrix.SpecialLinearGroup.mapGL ℝ σ)
  apply IsFundamentalDomain.mk'' hm.nullMeasurableSet
  · exact Filter.Eventually.of_forall (covers σ L hL a hact)
  · intro g hg
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    rintro z ⟨w,hw,rfl⟩ hz
    exact hg (eq_one σ L hL a ha0 has hact g hw hz)
  · intro g
    exact (measurePreserving_smul g volume).quasiMeasurePreserving

end DirichletWeylBound.HorocycleFundamentalDomain

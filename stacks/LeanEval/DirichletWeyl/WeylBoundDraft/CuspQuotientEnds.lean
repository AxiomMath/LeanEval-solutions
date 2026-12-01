module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspEndDisjointness
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStabilizer
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCompactCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStripMeasure

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspQuotientEnds
open Matrix Matrix.SpecialLinearGroup CuspScaling CuspCompactCore CuspEndDisjointness
open CuspStabilizer KloostermanCosets CongruenceSubgroup RationalCuspAtlas HyperbolicQuotient
open MeasureTheory CuspStripMeasure
open scoped MatrixGroups Pointwise
variable {q : ℕ} [NeZero q]

def projection (q : ℕ) : UpperHalfPlane → Gamma0Quotient q := Quotient.mk _

def quotientEnds (q : ℕ) [NeZero q] (Y : ℝ) : Set (Gamma0Quotient q) :=
  projection q '' ends (q := q) Y

theorem ends_smul {Y : ℝ} (g : Gamma0 q) {z : UpperHalfPlane} (hz : z ∈ ends (q := q) Y) :
    mapGL ℝ g.val • z ∈ ends (q := q) Y := by
  obtain ⟨i,h,w,hw,rfl⟩ := hz
  refine ⟨i,g*h,w,hw,?_⟩
  change mapGL ℝ (g.val*h.val) • (scaling q (matrix i) • w) = _
  rw [map_mul,mul_smul]

theorem ends_open (Y : ℝ) : IsOpen (ends (q := q) Y) := by
  have he : ends (q := q) Y = ⋃ i : Orbits q, ⋃ g : Gamma0 q,
      (mapGL ℝ g.val * scaling q (matrix i)) • {w : UpperHalfPlane | Y < w.im} := by
    ext z
    simp only [ends,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_smul_set]
    constructor
    · rintro ⟨i,g,w,hw,he⟩
      exact ⟨i,g,w,hw,by simpa only [mul_smul] using he⟩
    · rintro ⟨i,g,w,hw,he⟩
      exact ⟨i,g,w,hw,by simpa only [mul_smul] using he⟩
  rw [he]
  apply isOpen_iUnion
  intro i
  apply isOpen_iUnion
  intro g
  exact (isOpen_lt continuous_const UpperHalfPlane.continuous_im).smul _

theorem preimage_quotientEnds (Y : ℝ) : projection q ⁻¹' quotientEnds q Y = ends (q := q) Y := by
  ext z
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨a,ha⟩ := Quotient.exact he.symm
    obtain ⟨g,rfl⟩ := gamma0Projection_surjective q a
    change mapGL ℝ g.val • w = z at ha
    rw [← ha]
    exact ends_smul g hw
  · intro hz
    exact ⟨z,hz,rfl⟩

theorem quotientEnds_open (Y : ℝ) : IsOpen (quotientEnds q Y) := by
  apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
  change IsOpen (projection q ⁻¹' quotientEnds q Y)
  rw [preimage_quotientEnds]
  exact ends_open Y

/-- The complement of all genuine normalized cusp ends is compact in the actual quotient topology. -/
theorem quotient_complement_compact {Y : ℝ} (hY : 0 ≤ Y) :
    IsCompact (quotientEnds q Y)ᶜ := by
  have hK : IsCompact (projection q '' coreCover q Y) :=
    (coreCover_compact Y).image continuous_quotient_mk'
  apply hK.of_isClosed_subset (quotientEnds_open Y).isClosed_compl
  intro x hx
  obtain ⟨z,rfl⟩ := Quotient.mk_surjective x
  have hz : z ∉ ends (q := q) Y := by
    intro hz
    exact hx ⟨z,hz,rfl⟩
  obtain ⟨g,hg⟩ := outside_ends_compact_cover hY z hz
  refine ⟨mapGL ℝ g.val • z,hg,?_⟩
  apply Quotient.sound
  exact ⟨gamma0Projection q g,rfl⟩

/-- Each quotient cusp point has a normalized half-open strip representative. -/
theorem quotientEnds_strip_range (Y : ℝ) : quotientEnds q Y =
    Set.range (fun x : (Orbits q) × (strip Y) => projection q (scaling q (matrix x.1) • x.2.val)) := by
  ext x
  constructor
  · rintro ⟨z,⟨i,g,w,hw,rfl⟩,rfl⟩
    let n : ℤ := -⌊w.re⌋
    let v : UpperHalfPlane := (n:ℝ) +ᵥ w
    have hv : v ∈ strip Y := by
      change 0 ≤ (n:ℝ) + w.re ∧ (n:ℝ) + w.re < 1 ∧ Y < v.im
      have hf := Int.floor_le w.re
      have hf' := Int.lt_floor_add_one w.re
      refine ⟨?_,?_,?_⟩
      · dsimp [n]
        push_cast
        linarith
      · dsimp [n]
        push_cast
        linarith
      · simpa [v] using hw
    refine ⟨⟨i,⟨v,hv⟩⟩,?_⟩
    have he1 : projection q (scaling q (matrix i) • v) = projection q (scaling q (matrix i) • w) := by
      apply Quotient.sound
      refine ⟨gamma0Projection q ((generator q (matrix i))^n),?_⟩
      change mapGL ℝ ((generator q (matrix i))^n).val • (scaling q (matrix i) • w) = _
      rw [← scaling_conjugates_zpow,mul_smul,mul_smul,inv_smul_smul,translation_smul]
    have he2 : projection q (mapGL ℝ g.val • (scaling q (matrix i) • w)) =
        projection q (scaling q (matrix i) • w) := by
      apply Quotient.sound
      exact ⟨gamma0Projection q g,rfl⟩
    exact he1.trans he2.symm
  · rintro ⟨⟨i,w⟩,rfl⟩
    refine ⟨scaling q (matrix i) • w.val,⟨i,1,w.val,w.property.2.2,?_⟩,rfl⟩
    simp

/-- The finite disjoint cusp charts and compact complement, in the original quotient. -/
theorem complete_disjoint_compact {Y : ℝ} (hY : 1 ≤ Y) :
    Function.Injective (fun x : (Orbits q) × (strip Y) =>
      projection q (scaling q (matrix x.1) • x.2.val)) ∧
    Set.range (fun x : (Orbits q) × (strip Y) =>
      projection q (scaling q (matrix x.1) • x.2.val)) = quotientEnds q Y ∧
    IsCompact (quotientEnds q Y)ᶜ ∧
    ∀ i : Orbits q, MeasurableSet (scaling q (matrix i) • strip Y) ∧
      volume (scaling q (matrix i) • CuspStripMeasure.boundary Y) = 0 ∧
      Measure.map (fun z : UpperHalfPlane => scaling q (matrix i) • z) (volume.restrict (strip Y)) =
        volume.restrict (scaling q (matrix i) • strip Y) :=
  ⟨quotient_strip_injective hY,(quotientEnds_strip_range Y).symm,
    quotient_complement_compact (le_trans zero_le_one hY),fun i =>
      ⟨scaled_strip_measurable (matrix i) Y,scaled_boundary_null (matrix i) Y,
        scaling_restrict (matrix i) Y⟩⟩

end DirichletWeylBound.CuspQuotientEnds

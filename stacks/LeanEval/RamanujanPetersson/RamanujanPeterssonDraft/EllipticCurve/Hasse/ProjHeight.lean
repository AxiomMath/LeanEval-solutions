module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Algebra.GCDMonoid.Finset

set_option maxSynthPendingDepth 3

/-!
# Projective height of vectors over `F(T)`

For `v : ι → F(T)` nonzero, `projHeight v` is the maximal degree of a primitive polynomial
vector proportional to `v`. (Hasse's theorem, Manin's proof: node H1, leaf file 1.)
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open Polynomial

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-- The maximal degree of the entries of a polynomial vector. -/
noncomputable def maxDeg (p : ι → F[X]) : ℕ := Finset.univ.sup fun i => (p i).natDegree

/-- `p` is a primitive (coprime entries) polynomial vector proportional to `v`. -/
def IsProjRep (v : ι → RatFunc F) (p : ι → F[X]) : Prop :=
  (∃ l : RatFunc F, l ≠ 0 ∧ ∀ i, v i = l * algebraMap F[X] (RatFunc F) (p i)) ∧
    ∀ g : F[X], (∀ i, g ∣ p i) → IsUnit g

/-- Clearing denominators. -/
theorem exists_clear_denom (v : ι → RatFunc F) :
    ∃ D : F[X], D ≠ 0 ∧ ∃ r : ι → F[X],
      ∀ i, algebraMap F[X] (RatFunc F) (r i) = v i * algebraMap F[X] (RatFunc F) D := by
  classical
  refine ⟨∏ i, (v i).denom, Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _,
    fun i => (v i).num * ∏ j ∈ Finset.univ.erase i, (v j).denom, fun i => ?_⟩
  have hd : algebraMap F[X] (RatFunc F) (v i).denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
  have h := RatFunc.num_div_denom (v i)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (v j).denom) (Finset.mem_univ i), map_mul,
    map_mul]
  rw [div_eq_iff hd] at h
  rw [h]; ring

/-- Every nonzero vector has a primitive polynomial representative. -/
theorem exists_isProjRep (v : ι → RatFunc F) (hv : v ≠ 0) : ∃ p, IsProjRep v p := by
  classical
  obtain ⟨D, hD, r, hr⟩ := exists_clear_denom v
  obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hD' : algebraMap F[X] (RatFunc F) D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have hri0 : r i0 ≠ 0 := by
    intro h
    have := hr i0
    rw [h, map_zero] at this
    exact mul_ne_zero hi0 hD' this.symm
  obtain ⟨p, hp, hg⟩ := Finset.extract_gcd r (s := Finset.univ) ⟨i0, Finset.mem_univ _⟩
  have hG : Finset.univ.gcd r ≠ 0 := by
    intro h
    exact hri0 (zero_dvd_iff.mp (h ▸ Finset.gcd_dvd (Finset.mem_univ i0)))
  refine ⟨p, ⟨⟨algebraMap F[X] (RatFunc F) (Finset.univ.gcd r) /
    algebraMap F[X] (RatFunc F) D, div_ne_zero (RatFunc.algebraMap_ne_zero hG) hD', fun i => ?_⟩,
    fun g hg' => ?_⟩⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hD', ← map_mul, ← hp i (Finset.mem_univ _), hr i]
  · exact isUnit_of_dvd_one (hg ▸ Finset.dvd_gcd fun i _ => hg' i)

/-- The primitive representative is unique up to a unit, so `maxDeg` is well defined. -/
theorem maxDeg_eq_of_isProjRep {v : ι → RatFunc F} {p p' : ι → F[X]} (hv : v ≠ 0)
    (h : IsProjRep v p) (h' : IsProjRep v p') : maxDeg p = maxDeg p' := by
  obtain ⟨⟨l, hl, hlp⟩, hprim⟩ := h
  obtain ⟨⟨l', hl', hlp'⟩, hprim'⟩ := h'
  set μ : RatFunc F := l / l' with hμ
  have hμ0 : μ ≠ 0 := div_ne_zero hl hl'
  have hrel : ∀ i, algebraMap F[X] (RatFunc F) (μ.denom * p' i) =
      algebraMap F[X] (RatFunc F) (μ.num * p i) := by
    intro i
    have h1 : algebraMap F[X] (RatFunc F) (p' i) * l' = l * algebraMap F[X] (RatFunc F) (p i) := by
      have := (hlp i).symm.trans (hlp' i)
      rw [mul_comm]
      exact this.symm
    have h2 := RatFunc.num_div_denom μ
    have hd : algebraMap F[X] (RatFunc F) μ.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    rw [div_eq_iff hd] at h2
    simp only [map_mul]
    rw [h2, hμ]
    field_simp
    linear_combination (algebraMap F[X] (RatFunc F) μ.denom) * h1
  have hrel' : ∀ i, μ.denom * p' i = μ.num * p i := fun i =>
    RatFunc.algebraMap_injective F (hrel i)
  have hcop := RatFunc.isCoprime_num_denom μ
  have hb : IsUnit μ.denom := hprim _ fun i => by
    have : μ.denom ∣ μ.num * p i := ⟨p' i, (hrel' i).symm⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  have ha : IsUnit μ.num := hprim' _ fun i => by
    have : μ.num ∣ μ.denom * p' i := ⟨p i, hrel' i⟩
    exact hcop.dvd_of_dvd_mul_left this
  have key : ∀ i, (p' i).natDegree = (p i).natDegree := by
    intro i
    obtain ⟨u, hu, hub⟩ := Polynomial.isUnit_iff.mp hb
    obtain ⟨w, hw, hwa⟩ := Polynomial.isUnit_iff.mp ha
    have e := congrArg Polynomial.natDegree (hrel' i)
    rw [← hub, ← hwa, Polynomial.natDegree_C_mul hu.ne_zero,
      Polynomial.natDegree_C_mul hw.ne_zero] at e
    exact e
  unfold maxDeg
  exact Finset.sup_congr rfl fun i _ => (key i).symm

/-- The projective height (`0` for the zero vector). -/
noncomputable def projHeight (v : ι → RatFunc F) : ℕ :=
  open Classical in if h : ∃ p, IsProjRep v p then maxDeg h.choose else 0

theorem projHeight_eq {v : ι → RatFunc F} {p : ι → F[X]} (hv : v ≠ 0) (h : IsProjRep v p) :
    projHeight v = maxDeg p := by
  have hex : ∃ p, IsProjRep v p := ⟨p, h⟩
  rw [projHeight, dif_pos hex]
  exact maxDeg_eq_of_isProjRep hv hex.choose_spec h

/-- Scaling by a nonzero rational function does not change the height. -/
theorem projHeight_smul (l : RatFunc F) (hl : l ≠ 0) (v : ι → RatFunc F) :
    projHeight (l • v) = projHeight v := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨p, ⟨⟨l0, hl0, hp⟩, hprim⟩⟩ := exists_isProjRep v hv
  have hlv : l • v ≠ 0 := by
    intro h
    apply hv
    funext i
    have := congrFun h i
    simpa [hl] using this
  rw [projHeight_eq hlv (p := p) ⟨⟨l * l0, mul_ne_zero hl hl0, fun i => by
    simp [hp i, mul_assoc]⟩, hprim⟩, projHeight_eq hv ⟨⟨l0, hl0, hp⟩, hprim⟩]

end RamanujanPetersson.Hasse

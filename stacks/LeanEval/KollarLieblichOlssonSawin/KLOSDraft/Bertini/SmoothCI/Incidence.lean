module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Smooth.Locus

set_option maxSynthPendingDepth 3

/-!
# The incidence algebra of a base point free system of linear forms

For a ring `B`, a finite index type `ι` with a labelling `π : ι → ρ` of the coordinates and elements
`b : ι → B`, the incidence algebra is `T = B[X_m : m ∈ ι] / (∑_{π m = i} b_m X_m : i ∈ ρ)`.
If for each `i` the elements `b_m` (`π m = i`) generate the unit ideal ("base point freeness"), then
`T` is smooth over `B` (it is the symmetric algebra of a finite projective module).
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Bertini.SmoothCI

open MvPolynomial

variable {B : Type u} [CommRing B] {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
  (π : ι → ρ) (b : ι → B)

/-- The linear form `∑_{π m = i} b_m X_m`. -/
def incForm (i : ρ) : MvPolynomial ι B :=
  ∑ m ∈ Finset.univ.filter (fun m => π m = i), C (b m) * X m

/-- The ideal of the incidence algebra. -/
def incIdeal : Ideal (MvPolynomial ι B) := Ideal.span (Set.range (incForm π b))

theorem incIdeal_fg : (incIdeal π b).FG :=
  ⟨(Set.finite_range (incForm π b)).toFinset, by simp [incIdeal]⟩

variable (B)

theorem formallySmooth_inc (ha : ∀ i : ρ, ∃ a : ι → B,
      ∑ m ∈ Finset.univ.filter (fun m => π m = i), a m * b m = 1) :
    Algebra.FormallySmooth B (MvPolynomial ι B ⧸ incIdeal π b) := by
  classical
  choose a ha using ha
  refine Algebra.FormallySmooth.of_comp_surjective fun {C} _ _ J hJ f => ?_
  -- lifts of the images of the coordinates
  obtain ⟨y', hy'⟩ : ∃ y' : ι → C, ∀ m, Ideal.Quotient.mk J (y' m) =
      f (Ideal.Quotient.mk (incIdeal π b) (X m)) := by
    choose y' hy' using fun m => Ideal.Quotient.mk_surjective
      (f (Ideal.Quotient.mk (incIdeal π b) (X m)))
    exact ⟨y', hy'⟩
  let f' : MvPolynomial ι B →ₐ[B] C ⧸ J := f.comp (Ideal.Quotient.mkₐ B (incIdeal π b))
  have hf' : f' = (Ideal.Quotient.mkₐ B J).comp (aeval y') := by
    refine MvPolynomial.algHom_ext fun m => ?_
    simp [f', hy']
  have hincForm : ∀ i, aeval y' (incForm π b i) = ∑ m ∈ Finset.univ.filter (fun m => π m = i),
      algebraMap B C (b m) * y' m := by
    intro i
    simp [incForm, map_sum]
  have he : ∀ i, aeval y' (incForm π b i) ∈ J := by
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : f' (incForm π b i) = 0 := by
      have : Ideal.Quotient.mkₐ B (incIdeal π b) (incForm π b i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
      simp only [f', AlgHom.comp_apply, this, map_zero]
    rw [hf'] at h1
    exact h1
  -- corrected lifts
  let y : ι → C := fun m => y' m - algebraMap B C (a (π m) m) * aeval y' (incForm π b (π m))
  have hy : ∀ i, aeval y (incForm π b i) = 0 := by
    intro i
    set E := aeval y' (incForm π b i) with hE
    have h1 : aeval y (incForm π b i) = ∑ m ∈ Finset.univ.filter (fun m => π m = i),
        algebraMap B C (b m) * (y' m - algebraMap B C (a i m) * E) := by
      simp only [incForm, map_sum, map_mul, aeval_C, aeval_X]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : π m = i := (Finset.mem_filter.mp hm).2
      subst hm'
      rfl
    rw [h1]
    have h2 : ∑ m ∈ Finset.univ.filter (fun m => π m = i),
        algebraMap B C (b m) * (y' m - algebraMap B C (a i m) * E) =
        E - algebraMap B C (∑ m ∈ Finset.univ.filter (fun m => π m = i), a i m * b m) * E := by
      rw [hincForm i] at hE
      simp only [map_sum, map_mul, Finset.sum_mul, hE, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [h2, ha i]
    simp
  have hker : ∀ p ∈ incIdeal π b, aeval y p = 0 := by
    have key : ∀ p ∈ Submodule.span (MvPolynomial ι B) (Set.range (incForm π b)),
        aeval y p = 0 := by
      intro p hp'
      induction hp' using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hy i
      | zero => exact map_zero _
      | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
      | smul c x _ hx => simp only [smul_eq_mul, map_mul, hx, mul_zero]
    intro p hp
    exact key p hp
  refine ⟨Ideal.Quotient.liftₐ (incIdeal π b) (aeval y) hker, ?_⟩
  refine Ideal.Quotient.algHom_ext B (MvPolynomial.algHom_ext fun m => ?_)
  have hmem : Ideal.Quotient.mk J (algebraMap B C (a (π m) m) *
      aeval y' (incForm π b (π m))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_left _ (he _))
  show Ideal.Quotient.mk J (aeval y (X m)) = f (Ideal.Quotient.mk (incIdeal π b) (X m))
  rw [aeval_X, ← hy' m]
  simp only [y, map_sub, hmem, sub_zero]


theorem exists_unit_combination
    (hb : ∀ q : PrimeSpectrum B, ∀ i : ρ, ∃ m, π m = i ∧ b m ∉ q.asIdeal) (i : ρ) :
    ∃ a : ι → B, ∑ m ∈ Finset.univ.filter (fun m => π m = i), a m * b m = 1 := by
  classical
  let v : {m // π m = i} → B := fun m => b m
  have htop : Ideal.span (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨m, hm, hbm⟩ := hb ⟨M, hM.isPrime⟩ i
    exact hbm (hle (Ideal.subset_span ⟨⟨m, hm⟩, rfl⟩))
  have h1 : (1 : B) ∈ Ideal.span (Set.range v) := htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  refine ⟨fun m => if h : π m = i then c ⟨m, h⟩ else 0, ?_⟩
  rw [← hc]
  rw [Finset.sum_subtype (Finset.univ.filter (fun m => π m = i)) (p := fun m => π m = i)
    (by simp) (fun m => (if h : π m = i then c ⟨m, h⟩ else 0) * b m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [v, m.2]

theorem sub_C_aeval_mem {y : ι → B} (g : MvPolynomial ι B) :
    g - C (aeval y g) ∈ Ideal.span (Set.range fun m => X m - C (y m)) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have := Ideal.add_mem _ hp hq
    convert this using 1
    simp only [map_add]; ring
  | mul_X p m hp =>
    have h2 : X m - C (y m) ∈ Ideal.span (Set.range fun m => X m - C (y m)) :=
      Ideal.subset_span ⟨m, rfl⟩
    have := Ideal.add_mem _ (Ideal.mul_mem_right (X m) _ hp) (Ideal.mul_mem_left _ (C (aeval y p)) h2)
    convert this using 1
    simp only [map_mul, aeval_X, mul_sub, sub_mul, C_mul]
    ring


/-- The incidence algebra `B[X_m] / (∑_{π m = i} b_m X_m)` (a type synonym, to keep instance
search cheap). -/
def IncAlg : Type u := MvPolynomial ι B ⧸ incIdeal π b

instance : CommRing (IncAlg B π b) := inferInstanceAs (CommRing (MvPolynomial ι B ⧸ incIdeal π b))

instance : Algebra B (IncAlg B π b) := inferInstanceAs (Algebra B (MvPolynomial ι B ⧸ incIdeal π b))

variable {B} {k : Type u} [CommRing k] [Algebra k B]

instance : Algebra k (IncAlg B π b) := inferInstanceAs (Algebra k (MvPolynomial ι B ⧸ incIdeal π b))

instance : IsScalarTower k B (IncAlg B π b) :=
  inferInstanceAs (IsScalarTower k B (MvPolynomial ι B ⧸ incIdeal π b))

instance : Algebra (MvPolynomial ι k) (IncAlg B π b) :=
  ((Ideal.Quotient.mk (incIdeal π b)).comp (MvPolynomial.map (algebraMap k B))).toAlgebra

instance : IsScalarTower k (MvPolynomial ι k) (IncAlg B π b) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    show algebraMap k (MvPolynomial ι B ⧸ incIdeal π b) x =
      (Ideal.Quotient.mk (incIdeal π b)) (MvPolynomial.map (algebraMap k B) (algebraMap k _ x))
    rw [show algebraMap k (MvPolynomial ι B ⧸ incIdeal π b) x =
      Ideal.Quotient.mk _ (algebraMap k (MvPolynomial ι B) x) from rfl, MvPolynomial.algebraMap_apply]
    simp

variable (B)

theorem smooth_inc (ha : ∀ i : ρ, ∃ a : ι → B,
      ∑ m ∈ Finset.univ.filter (fun m => π m = i), a m * b m = 1) [Algebra.Smooth k B] :
    Algebra.Smooth k (IncAlg B π b) := by
  haveI : Algebra.FinitePresentation B (IncAlg B π b) :=
    Algebra.FinitePresentation.quotient (A := MvPolynomial ι B) (incIdeal_fg π b)
  haveI : Algebra.Smooth B (IncAlg B π b) := ⟨formallySmooth_inc B π b ha, inferInstance⟩
  exact Algebra.Smooth.comp k B (IncAlg B π b)

end KLOS.Bertini.SmoothCI

end

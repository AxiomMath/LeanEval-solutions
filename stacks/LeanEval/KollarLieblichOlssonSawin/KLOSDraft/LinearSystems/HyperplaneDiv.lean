module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.HyperplaneProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic

set_option maxSynthPendingDepth 3

/-!
# Hypersurface sections of a projective variety as divisors

For a closed immersion `ι : X → Proj K[x₀..x_{n-1}]` of an integral scheme and a form `F` of degree
`m` not vanishing on `X`, `KLOS.formDiv ι F` is the divisor `y ↦ ord_y (F / x_i^m)` (for any `i` with
`x_i ∉ pt ι y`). It is effective with support `V₊(F) ∩ X`; and `KLOS.hypDiv` is `formDiv` of a
coordinate `x_j`, with `formDiv F m ~ m • hypDiv`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem ord_mul_unit {y : X} {a u : X.functionField} (hu : IsUnitAt y u) (hu0 : u ≠ 0) :
    X.ord (a * u) y = X.ord a y := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Scheme.ord_mul ha hu0, ord_eq_zero_of_isUnitAt hu, add_zero]

theorem ord_pow_hyp {y : X} {a : X.functionField} (ha : a ≠ 0) (m : ℕ) :
    X.ord (a ^ m) y = m * X.ord a y := by
  induction m with
  | zero => simp [ord_one]
  | succ k ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero k ha) ha, ih]; push_cast; ring

end

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {K : Type u} [Field K] {n : ℕ}
  (ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) K)) [IsClosedImmersion ι]

/-- A coordinate not vanishing at `y`. -/
def hypChart (y : X) : Fin n := Classical.choose (exists_X_notMem_pt ι y)

theorem hypChart_spec (y : X) : (MvPolynomial.X (hypChart ι y) : MvPolynomial (Fin n) K) ∉ pt ι y :=
  Classical.choose_spec (exists_X_notMem_pt ι y)

variable {ι}

theorem hX_pow (i : Fin n) (m : ℕ) :
    ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ m).IsHomogeneous m := by
  simpa using (MvPolynomial.isHomogeneous_X K i).pow m

theorem notMem_pt_generic {y : X} {F : MvPolynomial (Fin n) K} (h : F ∉ pt ι y) :
    F ∉ pt ι (genericPoint X) := fun hh => h (pt_generic_le ι y hh)

theorem pow_notMem_pt {y : X} {F : MvPolynomial (Fin n) K} (h : F ∉ pt ι y) (m : ℕ) :
    F ^ m ∉ pt ι y := fun hh => h (Ideal.IsPrime.mem_of_pow_mem inferInstance m hh)

theorem mul_notMem_pt {y : X} {F G : MvPolynomial (Fin n) K} (hF : F ∉ pt ι y) (hG : G ∉ pt ι y) :
    F * G ∉ pt ι y := fun hh => (Ideal.IsPrime.mem_or_mem inferInstance hh).elim hF hG

/-- Changing the chart: the quotient `F / x_i^m` changes by a unit at `y`. -/
theorem ord_quot_chart {y : X} (hy : coheight y = 1) {m : ℕ} {F : MvPolynomial (Fin n) K}
    (hF : F.IsHomogeneous m) {i i' : Fin n} (hi : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∉ pt ι y)
    (hi' : (MvPolynomial.X i' : MvPolynomial (Fin n) K) ∉ pt ι y) :
    X.ord (quot ι F (MvPolynomial.X i ^ m) hF (hX_pow i m)
      (notMem_pt_generic (pow_notMem_pt hi m))) y =
    X.ord (quot ι F (MvPolynomial.X i' ^ m) hF (hX_pow i' m)
      (notMem_pt_generic (pow_notMem_pt hi' m))) y := by
  have hiP := notMem_pt_generic (pow_notMem_pt hi m)
  have hi'P := notMem_pt_generic (pow_notMem_pt hi' m)
  have hc := quot_cancel (ι := ι) hF (hX_pow i' m) (hX_pow i m) hi'P hiP
  rw [← hc]
  refine ord_mul_unit ⟨quot_mem_loc _ _ _ y (pow_notMem_pt hi m), ?_⟩ ?_
  · rw [inv_quot_mem_loc_iff _ _ _ hi'P y (pow_notMem_pt hi m)]
    exact pow_notMem_pt hi' m
  · intro h0
    rw [quot_eq_zero_iff] at h0
    exact hi'P h0

theorem quot_congr {m m' : ℕ} {F F' G G' : MvPolynomial (Fin n) K} (hmm : m = m') (hFF : F = F')
    (hGG : G = G') (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (hGP : G ∉ pt ι (genericPoint X)) (hF' : F'.IsHomogeneous m') (hG' : G'.IsHomogeneous m')
    (hGP' : G' ∉ pt ι (genericPoint X)) :
    quot ι F G hF hG hGP = quot ι F' G' hF' hG' hGP' := by
  subst hmm hFF hGG; rfl

variable (ι) in
/-- The divisor `y ↦ ord_y (F / x_i^m)` of a form `F` of degree `m` (for any coordinate `x_i` not
vanishing at `y`). -/
def formDiv {m : ℕ} (F : MvPolynomial (Fin n) K) (hF : F.IsHomogeneous m) : Div X := fun y =>
  X.ord (quot ι F (MvPolynomial.X (hypChart ι y.1) ^ m) hF (hX_pow _ m)
    (notMem_pt_generic (pow_notMem_pt (hypChart_spec ι y.1) m))) y.1

theorem formDiv_apply {m : ℕ} {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous m)
    (y : CodimOne X) {i : Fin n} (hi : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∉ pt ι y.1) :
    formDiv ι F hF y = X.ord (quot ι F (MvPolynomial.X i ^ m) hF (hX_pow i m)
      (notMem_pt_generic (pow_notMem_pt hi m))) y.1 :=
  ord_quot_chart y.2 hF (hypChart_spec ι y.1) hi

theorem formDiv_nonneg {m : ℕ} {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous m)
    (y : CodimOne X) : 0 ≤ formDiv ι F hF y :=
  ord_nonneg_of_mem_loc y.2 (quot_mem_loc _ _ _ y.1 (pow_notMem_pt (hypChart_spec ι y.1) m))

theorem formDiv_eq_zero_of_notMem {m : ℕ} {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous m)
    (y : CodimOne X) (hy : F ∉ pt ι y.1) : formDiv ι F hF y = 0 := by
  have hX := pow_notMem_pt (hypChart_spec ι y.1) m
  refine ord_eq_zero_of_isUnitAt ⟨quot_mem_loc _ _ _ y.1 hX, ?_⟩
  rw [inv_quot_mem_loc_iff _ _ _ (notMem_pt_generic hy) y.1 hX]
  exact hy

theorem formDiv_ne_zero_of_mem {m : ℕ} {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous m)
    (hFP : F ∉ pt ι (genericPoint X)) (y : CodimOne X) (hy : F ∈ pt ι y.1) :
    formDiv ι F hF y ≠ 0 := by
  have hX := pow_notMem_pt (hypChart_spec ι y.1) m
  intro h0
  have hq0 : quot ι F (MvPolynomial.X (hypChart ι y.1) ^ m) hF (hX_pow _ m)
      (notMem_pt_generic hX) ≠ 0 := fun h => hFP ((quot_eq_zero_iff _ _ _).1 h)
  have := (ord_eq_zero_iff_isUnitAt y.2 (quot_mem_loc _ _ _ y.1 hX) hq0).1 h0
  exact ((inv_quot_mem_loc_iff _ _ _ hFP y.1 hX).1 this.2) hy

theorem formDiv_ne_zero_iff {m : ℕ} {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous m)
    (hFP : F ∉ pt ι (genericPoint X)) (y : CodimOne X) :
    formDiv ι F hF y ≠ 0 ↔ F ∈ pt ι y.1 := by
  refine ⟨fun h => ?_, formDiv_ne_zero_of_mem hF hFP y⟩
  by_contra hy
  exact h (formDiv_eq_zero_of_notMem hF y hy)

variable (ι) in
/-- The hyperplane section divisor `V₊(x_j)`. -/
def hypDiv (j : Fin n) : Div X :=
  formDiv ι (MvPolynomial.X j : MvPolynomial (Fin n) K) (m := 1) (MvPolynomial.isHomogeneous_X K j)

theorem hypDiv_nonneg (j : Fin n) (y : CodimOne X) : 0 ≤ hypDiv ι j y := formDiv_nonneg _ y

theorem formDiv_sub_smul {m : ℕ} {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous m)
    (hFP : F ∉ pt ι (genericPoint X)) {j : Fin n}
    (hj : (MvPolynomial.X j : MvPolynomial (Fin n) K) ∉ pt ι (genericPoint X)) (y : CodimOne X) :
    formDiv ι F hF y - m * hypDiv ι j y =
      X.ord (quot ι F (MvPolynomial.X j ^ m) hF (hX_pow j m) (pow_notMem_pt hj m)) y.1 := by
  set i := hypChart ι y.1
  have hi := hypChart_spec ι y.1
  have hiP := notMem_pt_generic hi
  have hjm := pow_notMem_pt hj m
  have hA : quot ι F (MvPolynomial.X j ^ m) hF (hX_pow j m) hjm ≠ 0 :=
    fun h => hFP ((quot_eq_zero_iff _ _ _).1 h)
  have hq : quot ι (MvPolynomial.X j : MvPolynomial (Fin n) K) (MvPolynomial.X i ^ 1)
      (MvPolynomial.isHomogeneous_X K j) (hX_pow i 1) (notMem_pt_generic (pow_notMem_pt hi 1))
      ≠ 0 := fun h => hj ((quot_eq_zero_iff _ _ _).1 h)
  have hB : quot ι (MvPolynomial.X j ^ m : MvPolynomial (Fin n) K) (MvPolynomial.X i ^ m)
      (hX_pow j m) (hX_pow i m) (notMem_pt_generic (pow_notMem_pt hi m)) =
      (quot ι (MvPolynomial.X j : MvPolynomial (Fin n) K) (MvPolynomial.X i ^ 1)
      (MvPolynomial.isHomogeneous_X K j) (hX_pow i 1)
      (notMem_pt_generic (pow_notMem_pt hi 1))) ^ m := by
    rw [quot_pow]
    have e : (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ m = (MvPolynomial.X i ^ 1) ^ m := by
      rw [pow_one]
    exact quot_congr (one_mul m).symm rfl e (hX_pow j m) (hX_pow i m)
      (notMem_pt_generic (pow_notMem_pt hi m)) (by simpa using hX_pow j m)
      (by rw [← e]; simpa using hX_pow i m)
      (by rw [← e]; exact notMem_pt_generic (pow_notMem_pt hi m))
  have hfd : formDiv ι F hF y = X.ord (quot ι F (MvPolynomial.X j ^ m) hF (hX_pow j m) hjm *
      quot ι (MvPolynomial.X j ^ m : MvPolynomial (Fin n) K) (MvPolynomial.X i ^ m)
      (hX_pow j m) (hX_pow i m) (notMem_pt_generic (pow_notMem_pt hi m))) y.1 := by
    rw [formDiv_apply hF y hi, quot_cancel]
  have hhd : hypDiv ι j y = X.ord (quot ι (MvPolynomial.X j : MvPolynomial (Fin n) K)
      (MvPolynomial.X i ^ 1) (MvPolynomial.isHomogeneous_X K j) (hX_pow i 1)
      (notMem_pt_generic (pow_notMem_pt hi 1))) y.1 :=
    formDiv_apply _ y hi
  rw [hfd, hhd, hB, Scheme.ord_mul hA (pow_ne_zero m hq), ord_pow_hyp hq]
  ring

theorem formDiv_linEquiv {m : ℕ} {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous m)
    (hFP : F ∉ pt ι (genericPoint X)) {j : Fin n}
    (hj : (MvPolynomial.X j : MvPolynomial (Fin n) K) ∉ pt ι (genericPoint X)) :
    LinEquiv X (formDiv ι F hF) (m • hypDiv ι j) := by
  refine ⟨quot ι F (MvPolynomial.X j ^ m) hF (hX_pow j m) (pow_notMem_pt hj m),
    fun h => hFP ((quot_eq_zero_iff _ _ _).1 h), fun y => ?_⟩
  have := formDiv_sub_smul hF hFP hj y
  simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
  exact this.symm

variable (ι) in
/-- The member `V₊(F) ∩ X` of the linear system `|m D|` (`D = hypDiv ι j`). -/
def formLinSys {m : ℕ} {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous m)
    (hFP : F ∉ pt ι (genericPoint X)) {j : Fin n}
    (hj : (MvPolynomial.X j : MvPolynomial (Fin n) K) ∉ pt ι (genericPoint X)) :
    LinSys X (m • hypDiv ι j) :=
  ⟨formDiv ι F hF, fun y => formDiv_nonneg hF y, formDiv_linEquiv hF hFP hj⟩

theorem supp_formDiv {m : ℕ} {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous m)
    (hFP : F ∉ pt ι (genericPoint X)) :
    (formDiv ι F hF).supp = {y : X | F ∈ pt ι y} := by
  ext y'
  simp only [Div.supp, Set.mem_iUnion, Function.mem_support, Set.mem_setOf_eq]
  constructor
  · rintro ⟨c, hc, hy⟩
    have hFc : F ∈ pt ι c.1 := (formDiv_ne_zero_iff hF hFP c).1 hc
    exact pt_mono ι (specializes_iff_mem_closure.2 hy) hFc
  · intro hy
    obtain ⟨i, hi⟩ := exists_X_notMem_pt ι y'
    have hX := pow_notMem_pt hi m
    set f := quot ι F (MvPolynomial.X i ^ m) hF (hX_pow i m) (notMem_pt_generic hX) with hf
    have hf0 : f ≠ 0 := fun h => hFP ((quot_eq_zero_iff _ _ _).1 h)
    have hfloc : f ∈ loc y' := quot_mem_loc _ _ _ y' hX
    have hfu : ¬ IsUnitAt y' f := fun h =>
      ((inv_quot_mem_loc_iff _ _ _ hFP y' hX).1 h.2) hy
    obtain ⟨c, hc, hcy, hfc, hfuc⟩ := exists_coheight_one_of_not_isUnitAt hfloc hf0 hfu
    have hic : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∉ pt ι c :=
      fun h => hi (pt_mono ι (specializes_iff_mem_closure.2 hcy) h)
    refine ⟨⟨c, hc⟩, ?_, hcy⟩
    rw [formDiv_apply hF ⟨c, hc⟩ hic]
    exact fun h0 => hfuc ((ord_eq_zero_iff_isUnitAt hc hfc hf0).1 h0)

open TopologicalSpace in
/-- A form not vanishing on `X` vanishes at only finitely many codimension-one points. -/
theorem finite_codimOne_mem_pt [NoetherianSpace X] {m : ℕ} {F : MvPolynomial (Fin n) K}
    (hF : F.IsHomogeneous m) (hFP : F ∉ pt ι (genericPoint X)) :
    {y : CodimOne X | F ∈ pt ι y.1}.Finite := by
  set C : Set X := {x | F ∈ pt ι x} with hCdef
  have hC : IsClosed C := by
    have : C = {y : X | F ∉ pt ι y}ᶜ := by ext; simp [C]
    rw [this]; exact (isOpen_notMem_pt ι hF).isClosed_compl
  haveI : NoetherianSpace C := inferInstance
  let φ : {y : CodimOne X | F ∈ pt ι y.1} → Set C := fun y => closure {(⟨y.1.1, y.2⟩ : C)}
  have hmem : ∀ y, φ y ∈ irreducibleComponents C := by
    intro y
    refine ⟨isIrreducible_singleton.closure, fun T hT hle => ?_⟩
    set p : X := y.1.1 with hp
    have hpT : (⟨p, y.2⟩ : C) ∈ T := hle (subset_closure rfl)
    have hT' : IsIrreducible (Subtype.val '' T : Set X) := hT.image _ continuous_subtype_val.continuousOn
    obtain ⟨t, ht⟩ := QuasiSober.sober hT'.closure isClosed_closure
    have htC : t ∈ C := by
      have : closure (Subtype.val '' T : Set X) ⊆ C :=
        hC.closure_subset_iff.2 (by rintro _ ⟨z, -, rfl⟩; exact z.2)
      exact this (by rw [← ht.def]; exact subset_closure rfl)
    have hpt : p ∈ closure {t} := by
      rw [ht.def]; exact subset_closure ⟨_, hpT, rfl⟩
    have htp : t = p := by
      by_contra hne
      have hts : t ⤳ p := specializes_iff_mem_closure.2 hpt
      have h1 : p < t := lt_of_le_not_ge hts (fun h => hne (hts.antisymm h).eq)
      have h2 : t < ⊤ := by
        refine lt_of_le_not_ge le_top (fun h => ?_)
        apply hFP
        have : t = genericPoint X := (Specializes.antisymm h (genericPoint_specializes t)).eq
        rw [← this]; exact htC
      have h3 := Order.coheight_pos_of_lt_top h2
      have h4 := Order.coheight_add_one_le h1
      have h5 : Order.coheight p = 1 := y.1.2
      rw [h5] at h4
      have h6 : (1 : ℕ∞) ≤ Order.coheight t := Order.one_le_iff_pos.2 h3
      have := add_le_add h6 (le_refl (1 : ℕ∞))
      have h7 : (1 : ℕ∞) + 1 ≤ 1 := this.trans h4
      norm_num at h7
    intro z hz
    have hz' : z.1 ∈ closure (Subtype.val '' T : Set X) := subset_closure ⟨z, hz, rfl⟩
    rw [← ht.def, htp] at hz'
    show z ∈ closure {(⟨p, y.2⟩ : C)}
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    simpa using hz'
  have hinj : Function.Injective φ := by
    intro y y' h
    have h1 : Inseparable (⟨y.1.1, y.2⟩ : C) ⟨y'.1.1, y'.2⟩ := by
      rw [inseparable_iff_closure_eq]; exact h
    have h2 := h1.map continuous_subtype_val
    exact Subtype.ext (Subtype.ext h2.eq)
  haveI : Finite (irreducibleComponents C) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  haveI : Finite {y : CodimOne X | F ∈ pt ι y.1} :=
    Finite.of_injective (fun y => (⟨φ y, hmem y⟩ : irreducibleComponents C))
      (fun a b h => hinj (congrArg Subtype.val h))
  exact Set.toFinite _

end KLOS

end

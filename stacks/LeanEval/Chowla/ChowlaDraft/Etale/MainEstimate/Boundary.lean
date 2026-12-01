module

public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Family
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZero

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# N1-data, d4: the bad points of the special fibre and the stalks of `K` there

The bad points `(h₀, 0)`, `h₀ ∈ BadSet αs f t` (the polynomial `f + h₀` has more than `t` roots among `αs`)
are closed points of the special fibre `Z ≅ ℙ^t_k`: the point with homogeneous coordinates
`(1 : h₀)` over `c = 0`.  They lie on the boundary of the affine chart (the norm form
vanishes there), so `K = j_! L` has zero stalks at them (`isZero_stalk_extensionByZero`).
At each bad point we choose `MilnorFibreData` (existence from
`exists_geometricPoint_strictHenselization_over_generic`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace LocalModel

section Generic
open ProjectiveSpectrum HomogeneousLocalization
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The image of a point of `Proj 𝒜` in `Spec (𝒜 0)`: `a ∈ 𝔭 ∩ 𝒜₀`. -/
theorem toSpecZero_mem (x : AlgebraicGeometry.Proj 𝒜) (a : 𝒜 0) :
    a ∈ ((Proj.toSpecZero 𝒜).base x).asIdeal ↔ (a : A) ∈ x.asHomogeneousIdeal := by
  unfold Proj.toSpecZero
  simp only [Scheme.Hom.comp_base, TopCat.comp_app]
  set y := ((AlgebraicGeometry.Proj 𝒜).isoOfEq (Proj.basicOpen_one 𝒜)).inv ((AlgebraicGeometry.Proj 𝒜).topIso.inv x) with hy
  have h : (Proj.basicOpenToSpec 𝒜 1) y = (ProjectiveSpectrum.Proj.toSpec 𝒜 1).base y := rfl
  let Z : NumDenSameDeg 𝒜 (Submonoid.powers (1 : A)) :=
    ⟨0, ⟨a, a.2⟩, ⟨1, SetLike.GradedOne.one_mem⟩, ⟨0, by simp⟩⟩
  have h2 := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 (f := 1) y Z
  change fromZeroRingHom 𝒜 (Submonoid.powers (1 : A)) a ∈ ((Proj.basicOpenToSpec 𝒜 1).base y).asIdeal ↔ _
  rw [h]
  have e : fromZeroRingHom 𝒜 (Submonoid.powers (1 : A)) a = HomogeneousLocalization.mk Z := by
    simp only [fromZeroRingHom]; rfl
  rw [e]
  have hyx : y.1 = x := by
    change ((AlgebraicGeometry.Proj 𝒜).topIso.inv ≫ ((AlgebraicGeometry.Proj 𝒜).isoOfEq (Proj.basicOpen_one 𝒜)).inv ≫
      (Proj.basicOpen 𝒜 1).ι).base x = x
    rw [Scheme.isoOfEq_inv_ι, Scheme.toIso_inv_ι]
    rfl
  rw [hyx] at h2
  exact h2

end Generic

namespace PencilData

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [Field k] [IsAlgClosed k] (αs : Multiset k) (f : Polynomial k) (t : ℕ)

/-- The evaluation `k[c₁,c₂][x₀,…,x_t] → k` at `c = (1, 0)` and `x = (1, h₀)`. -/
noncomputable def badEval (h₀ : Fin t → k) :
    MvPolynomial (Fin (t + 1)) (Pencil.BaseRing k) →+* k :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval ![1, 0]) (Fin.cons 1 h₀)

/-- The relevant homogeneous prime of `k[c₁,c₂][x₀,…,x_t]` of the point `(1 : h₀)` over `c = (1, 0)`:
the homogeneous core of the kernel of `badEval`. -/
noncomputable def badHomogeneousIdeal (h₀ : Fin t → k) :
    HomogeneousIdeal (Pencil.projGrading k t) :=
  Ideal.homogeneousCore (Pencil.projGrading k t) (RingHom.ker (badEval k t h₀))

/-- The evaluation `badEval` sends the homogeneous coordinate `x₀` to `1`. -/
theorem badEval_X_zero (h₀ : Fin t → k) : badEval k t h₀ (MvPolynomial.X 0) = 1 := by
  simp [badEval]

/-- The evaluation `badEval` sends the homogeneous coordinate `x_{i+1}` to `h₀ i`. -/
theorem badEval_X_succ (h₀ : Fin t → k) (i : Fin t) : badEval k t h₀ (MvPolynomial.X i.succ) = h₀ i := by
  simp [badEval]

/-- The homogeneous ideal of the bad point is contained in the kernel of `badEval`. -/
theorem badHomogeneousIdeal_le_ker (h₀ : Fin t → k) :
    (badHomogeneousIdeal k t h₀).toIdeal ≤ RingHom.ker (badEval k t h₀) :=
  Ideal.toIdeal_homogeneousCore_le _ _

/-- The homogeneous ideal `badHomogeneousIdeal` of the bad point is prime. -/
theorem badHomogeneousIdeal_isPrime (h₀ : Fin t → k) : (badHomogeneousIdeal k t h₀).toIdeal.IsPrime :=
  Ideal.IsPrime.homogeneousCore (RingHom.ker_isPrime _)

/-- Distinct coefficient vectors give distinct homogeneous ideals, i.e. distinct points of `ℙ^t`. -/
theorem badHomogeneousIdeal_injective {h h' : Fin t → k}
    (e : badHomogeneousIdeal k t h = badHomogeneousIdeal k t h') : h = h' := by
  funext i
  let P : MvPolynomial (Fin (t + 1)) (Pencil.BaseRing k) :=
    MvPolynomial.X i.succ - MvPolynomial.C (algebraMap k (Pencil.BaseRing k) (h i)) * MvPolynomial.X 0
  have hP : SetLike.IsHomogeneousElem (Pencil.projGrading k t) P := by
    refine ⟨1, (MvPolynomial.mem_homogeneousSubmodule _ _).2 ?_⟩
    exact (MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have hker : P ∈ RingHom.ker (badEval k t h) := by
    simp [P, badEval_X_succ, badEval_X_zero, badEval]
  have hmem := Ideal.mem_homogeneousCore_of_homogeneous_of_mem hP hker
  change P ∈ (badHomogeneousIdeal k t h).toIdeal at hmem
  rw [e] at hmem
  have := badHomogeneousIdeal_le_ker k t h' hmem
  simp [P, RingHom.mem_ker, badEval_X_succ, badEval_X_zero, badEval] at this
  exact (sub_eq_zero.1 this).symm

/-- The homogeneous ideal of the bad point is relevant (does not contain the irrelevant ideal), so it defines a point of `Proj`. -/
theorem badHomogeneousIdeal_relevant (h₀ : Fin t → k) :
    ¬ HomogeneousIdeal.irrelevant (Pencil.projGrading k t) ≤ badHomogeneousIdeal k t h₀ := by
  intro h
  have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) (Pencil.BaseRing k)) ∈
      HomogeneousIdeal.irrelevant (Pencil.projGrading k t) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne (Pencil.projGrading k t)
      (x := (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) (Pencil.BaseRing k))) (i := 1)
      (MvPolynomial.isHomogeneous_X _ _) (by norm_num)]
  have := badHomogeneousIdeal_le_ker k t h₀ (h hmem)
  rw [RingHom.mem_ker, badEval_X_zero] at this
  exact one_ne_zero this

/-- The polynomial `gOf k αs = ∏ (X - α)` is monic. -/
theorem gOf_monic : (gOf k αs).Monic :=
  Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

/-- Every `α ∈ αs` is a root of `gOf k αs`. -/
theorem gOf_isRoot {α : k} (hα : α ∈ αs) : (gOf k αs).IsRoot α := by
  rw [Polynomial.IsRoot, gOf, Polynomial.eval_multiset_prod, Multiset.map_map]
  exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨α, hα, by simp⟩)

/-- Evaluating `c₁ ↦ 1, c₂ ↦ 0`. -/
noncomputable abbrev badEv : Pencil.BaseRing k →+* k := MvPolynomial.eval ![1, 0]

/-- The evaluation `badEv` at `c = (1, 0)` is a retraction of the structure map `k → BaseRing k`. -/
theorem badEv_comp_algebraMap : (badEv k).comp (algebraMap k (Pencil.BaseRing k)) = RingHom.id k := by
  ext a; simp [badEv]

/-- Reduction modulo the monic polynomial `g` commutes with the specialization `badEv` of the coefficients: `badEv` of a coefficient of `p %ₘ g` is the corresponding coefficient of `p.map badEv %ₘ g`. -/
theorem badEv_coeff_modByMonic (p : Polynomial (Pencil.BaseRing k)) (i : ℕ) :
    badEv k ((p %ₘ (gOf k αs).map (algebraMap k (Pencil.BaseRing k))).coeff i) =
      (p.map (badEv k) %ₘ gOf k αs).coeff i := by
  have hm : ((gOf k αs).map (algebraMap k (Pencil.BaseRing k))).Monic := (gOf_monic k αs).map _
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic _ hm, Polynomial.map_map, badEv_comp_algebraMap,
    Polynomial.map_id]

/-- For a root `α ∈ αs` of `g`, `∑ i, α ^ i * (p %ₘ g).coeff i = p.eval α` (evaluating `p` at `α` only depends on `p` modulo `g`). -/
theorem sum_pow_mul_coeff_modByMonic {α : k} (hα : α ∈ αs) (p : Polynomial k) :
    ∑ i : Fin (gOf k αs).natDegree, α ^ (i : ℕ) * (p %ₘ gOf k αs).coeff i = p.eval α := by
  have hm := gOf_monic k αs
  have hr := gOf_isRoot k αs hα
  have h1 : gOf k αs ≠ 1 := by
    rintro h; rw [h] at hr; simp at hr
  have hlt := Polynomial.natDegree_modByMonic_lt p hm h1
  have h2 : (p %ₘ gOf k αs).eval α = p.eval α := by
    have := Polynomial.modByMonic_add_div p (gOf k αs)
    conv_rhs => rw [← this]
    simp [Polynomial.IsRoot.def.1 hr]
  rw [← h2, Polynomial.eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The homogenized norm form vanishes at the bad point `(1 : h₀)` over `c = (1, 0)`. -/
theorem badEval_pencilNormHom {α : k} (hα : α ∈ αs) (h₀ : Fin t → k)
    (hroot : f.eval α + ∑ j : Fin t, h₀ j * α ^ (j : ℕ) = 0) :
    badEval k t h₀ (Pencil.pencilNormHom k f (gOf k αs) t) = 0 := by
  have hm := gOf_monic k αs
  have hr := gOf_isRoot k αs hα
  have hn : 0 < (gOf k αs).natDegree := by
    exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root hm.ne_zero hr)
  unfold Pencil.pencilNormHom
  rw [RingHom.map_det]
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨fun i => α ^ (i : ℕ), ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  · ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, map_add, map_sum, map_mul]
    have hC : ∀ a, badEval k t h₀ (MvPolynomial.C a) = badEv k a := fun a => by
      simp [badEval, badEv]
    have hc : (MvPolynomial.eval (![1, 0] : Fin 2 → k)).comp MvPolynomial.C = RingHom.id k := by
      ext a; simp
    have hP : (Pencil.pencilBaseElt k f t * Polynomial.X ^ (j : ℕ)).map (badEv k) =
        f * Polynomial.X ^ (j : ℕ) := by
      have : (Pencil.pencilBaseElt k f t).map (badEv k) = f := by
        simp [Pencil.pencilBaseElt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map,
          badEv_comp_algebraMap, badEv, hc, Polynomial.map_id]
      rw [Polynomial.map_mul, this, Polynomial.map_pow, Polynomial.map_X]
    simp only [badEval_X_zero, badEval_X_succ, hC, badEv_coeff_modByMonic, hP, one_mul, mul_add,
      Finset.sum_add_distrib, Polynomial.map_pow, Polynomial.map_X]
    have e1 := sum_pow_mul_coeff_modByMonic k αs hα (f * Polynomial.X ^ (j : ℕ))
    have e2 : ∀ l : Fin t, ∑ x : Fin (gOf k αs).natDegree, α ^ (x : ℕ) *
        (h₀ l * ((Polynomial.X ^ ((l : ℕ) + j) : Polynomial k) %ₘ gOf k αs).coeff x) =
        h₀ l * α ^ ((l : ℕ) + j) := fun l => by
      have := sum_pow_mul_coeff_modByMonic k αs hα (Polynomial.X ^ ((l : ℕ) + j) : Polynomial k)
      simp only [Polynomial.eval_pow, Polynomial.eval_X] at this
      rw [← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [e2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have : ∑ l : Fin t, h₀ l * α ^ ((l : ℕ) + j) = α ^ (j : ℕ) * ∑ l : Fin t, h₀ l * α ^ (l : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this]
    linear_combination α ^ (j : ℕ) * hroot

/-- The bad point `(1 : h₀)` of the compactification `ℙ^t_{𝔸²}`, over `c = (1, 0)`. -/
noncomputable def badXbar (h₀ : BadSet αs f t) : (pencilC k αs f t).Xbar :=
  (⟨badHomogeneousIdeal k t h₀.1, badHomogeneousIdeal_isPrime k t h₀.1,
    badHomogeneousIdeal_relevant k t h₀.1⟩ : ProjectiveSpectrum (Pencil.projGrading k t))

/-- `badEv a` is the value at `0` of the polynomial obtained by substituting `c = (1, X)` in `a`. -/
theorem badEv_eq_eval_aeval (a : Pencil.BaseRing k) :
    badEv k a = Polynomial.eval 0 (MvPolynomial.aeval (R := k) (S₁ := Polynomial k) ![1, Polynomial.X] a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [badEv]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval_add]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    fin_cases i <;> simp [badEv]

/-- The image in `𝔸²` of the special point is the point `c = (1, 0)`. -/
theorem mem_baseToPencilBase_specialPoint_iff (p : Spec (CommRingCat.of k)) (a : Pencil.BaseRing k) :
    a ∈ (baseToPencilBase k (specialPoint k p)).asIdeal ↔ badEv k a = 0 := by
  have hc : specialPoint k ≫ baseToLine k = (zeroPoint k).hom :=
    geometricPointToStrictHenselization_comp (lineSite k) (Kummer.affLine k) (lineSite_contains k) (zeroPoint k)
  have h1 : baseToPencilBase k (specialPoint k p) = sigma k ((zeroPoint k).hom p) := by
    rw [← hc]; rfl
  haveI := p.isPrime
  have hp : p.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  rw [h1]
  change Polynomial.eval 0 (MvPolynomial.aeval (R := k) (S₁ := Polynomial k) ![1, Polynomial.X] a) ∈
    p.asIdeal ↔ _
  rw [hp, badEv_eq_eval_aeval]
  exact Ideal.mem_bot

/-- The bad point maps to the point `c = (1, 0)` of `𝔸²`, the image of the closed point of `S`. -/
theorem badXbar_map (h₀ : BadSet αs f t) :
    (pencilC k αs f t).π (badXbar k αs f t h₀) =
      baseToPencilBase k (specialPoint k (default : Spec (CommRingCat.of k))) := by
  refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
  rw [mem_baseToPencilBase_specialPoint_iff]
  change algebraMap (Pencil.BaseRing k) (Pencil.projGrading k t 0) a ∈
    ((Proj.toSpecZero (Pencil.projGrading k t)).base (badXbar k αs f t h₀)).asIdeal ↔ _
  refine (toSpecZero_mem (Pencil.projGrading k t) (badXbar k αs f t h₀) _).trans ?_
  change (MvPolynomial.C a : MvPolynomial (Fin (t + 1)) (Pencil.BaseRing k)) ∈
    (badHomogeneousIdeal k t h₀.1).toIdeal ↔ _
  constructor
  · intro h
    have := badHomogeneousIdeal_le_ker k t h₀.1 h
    simpa [badEval, badEv] using this
  · intro h
    refine Ideal.mem_homogeneousCore_of_homogeneous_of_mem ?_ ?_
    · exact ⟨0, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ _)⟩
    · simpa [badEval, badEv] using h

section KPoint
open HomogeneousLocalization


/-- The homogeneous coordinate `x₀` of `ℙ^t_B`. -/
noncomputable abbrev badX0 : MvPolynomial (Fin (t + 1)) (Pencil.BaseRing k) := MvPolynomial.X 0

/-- The coordinate `x₀` is homogeneous of degree one. -/
theorem badX0_mem : badX0 k t ∈ Pencil.projGrading k t 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _)

/-- The evaluation `k[c₁,c₂][x₀,…,x_t]_{(x₀)} ⟶ k` at `c = (1, 0)`, `x = (1 : h₀)`. -/
noncomputable def badAwayHom (h₀ : Fin t → k) :
    HomogeneousLocalization.Away (Pencil.projGrading k t) (badX0 k t) →+* k :=
  (IsLocalization.Away.lift (S := Localization.Away (badX0 k t)) (badX0 k t)
    (g := badEval k t h₀) (by rw [badEval_X_zero]; exact isUnit_one)).comp
    (algebraMap (HomogeneousLocalization.Away (Pencil.projGrading k t) (badX0 k t))
      (Localization.Away (badX0 k t)))

/-- `badAwayHom` evaluates the class of `Z` by applying `badEval` to its numerator. -/
theorem badAwayHom_mk (h₀ : Fin t → k)
    (Z : HomogeneousLocalization.NumDenSameDeg (Pencil.projGrading k t) (Submonoid.powers (badX0 k t))) :
    badAwayHom k t h₀ (HomogeneousLocalization.mk Z) = badEval k t h₀ Z.num.1 := by
  obtain ⟨n, hn⟩ := Z.den_mem
  have hd : badEval k t h₀ Z.den.1 = 1 := by
    have : Z.den.1 = badX0 k t ^ n := hn.symm
    rw [this, map_pow, badEval_X_zero, one_pow]
  have h1 : algebraMap (HomogeneousLocalization.Away (Pencil.projGrading k t) (badX0 k t))
      (Localization.Away (badX0 k t)) (HomogeneousLocalization.mk Z) =
      IsLocalization.mk' (Localization.Away (badX0 k t)) Z.num.1
        (⟨Z.den.1, Z.den_mem⟩ : Submonoid.powers (badX0 k t)) := by
    show (HomogeneousLocalization.mk Z).val = _
    rw [val_mk, Localization.mk_eq_mk']
  simp only [badAwayHom, RingHom.comp_apply, h1, IsLocalization.Away.lift]
  refine (IsLocalization.lift_mk'_spec _ _ _ _).2 ?_
  simp [hd]


/-- The `k`-rational point `(1 : h₀)` of `ℙ^t_B`, over `c = (1, 0)`. -/
noncomputable def badK (h₀ : Fin t → k) : Spec (CommRingCat.of k) ⟶ Pencil.projectiveSpace k t :=
  Spec.map (CommRingCat.ofHom (badAwayHom k t h₀)) ≫
    Proj.awayι (Pencil.projGrading k t) (badX0 k t) (badX0_mem k t) one_pos

/-- Membership of a homogeneous polynomial in the prime ideal `badK` is equivalent to the vanishing of its evaluation at the bad point. -/
theorem mem_badK_iff (h₀ : Fin t → k) {n : ℕ} (P : MvPolynomial (Fin (t + 1)) (Pencil.BaseRing k))
    (hP : P ∈ Pencil.projGrading k t n) :
    P ∈ ((badK k t h₀).base default).asHomogeneousIdeal ↔ badEval k t h₀ P = 0 := by
  set d : PrimeSpectrum (HomogeneousLocalization.Away (Pencil.projGrading k t) (badX0 k t)) :=
    (Spec.map (CommRingCat.ofHom (badAwayHom k t h₀))).base default with hd
  set e := Proj.basicOpenIsoSpec (Pencil.projGrading k t) (badX0 k t) (badX0_mem k t) one_pos
  set y := e.inv.base d with hy
  have hdy : (Proj.basicOpenToSpec (Pencil.projGrading k t) (badX0 k t)) y = d := by
    have := Scheme.Hom.comp_apply e.inv e.hom d
    rw [e.inv_hom_id] at this
    exact this.symm
  have hb : (badK k t h₀).base default = y.1 := rfl
  let Z : HomogeneousLocalization.NumDenSameDeg (Pencil.projGrading k t) (Submonoid.powers (badX0 k t)) :=
    ⟨n, ⟨P, hP⟩, ⟨badX0 k t ^ n, by simpa using SetLike.pow_mem_graded n (badX0_mem k t)⟩, ⟨n, rfl⟩⟩
  have h2 := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (Pencil.projGrading k t) (f := badX0 k t) y Z
  have h3 : ((ProjectiveSpectrum.Proj.toSpec (Pencil.projGrading k t) (badX0 k t)).base y) = d := hdy
  rw [h3] at h2
  rw [hb]
  refine Iff.trans h2.symm ?_
  have hmem : HomogeneousLocalization.mk Z ∈ d.asIdeal ↔ badAwayHom k t h₀ (HomogeneousLocalization.mk Z) = 0 := by
    rw [hd]
    show _ ∈ Ideal.comap _ _ ↔ _
    rw [Ideal.mem_comap]
    haveI := (default : Spec (CommRingCat.of k)).isPrime
    have : (default : Spec (CommRingCat.of k)).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    rw [this, Ideal.mem_bot]; rfl
  rw [hmem, badAwayHom_mk]


/-- The point of `ℙ^t` underlying `badK` is the homogeneous prime ideal `badHomogeneousIdeal`. -/
theorem badK_apply (h₀ : Fin t → k) :
    (badK k t h₀).base default = (⟨badHomogeneousIdeal k t h₀, badHomogeneousIdeal_isPrime k t h₀,
      badHomogeneousIdeal_relevant k t h₀⟩ : ProjectiveSpectrum (Pencil.projGrading k t)) := by
  refine ProjectiveSpectrum.ext (HomogeneousIdeal.ext' fun n P hP => ?_)
  rw [mem_badK_iff k t h₀ P hP]
  constructor
  · intro h
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n, hP⟩ (by simpa using h)
  · intro h
    simpa using badHomogeneousIdeal_le_ker k t h₀ h

/-- The special point of the base `S` maps to the line `c = (1, 0)` of the pencil base. -/
theorem baseline_comp_eq : specialPoint k ≫ baseToPencilBase k =
    Spec.map (CommRingCat.ofHom (badEv k)) := by
  have hc : specialPoint k ≫ baseToLine k = (zeroPoint k).hom :=
    geometricPointToStrictHenselization_comp (lineSite k) (Kummer.affLine k) (lineSite_contains k) (zeroPoint k)
  rw [baseToPencilBase, ← Category.assoc, hc]
  show Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) ≫ _ = _
  rw [sigma]
  erw [← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  exact (badEv_eq_eval_aeval k a).symm

/-- The point `badK` lies over `c = (1, 0)`. -/
theorem badK_comp (h₀ : Fin t → k) : badK k t h₀ ≫ Pencil.projectiveSpaceπ k t =
    Spec.map (CommRingCat.ofHom (badEv k)) := by
  show (Spec.map (CommRingCat.ofHom (badAwayHom k t h₀)) ≫
    (Proj.awayι (Pencil.projGrading k t) (badX0 k t) (badX0_mem k t) one_pos ≫
      Proj.toSpecZero (Pencil.projGrading k t))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.projGrading k t 0))) = _
  rw [Proj.awayι_toSpecZero]
  simp only [← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  let Z : HomogeneousLocalization.NumDenSameDeg (Pencil.projGrading k t) (Submonoid.powers (badX0 k t)) :=
    ⟨0, ⟨MvPolynomial.C a, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ _)⟩,
      ⟨1, SetLike.GradedOne.one_mem⟩, ⟨0, by simp⟩⟩
  have e : HomogeneousLocalization.fromZeroRingHom (Pencil.projGrading k t) (Submonoid.powers (badX0 k t))
      (algebraMap (Pencil.BaseRing k) (Pencil.projGrading k t 0) a) = HomogeneousLocalization.mk Z := by
    simp only [HomogeneousLocalization.fromZeroRingHom]; rfl
  show badAwayHom k t h₀ (HomogeneousLocalization.fromZeroRingHom (Pencil.projGrading k t)
    (Submonoid.powers (badX0 k t)) (algebraMap (Pencil.BaseRing k) (Pencil.projGrading k t 0) a)) = badEv k a
  rw [e, badAwayHom_mk]
  simp [Z, badEval, badEv]


/-- The residue field of the point `u(*)` of a `k`-rational point `u : Spec k ⟶ X` (with a retraction
`X ⟶ Spec k`) is `k`, hence separably closed. -/
theorem isSepClosed_residueField_of_section {X : Scheme.{u}} (u : Spec (CommRingCat.of k) ⟶ X)
    (s : X ⟶ Spec (CommRingCat.of k)) (h : u ≫ s = 𝟙 _) :
    IsSepClosed (X.residueField (u (default : Spec (CommRingCat.of k)))) := by
  set p : Spec (CommRingCat.of k) := default with hp
  have e : s (u p) = p := by rw [← Scheme.Hom.comp_apply, h]; rfl
  have hcomp : s.residueFieldMap (u p) ≫ u.residueFieldMap p =
      ((Spec (CommRingCat.of k)).residueFieldCongr e).hom := by
    rw [← Scheme.residueFieldMap_comp, Scheme.Hom.residueFieldMap_congr h, Scheme.residueFieldMap_id]
    simp
  have hsurj : Function.Surjective (u.residueFieldMap p).hom := by
    have h1 : Function.Surjective (((Spec (CommRingCat.of k)).residueFieldCongr e).hom).hom :=
      ((ConcreteCategory.bijective_of_isIso _).2)
    rw [← hcomp] at h1
    exact Function.Surjective.of_comp h1
  have hbij : Function.Bijective (u.residueFieldMap p).hom := ⟨RingHom.injective _, hsurj⟩
  haveI := p.isPrime
  haveI : p.asIdeal.IsMaximal := by
    rw [Ideal.eq_bot_of_prime p.asIdeal]; exact Ideal.bot_isMaximal
  have hR : Function.Bijective (algebraMap k p.asIdeal.ResidueField) := by
    refine ⟨RingHom.injective _, ?_⟩
    have := (Ideal.bijective_algebraMap_quotient_residueField p.asIdeal).2.comp
      (Ideal.Quotient.mk_surjective (I := p.asIdeal))
    exact this
  haveI : IsAlgClosed p.asIdeal.ResidueField := IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective _ hR)
  haveI : IsAlgClosed ((Spec (CommRingCat.of k)).residueField p) :=
    IsAlgClosed.of_ringEquiv _ _ (Scheme.Spec.residueFieldIso (CommRingCat.of k) p).commRingCatIsoToRingEquiv.symm
  haveI : IsAlgClosed (X.residueField (u p)) :=
    IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective _ hbij).symm
  exact IsSepClosed.of_isAlgClosed _

/-- The `k`-rational point of `X = ℙ^t_S` over the bad point `(1 : h₀)` and the closed point of `S`. -/
noncomputable def badPointXk (h₀ : BadSet αs f t) : Spec (CommRingCat.of k) ⟶ famX k αs f t :=
  pullback.lift (badK k t h₀.1) (specialPoint k)
    ((badK_comp k t h₀.1).trans (baseline_comp_eq k).symm)

/-- The structure map `X ⟶ Spec k` (through `S ⟶ 𝔸¹ ⟶ Spec k`). -/
noncomputable def famToK : famX k αs f t ⟶ Spec (CommRingCat.of k) :=
  famF k αs f t ≫ baseToLine k ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))

/-- The bad point `badPointXk` lies over the special point of `S`. -/
theorem badPointXk_famF (h₀ : BadSet αs f t) :
    badPointXk k αs f t h₀ ≫ famF k αs f t = specialPoint k :=
  pullback.lift_snd _ _ _

/-- The bad point `badPointXk` is a section of the structure map `famToK`. -/
theorem badPointXk_famToK (h₀ : BadSet αs f t) : badPointXk k αs f t h₀ ≫ famToK k αs f t = 𝟙 _ := by
  have hc : specialPoint k ≫ baseToLine k = (zeroPoint k).hom :=
    geometricPointToStrictHenselization_comp (lineSite k) (Kummer.affLine k) (lineSite_contains k) (zeroPoint k)
  rw [famToK, ← Category.assoc, ← Category.assoc, badPointXk_famF, hc]
  show Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) ≫ _ = _
  rw [← Spec.map_comp]
  convert Spec.map_id (CommRingCat.of k)
  exact CommRingCat.hom_ext (RingHom.ext fun a => by simp)

/-- The bad point of `X = ℙ^t_S`: the image of the `k`-rational point `badPointXk`; it lies over `badXbar h₀`
and the closed point of `S`. -/
noncomputable def badPointX (h₀ : BadSet αs f t) : famX k αs f t :=
  badPointXk k αs f t h₀ (default : Spec (CommRingCat.of k))

/-- The image of the bad point of `X` in the pencil compactification is the bad point `badXbar`. -/
theorem badPointX_map (h₀ : BadSet αs f t) :
    famF k αs f t (badPointX k αs f t h₀) = specialPoint k (default : Spec (CommRingCat.of k)) := by
  show (badPointXk k αs f t h₀ ≫ famF k αs f t) default = _
  rw [badPointXk_famF]

/-- The first projection of the bad point to the pencil compactification is `badXbar`. -/
theorem badPointX_fst (h₀ : BadSet αs f t) :
    pullback.fst (pencilC k αs f t).π (baseToPencilBase k) (badPointX k αs f t h₀) =
      badXbar k αs f t h₀ := by
  show (badPointXk k αs f t h₀ ≫ pullback.fst _ _) default = _
  have : badPointXk k αs f t h₀ ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k) = badK k t h₀.1 :=
    pullback.lift_fst _ _ _
  rw [this]
  exact badK_apply k t h₀.1

/-- The residue field of the bad point of `X` is separably closed (it is `k`). -/
theorem isSepClosed_residueField_badPointX_of_badSet (h₀ : BadSet αs f t) :
    IsSepClosed ((famX k αs f t).residueField (badPointX k αs f t h₀)) :=
  isSepClosed_residueField_of_section k (badPointXk k αs f t h₀) (famToK k αs f t)
    (badPointXk_famToK k αs f t h₀)

end KPoint

/-- **The bad point of the special fibre** `Z ≅ ℙ^t_k` attached to `h₀ ∈ BadSet αs f t`. -/
noncomputable def badPointZ (h₀ : BadSet αs f t) : famZ k αs f t :=
  (Scheme.Pullback.exists_preimage_pullback (badPointX k αs f t h₀)
    (default : Spec (CommRingCat.of k)) (badPointX_map k αs f t h₀)).choose

/-- The bad point of `Z` maps to the bad point of `X` under the inclusion `famι : Z → X`. -/
theorem badPointZ_fst (h₀ : BadSet αs f t) :
    famι k αs f t (badPointZ k αs f t h₀) = badPointX k αs f t h₀ :=
  (Scheme.Pullback.exists_preimage_pullback (badPointX k αs f t h₀)
    (default : Spec (CommRingCat.of k)) (badPointX_map k αs f t h₀)).choose_spec.1

/-- The image of the bad point of `Z` in the compactification is `badXbar`. -/
theorem badPointZ_map_Xbar (h₀ : BadSet αs f t) :
    (famι k αs f t ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k))
      (badPointZ k αs f t h₀) = badXbar k αs f t h₀ := by
  rw [Scheme.Hom.comp_apply, badPointZ_fst, badPointX_fst]

/-- The set `C ⊂ Z` of bad points. -/
def badSetZ : Set (famZ k αs f t) := Set.range (badPointZ k αs f t)

/-- Distinct bad parameters give distinct points of `Z` (their homogeneous coordinates differ). -/
theorem badPointZ_injective : Function.Injective (badPointZ k αs f t) := by
  intro a b hab
  have h1 := badPointZ_map_Xbar k αs f t a
  rw [hab, badPointZ_map_Xbar] at h1
  have h2 : badHomogeneousIdeal k t a.1 = badHomogeneousIdeal k t b.1 :=
    congrArg ProjectiveSpectrum.asHomogeneousIdeal h1.symm
  exact Subtype.ext (badHomogeneousIdeal_injective k t h2)

/-- The set `badSetZ` of bad points of the special fibre is finite (it is the image of the finite set `BadSet`). -/
theorem finite_badSetZ (hnd : αs.Nodup) : (badSetZ k αs f t).Finite := by
  haveI := finite_badSet hnd f t
  exact Set.finite_range _

variable (ℓ : ℕ)

/-- **d4a. `K = j_! L` has zero stalks at the bad points**: they lie in the boundary
`ℙ^t \ 𝒰` (the norm form `N^h(1, h₀)` vanishes there, as `f + h₀` vanishes at a root `α ∈ αs`), and
`K` is an extension by zero from `𝒰` (`isZero_stalk_extensionByZero`, pulled back along
`Z ⟶ X ⟶ ℙ^t_{𝔸²}`). -/
theorem isZero_stalk_famK_of_not_mem {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ famX k αs f t)
    (hx : ∀ p, (x ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k)).base p ∉
      Set.range (pencilC k αs f t).j.base) :
    IsZero ((smallEtaleDerivedStalkAb x).obj (famK k αs f t ℓ)) := by
  have e := smallEtaleStalkPullbackAbIso (pullback.fst (pencilC k αs f t).π (baseToPencilBase k)) x
  have e' := Functor.mapDerivedCategoryCompIsoOfIso e
  have h0 := (Pencil.isExtensionByZero_derivedExtensionByZeroAb (pencilC k αs f t).j
    (famL k αs f t ℓ)).stalk_zero _ hx
  exact h0.of_iso (e'.symm.app (famK₀ k αs f t ℓ))

/-- The bad points lie outside the open `𝒰`. -/
theorem badXbar_notMem_range (h₀ : BadSet αs f t) :
    badXbar k αs f t h₀ ∉ Set.range (pencilC k αs f t).j.base := by
  rintro ⟨y, hy⟩
  have h1 : ((pencilC k αs f t).j ≫ (pencilC k αs f t).e.hom) y ∈
      ((pencilC k αs f t).j ≫ (pencilC k αs f t).e.hom).opensRange := ⟨y, rfl⟩
  rw [(pencilC k αs f t).range_j] at h1
  have h2 : ((pencilC k αs f t).e.hom) (badXbar k αs f t h₀) ∈
      Proj.basicOpen (Pencil.projGrading k t) (MvPolynomial.X 0 * Pencil.pencilNormHom k f (gOf k αs) t) := by
    rw [Scheme.Hom.comp_apply, hy] at h1
    exact h1
  have h3 : (MvPolynomial.X 0 * Pencil.pencilNormHom k f (gOf k αs) t) ∈
      (badHomogeneousIdeal k t h₀.1).toIdeal := by
    obtain ⟨α, hα⟩ : ∃ α, α ∈ badRoots αs f h₀.1 := by
      have := h₀.2
      exact Multiset.card_pos_iff_exists_mem.1 (lt_of_le_of_lt (Nat.zero_le _) this)
    have hα' : α ∈ αs ∧ f.eval α + ∑ j : Fin t, h₀.1 j * α ^ (j : ℕ) = 0 := by
      simpa [badRoots] using hα
    have hN := badEval_pencilNormHom k αs f t hα'.1 h₀.1 hα'.2
    refine Ideal.mem_homogeneousCore_of_homogeneous_of_mem ?_ ?_
    · exact ⟨_, (MvPolynomial.mem_homogeneousSubmodule _ _).2
        ((MvPolynomial.isHomogeneous_X _ _).mul (Pencil.pencilNormHom_isHomogeneous k f (gOf k αs) t))⟩
    · rw [RingHom.mem_ker, map_mul, hN, mul_zero]
  have he : (pencilC k αs f t).e = Iso.refl _ := rfl
  rw [he] at h2
  exact (Proj.mem_basicOpen _ _ _).1 h2 h3

/-- The stalk of `famK` vanishes at every geometric point of the special fibre `Z` supported on the set `badSetZ` of bad points: the bad points of the compactification lie outside the open `j` on which the Kummer sheaf is nonzero. -/
theorem isZero_stalk_famK_badSet (z : GeometricPoint (famZ k αs f t))
    (hz : Set.range z.hom ⊆ badSetZ k αs f t) :
    IsZero ((smallEtaleDerivedStalkAb (z.map (famι k αs f t)).hom).obj (famK k αs f t ℓ)) := by
  refine isZero_stalk_famK_of_not_mem k αs f t ℓ _ fun p hp => ?_
  obtain ⟨h, hh⟩ := hz ⟨p, rfl⟩
  refine badXbar_notMem_range k αs f t h ?_
  rw [← badPointZ_map_Xbar, hh]
  have : (z.map (famι k αs f t)).hom ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k) =
      z.hom ≫ (famι k αs f t ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k)) := rfl
  rw [this, Scheme.Hom.comp_base] at hp
  exact hp

variable (hnd : αs.Nodup)

/-- **d4b. Milnor fibre data at the bad points**: a geometric point of `Z` over `c` and a geometric
point of the strict henselization of `S` over `η`
(`exists_geometricPoint_strictHenselization_over_generic`). -/
noncomputable def milnorData (c : badSetZ k αs f t) :
    VanishingCycles.MilnorFibreData (f := famF k αs f t) (η := baseη k) (famι k αs f t)
      (famSite k αs f t) (famSite_containsX k αs f t) (famSite_containsS k αs f t) c.1 :=
  let z := Kummer.geometricPointOver _ c.1
  let h := VanishingCycles.exists_geometricPoint_strictHenselization_over_generic
    (famF k αs f t) (baseη k) (famι k αs f t) (famSetup k αs f t) (famSite k αs f t)
    (famSite_containsS k αs f t) z
  { z := z
    hz := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨p, hp⟩ => hp ▸ Kummer.geometricPointOver_apply _ _ p,
        fun h => ⟨default, by rw [Kummer.geometricPointOver_apply, h]⟩⟩
    t := h.choose
    e := h.choose_spec.choose
    he := h.choose_spec.choose_spec }

end PencilData
end LocalModel
end ChowlaDraft

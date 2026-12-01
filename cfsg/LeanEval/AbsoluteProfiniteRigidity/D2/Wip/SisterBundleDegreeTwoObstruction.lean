module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleSubgroupObstruction
public import Mathlib.GroupTheory.Exponent

@[expose] public section

/-!
# The degree-two cyclic-cover obstruction for the sister bundle

This file supplies the exceptional `d = 2` calculation in the final
argument of Section 7.  The two-fold cyclic cover has torsion order five,
whereas its own two-fold cover has torsion order forty-five and a quotient
`(Z/3)^2`.  The latter quotient cannot be a quotient of the former group.
-/

namespace Submission.SisterBundleDegreeTwoObstruction

open AbsoluteProfiniteRigidity.BianchiSurjectionReduction
open Submission.BianchiPresentationGenerators
open Submission.Section7SubgroupObstruction
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleMappingTorus

noncomputable section

/-- Full-rank lattice quotients are finite whenever the defining integral
matrix has nonzero determinant. -/
theorem torsionLattice_finite_of_det_ne_zero (d : ℕ)
    (hdet : (sisterMonodromy ^ d - 1).det ≠ 0) :
    Finite (TorsionLattice d) := by
  let f : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    Matrix.toLin' (sisterMonodromy ^ d - 1)
  apply Submodule.finiteQuotientOfFreeOfRankEq f.range
  apply LinearMap.finrank_range_of_inj
  apply LinearMap.ker_eq_bot.mp
  rw [← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot,
    LinearMap.det_toLin']
  exact hdet

theorem sisterMonodromy_sq_sub_one_det :
    (sisterMonodromy ^ 2 - 1).det = -5 := by
  rw [sisterMonodromy_pow_sub_one_det, sisterMonodromy_trace]
  norm_num [traceMagnitude, traceGap]

theorem sisterMonodromy_fourth_sub_one_det :
    (sisterMonodromy ^ 4 - 1).det = -45 := by
  rw [sisterMonodromy_pow_sub_one_det, sisterMonodromy_trace]
  norm_num [traceMagnitude, traceGap]

/-- The torsion in the abelianization of the degree-two cover has order five. -/
theorem torsionLattice_two_natCard : Nat.card (TorsionLattice 2) = 5 := by
  rw [torsionLattice_natCard 2]
  · rw [sisterMonodromy_sq_sub_one_det]
    norm_num
  · rw [sisterMonodromy_sq_sub_one_det]
    norm_num

/-- The torsion in the abelianization of the degree-four cover has order
forty-five. -/
theorem torsionLattice_four_natCard : Nat.card (TorsionLattice 4) = 45 := by
  rw [torsionLattice_natCard 4]
  · rw [sisterMonodromy_fourth_sub_one_det]
    norm_num
  · rw [sisterMonodromy_fourth_sub_one_det]
    norm_num

theorem torsionQuotient_two_finite : Finite (TorsionQuotient 2) := by
  exact @Finite.of_injective (TorsionQuotient 2) (TorsionLattice 2)
    (torsionLattice_finite_of_det_ne_zero 2 (by
      rw [sisterMonodromy_sq_sub_one_det]
      norm_num)) Multiplicative.toAdd Multiplicative.toAdd.injective

theorem torsionQuotient_four_finite : Finite (TorsionQuotient 4) := by
  exact @Finite.of_injective (TorsionQuotient 4) (TorsionLattice 4)
    (torsionLattice_finite_of_det_ne_zero 4 (by
      rw [sisterMonodromy_fourth_sub_one_det]
      norm_num)) Multiplicative.toAdd Multiplicative.toAdd.injective

theorem torsionQuotient_two_natCard : Nat.card (TorsionQuotient 2) = 5 := by
  calc
    Nat.card (TorsionQuotient 2) = Nat.card (TorsionLattice 2) :=
      Nat.card_congr Multiplicative.toAdd
    _ = 5 := torsionLattice_two_natCard

theorem torsionQuotient_four_natCard : Nat.card (TorsionQuotient 4) = 45 := by
  calc
    Nat.card (TorsionQuotient 4) = Nat.card (TorsionLattice 4) :=
      Nat.card_congr Multiplicative.toAdd
    _ = 45 := torsionLattice_four_natCard

/-- Evaluate an exponent-sum vector at the two images of the free generators. -/
def fibreLinearization {A : Type*} [AddCommGroup A]
    (q : FibreGroup →* Multiplicative A) : (Fin 2 → ℤ) →+ A where
  toFun v := v 0 • (q fibreGeneratorA).toAdd +
    v 1 • (q fibreGeneratorB).toAdd
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, add_zsmul]
    abel

/-- Every homomorphism from the rank-two free fibre to a commutative group
factors through the exponent-sum map. -/
theorem fibreHom_eq_linearization {A : Type*} [AddCommGroup A]
    (q : FibreGroup →* Multiplicative A) :
    q = (AddMonoidHom.toMultiplicative (fibreLinearization q)).comp
      fibreExponent := by
  apply FreeGroup.ext_hom
  intro i
  apply Multiplicative.toAdd.injective
  fin_cases i <;>
    simp [fibreLinearization, fibreExponent, fibreGeneratorA,
      fibreGeneratorB]

theorem fibreHom_apply_linearization {A : Type*} [AddCommGroup A]
    (q : FibreGroup →* Multiplicative A) (x : FibreGroup) :
    (q x).toAdd = fibreLinearization q (fibreExponent x).toAdd := by
  have h := DFunLike.congr_fun (fibreHom_eq_linearization q) x
  exact congrArg Multiplicative.toAdd h

/-- Commutativity of the target forces the fibre restriction of a mapping
torus homomorphism to be fixed by the monodromy. -/
theorem fibreRestriction_fixed {A : Type*} [AddCommGroup A]
    (d : ℕ) (q : CyclicCoverGroup d →* Multiplicative A) :
    (q.comp SemidirectProduct.inl).comp
        (sisterMonodromyAut ^ d).toMonoidHom =
      q.comp SemidirectProduct.inl := by
  apply FreeGroup.ext_hom
  intro i
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hrel := SemidirectProduct.inl_aut
    (φ := zpowersHom (MulAut FibreGroup) (sisterMonodromyAut ^ d))
    g (FreeGroup.of i)
  have haction :
      (zpowersHom (MulAut FibreGroup) (sisterMonodromyAut ^ d)) g =
        sisterMonodromyAut ^ d := by
    simp [g, zpowersHom_apply]
  rw [haction] at hrel
  have h := congrArg q hrel
  change q (SemidirectProduct.inl
      ((sisterMonodromyAut ^ d) (FreeGroup.of i))) =
    q (SemidirectProduct.inl (FreeGroup.of i))
  calc
    q (SemidirectProduct.inl
        ((sisterMonodromyAut ^ d) (FreeGroup.of i))) =
        q (SemidirectProduct.inr g) *
          q (SemidirectProduct.inl (FreeGroup.of i)) *
            (q (SemidirectProduct.inr g))⁻¹ := by
      simpa only [MonoidHom.map_mul, MonoidHom.map_inv] using h
    _ = q (SemidirectProduct.inl (FreeGroup.of i)) *
          q (SemidirectProduct.inr g) *
            (q (SemidirectProduct.inr g))⁻¹ := by
      rw [mul_comm (q (SemidirectProduct.inr g))]
    _ = q (SemidirectProduct.inl (FreeGroup.of i)) := by
      rw [mul_inv_cancel_right]

theorem fibreLinearization_monodromy_fixed
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A) (v : Fin 2 → ℤ) :
    fibreLinearization (q.comp SemidirectProduct.inl)
        (Matrix.toLin' (sisterMonodromy ^ d) v) =
      fibreLinearization (q.comp SemidirectProduct.inl) v := by
  let qF : FibreGroup →* Multiplicative A :=
    q.comp SemidirectProduct.inl
  let x : FibreGroup := fibreWord v
  have hleft := fibreHom_apply_linearization qF
    ((sisterMonodromyAut ^ d) x)
  have hright := fibreHom_apply_linearization qF x
  have hfix := DFunLike.congr_fun (fibreRestriction_fixed d q) x
  change qF ((sisterMonodromyAut ^ d) x) = qF x at hfix
  rw [fibreExponent_sisterMonodromyAut_pow_apply,
    fibreExponent_fibreWord] at hleft
  rw [fibreExponent_fibreWord] at hright
  have hfixAdd :
      (qF ((sisterMonodromyAut ^ d) x)).toAdd = (qF x).toAdd :=
    congrArg Multiplicative.toAdd hfix
  exact Eq.trans (Eq.trans hleft.symm hfixAdd) hright

/-- The elementary abelian quotient `(Z/3)^2` detecting the degree-two
exception. -/
abbrev DegreeTwoObstructionQuotient :=
  Multiplicative (Fin 2 → ZMod 3)

/-- Reduction of the fibre exponent sums modulo three. -/
def fibreModThreeHom : FibreGroup →* DegreeTwoObstructionQuotient :=
  FreeGroup.lift (fun i ↦ Multiplicative.ofAdd (Pi.single i 1))

theorem fibreModThreeHom_apply (x : FibreGroup) :
    (fibreModThreeHom x).toAdd =
      fun i ↦ ((fibreExponent x).toAdd i : ZMod 3) := by
  rw [fibreHom_apply_linearization]
  ext i
  fin_cases i <;>
    simp [fibreLinearization, fibreModThreeHom, fibreGeneratorA,
      fibreGeneratorB]

theorem fibreModThreeHom_surjective : Function.Surjective fibreModThreeHom := by
  intro y
  choose v hv using fun i ↦ ZMod.intCast_surjective (y.toAdd i)
  refine ⟨fibreWord v, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [fibreModThreeHom_apply, fibreExponent_fibreWord]
  funext i
  exact hv i

theorem fibreModThreeHom_sisterMonodromyAut_fourth :
    fibreModThreeHom.comp (sisterMonodromyAut ^ 4).toMonoidHom =
      fibreModThreeHom := by
  apply FreeGroup.ext_hom
  intro i
  apply Multiplicative.toAdd.injective
  change (fibreModThreeHom
      ((sisterMonodromyAut ^ 4) (FreeGroup.of i))).toAdd =
    (fibreModThreeHom (FreeGroup.of i)).toAdd
  rw [fibreModThreeHom_apply, fibreModThreeHom_apply,
    fibreExponent_sisterMonodromyAut_pow_apply]
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [fibreExponent, sisterMonodromy, Matrix.mulVec,
      Matrix.mul_apply, Fin.sum_univ_two, Pi.single_apply, pow_succ] <;>
    decide

theorem fibreModThreeHom_sisterMonodromyAut_fourth_zpow
    (n : ℤ) (x : FibreGroup) :
    fibreModThreeHom (((sisterMonodromyAut ^ 4) ^ n) x) =
      fibreModThreeHom x := by
  have hbase (z : FibreGroup) :
      fibreModThreeHom ((sisterMonodromyAut ^ 4) z) =
        fibreModThreeHom z := by
    exact DFunLike.congr_fun
      fibreModThreeHom_sisterMonodromyAut_fourth z
  have hinv (z : FibreGroup) :
      fibreModThreeHom ((sisterMonodromyAut ^ 4)⁻¹ z) =
        fibreModThreeHom z := by
    have h := hbase ((sisterMonodromyAut ^ 4)⁻¹ z)
    simpa using h.symm
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
      rw [zpow_add_one]
      change fibreModThreeHom
          (((sisterMonodromyAut ^ 4) ^ (n : ℤ))
            ((sisterMonodromyAut ^ 4) x)) = _
      rw [ih, hbase]
  | pred n ih =>
      rw [zpow_sub_one]
      change fibreModThreeHom
          (((sisterMonodromyAut ^ 4) ^ (-(n : ℤ)))
            ((sisterMonodromyAut ^ 4)⁻¹ x)) = _
      rw [ih, hinv]

theorem fibreModThreeCompatibility (g : Multiplicative ℤ) :
    fibreModThreeHom.comp
        ((zpowersHom (MulAut FibreGroup)
          (sisterMonodromyAut ^ 4)) g).toMonoidHom =
      (MulAut.conj
        ((1 : Multiplicative ℤ →* DegreeTwoObstructionQuotient) g)).toMonoidHom.comp
          fibreModThreeHom := by
  apply FreeGroup.ext_hom
  intro i
  rw [MonoidHom.comp_apply, zpowersHom_apply]
  calc
    fibreModThreeHom
        (((sisterMonodromyAut ^ 4) ^ g.toAdd) (FreeGroup.of i)) =
      fibreModThreeHom (FreeGroup.of i) :=
        fibreModThreeHom_sisterMonodromyAut_fourth_zpow
          g.toAdd (FreeGroup.of i)
    _ = ((MulAut.conj
        ((1 : Multiplicative ℤ →* DegreeTwoObstructionQuotient) g)).toMonoidHom.comp
          fibreModThreeHom) (FreeGroup.of i) := by simp

/-- The canonical surjection from the degree-four cyclic cover onto
`(Z/3)^2`. -/
def degreeFourModThreeHom :
    CyclicCoverGroup 4 →* DegreeTwoObstructionQuotient :=
  SemidirectProduct.lift fibreModThreeHom 1 fibreModThreeCompatibility

theorem degreeFourModThreeHom_surjective :
    Function.Surjective degreeFourModThreeHom := by
  intro y
  obtain ⟨x, hx⟩ := fibreModThreeHom_surjective y
  refine ⟨SemidirectProduct.inl x, ?_⟩
  simpa [degreeFourModThreeHom] using hx

theorem degreeTwoObstructionQuotient_natCard :
    Nat.card DegreeTwoObstructionQuotient = 9 := by
  calc
    Nat.card DegreeTwoObstructionQuotient =
        Nat.card (Fin 2 → ZMod 3) := Nat.card_congr Multiplicative.toAdd
    _ = 9 := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; norm_num

theorem degreeTwoObstructionQuotient_cube (x : DegreeTwoObstructionQuotient) :
    x ^ 3 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  calc
    (x ^ 3).toAdd i =
        x.toAdd i + x.toAdd i + x.toAdd i := by
      simp [pow_succ]
    _ = (3 : ZMod 3) * x.toAdd i := by ring
    _ = 0 := by
      have hthree : (3 : ZMod 3) = 0 := by decide
      rw [hthree, zero_mul]
    _ = (1 : DegreeTwoObstructionQuotient).toAdd i := rfl

theorem degreeTwoObstructionQuotient_not_isCyclic :
    ¬ IsCyclic DegreeTwoObstructionQuotient := by
  intro hcyclic
  letI : IsCyclic DegreeTwoObstructionQuotient := hcyclic
  obtain ⟨g, hg⟩ :=
    IsCyclic.exists_ofOrder_eq_natCard
      (α := DegreeTwoObstructionQuotient)
  have hdvd : orderOf g ∣ 3 :=
    orderOf_dvd_of_pow_eq_one (degreeTwoObstructionQuotient_cube g)
  rw [hg, degreeTwoObstructionQuotient_natCard] at hdvd
  norm_num at hdvd

/-- The fibre of the degree-two mapping torus is killed by every map to
`(Z/3)^2`: modulo three, `φ²-I` is invertible. -/
theorem degreeTwo_fibreRestriction_modThree_eq_one
    (q : CyclicCoverGroup 2 →* DegreeTwoObstructionQuotient) :
    q.comp SemidirectProduct.inl = 1 := by
  let qF : FibreGroup →* DegreeTwoObstructionQuotient :=
    q.comp SemidirectProduct.inl
  have h0 := fibreLinearization_monodromy_fixed 2 q (Pi.single 0 1)
  have h1 := fibreLinearization_monodromy_fixed 2 q (Pi.single 1 1)
  have h0' :
      (8 : ℤ) • (qF fibreGeneratorA).toAdd +
          (3 : ℤ) • (qF fibreGeneratorB).toAdd =
        (qF fibreGeneratorA).toAdd := by
    simpa [qF, fibreLinearization, sisterMonodromy, Matrix.mulVec,
      Matrix.mul_apply, Fin.sum_univ_two, Pi.single_apply, pow_succ] using h0
  have h1' :
      (-3 : ℤ) • (qF fibreGeneratorA).toAdd +
          (-1 : ℤ) • (qF fibreGeneratorB).toAdd =
        (qF fibreGeneratorB).toAdd := by
    simpa [qF, fibreLinearization, sisterMonodromy, Matrix.mulVec,
      Matrix.mul_apply, Fin.sum_univ_two, Pi.single_apply, pow_succ] using h1
  have ha : (qF fibreGeneratorA).toAdd = 0 := by
    funext i
    change (qF fibreGeneratorA).toAdd i = (0 : ZMod 3)
    have hi := congrFun h0' i
    simp only [Pi.add_apply, Pi.smul_apply] at hi
    simp only [zsmul_eq_mul] at hi
    have hi' : (2 : ZMod 3) * (qF fibreGeneratorA).toAdd i =
        (qF fibreGeneratorA).toAdd i := by
      have height : ((8 : ℤ) : ZMod 3) = 2 := by decide
      have hthree : ((3 : ℤ) : ZMod 3) = 0 := by decide
      simpa only [height, hthree, zero_mul, add_zero] using hi
    linear_combination hi'
  have hb : (qF fibreGeneratorB).toAdd = 0 := by
    funext i
    change (qF fibreGeneratorB).toAdd i = (0 : ZMod 3)
    have hi := congrFun h1' i
    simp only [Pi.add_apply, Pi.smul_apply] at hi
    simp only [zsmul_eq_mul] at hi
    have hneg : -(qF fibreGeneratorB).toAdd i =
        (qF fibreGeneratorB).toAdd i := by
      have hnegthree : ((-3 : ℤ) : ZMod 3) = 0 := by decide
      have hnegone : ((-1 : ℤ) : ZMod 3) = -1 := by decide
      simpa only [hnegthree, hnegone, zero_mul, neg_one_mul,
        zero_add] using hi
    have hi' : (2 : ZMod 3) * (qF fibreGeneratorB).toAdd i =
        (qF fibreGeneratorB).toAdd i := by
      calc
        (2 : ZMod 3) * (qF fibreGeneratorB).toAdd i =
            (-1 : ZMod 3) * (qF fibreGeneratorB).toAdd i := by
          have : (2 : ZMod 3) = -1 := by decide
          rw [this]
        _ = -(qF fibreGeneratorB).toAdd i := by ring
        _ = (qF fibreGeneratorB).toAdd i := hneg
    linear_combination hi'
  apply FreeGroup.ext_hom
  intro i
  apply Multiplicative.toAdd.injective
  fin_cases i
  · exact ha
  · exact hb

theorem hom_eq_base_comp_rightHom
    {A : Type*} [AddCommGroup A] (d : ℕ)
    (q : CyclicCoverGroup d →* Multiplicative A)
    (hfibre : q.comp SemidirectProduct.inl = 1) :
    q = (q.comp SemidirectProduct.inr).comp
      SemidirectProduct.rightHom := by
  apply SemidirectProduct.hom_ext
  · rw [hfibre]
    ext x
    simp
  · ext x
    simp

/-- There is no epimorphism from the degree-two cyclic cover to `(Z/3)^2`. -/
theorem not_exists_surjective_degreeTwo_modThreeHom :
    ¬ ∃ q : CyclicCoverGroup 2 →* DegreeTwoObstructionQuotient,
      Function.Surjective q := by
  rintro ⟨q, hq⟩
  let qBase : Multiplicative ℤ →* DegreeTwoObstructionQuotient :=
    q.comp SemidirectProduct.inr
  have hfactor : q = qBase.comp SemidirectProduct.rightHom :=
    hom_eq_base_comp_rightHom 2 q
      (degreeTwo_fibreRestriction_modThree_eq_one q)
  have hqBase : Function.Surjective qBase := by
    intro y
    obtain ⟨x, hx⟩ := hq y
    refine ⟨SemidirectProduct.rightHom x, ?_⟩
    have := DFunLike.congr_fun hfactor x
    exact this.symm.trans hx
  have hcyclic : IsCyclic DegreeTwoObstructionQuotient :=
    isCyclic_of_surjective qBase hqBase
  exact degreeTwoObstructionQuotient_not_isCyclic hcyclic

/-- The paper's exceptional step: the degree-two cyclic cover cannot
surject onto its own degree-two cover (the degree-four cyclic cover). -/
theorem not_surjective_degreeTwo_to_degreeFour
    (r : CyclicCoverGroup 2 →* CyclicCoverGroup 4) :
    ¬ Function.Surjective r := by
  intro hr
  apply not_exists_surjective_degreeTwo_modThreeHom
  exact ⟨degreeFourModThreeHom.comp r,
    degreeFourModThreeHom_surjective.comp hr⟩

/-- Already at degree two, the canonical order-five abelian quotient is a
new finite quotient relative to the ambient Eisenstein Bianchi group. -/
theorem hasNewFiniteQuotient_of_surjective_cyclicCover_two
    (L : Subgroup PSL3) (r : L →* CyclicCoverGroup 2)
    (hr : Function.Surjective r) : HasNewFiniteQuotient L := by
  letI : Finite (TorsionQuotient 2) := torsionQuotient_two_finite
  have hnontrivial : Nontrivial (TorsionQuotient 2) :=
    (@Finite.one_lt_card_iff_nontrivial (TorsionQuotient 2) inferInstance).mp
      (by rw [torsionQuotient_two_natCard]; norm_num)
  apply hasNewFiniteQuotient_of_finite_commutative_quotient L
    ((cyclicCoverTorsionHom 2).comp r)
    ((cyclicCoverTorsionHom_surjective 2).comp hr)
  rw [torsionQuotient_two_natCard]
  norm_num

theorem hasNewFiniteQuotient_of_cyclicCover_two_mulEquiv
    (L : Subgroup PSL3) (e : L ≃* CyclicCoverGroup 2) :
    HasNewFiniteQuotient L :=
  hasNewFiniteQuotient_of_surjective_cyclicCover_two L e.toMonoidHom
    e.surjective

end

end Submission.SisterBundleDegreeTwoObstruction

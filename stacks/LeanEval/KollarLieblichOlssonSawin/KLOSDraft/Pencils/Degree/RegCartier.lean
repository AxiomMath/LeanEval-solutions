module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.PencilLocal
public import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# Weil divisors are Cartier at regular points

At a regular point `x` the local ring `𝒪_{X,x}` is a UFD, so every height-one prime is principal;
the codimension-one points `y` specializing to `x` correspond to height-one primes `p_y` of
`𝒪_{X,x}`, and `∏ π_y ^ D(y)` is a local equation of `D`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.RegC

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The algebra structure `𝒪_{X,x} → 𝒪_{X,y}` for `y ⤳ x`. -/
abbrev stAlg {x y : X} (h : y ⤳ x) : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
  (X.presheaf.stalkSpecializes h).hom.toAlgebra

/-- The height-one prime of `𝒪_{X,x}` attached to a generization `y ⤳ x`. -/
def pY {x y : X} (h : y ⤳ x) : Ideal (X.presheaf.stalk x) :=
  (IsLocalRing.maximalIdeal (X.presheaf.stalk y)).comap (X.presheaf.stalkSpecializes h).hom

instance pY_isPrime {x y : X} (h : y ⤳ x) : (pY h).IsPrime :=
  Ideal.comap_isPrime _ _

theorem isLoc {x y : X} (h : y ⤳ x) :
    letI := stAlg h
    IsLocalization.AtPrime (X.presheaf.stalk y) (pY h) :=
  Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h

theorem height_pY {x y : X} (h : y ⤳ x) (hy : coheight y = 1) : (pY h).height = 1 := by
  letI := stAlg h
  haveI := isLoc h
  have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height (pY h) (X.presheaf.stalk y)
  rw [ringKrullDim_stalk_eq_coheight, hy] at h1
  have h2 : (((pY h).height : ℕ∞) : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) := h1.symm
  exact WithBot.coe_injective h2

theorem ord_eq_zero_of_notMem {x y : X} (h : y ⤳ x) (hy : coheight y = 1)
    {r : X.presheaf.stalk x} (hr : r ∉ pY h) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField r) y = 0 := by
  have hu : IsUnit (X.presheaf.stalkSpecializes h r) := by
    by_contra hnu
    exact hr ((IsLocalRing.mem_maximalIdeal _).2 hnu)
  have : Ring.KrullDimLE 1 (X.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  rw [show algebraMap (X.presheaf.stalk x) X.functionField r =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.stalkSpecializes h r) from
    (Scheme.algebraMap_stalkSpecializes h r).symm, Scheme.ord_eq_ordHom_of_coheight_eq_one hy]
  have h1 := Ring.ordFrac_of_isUnit (K := X.functionField) hu
  change Multiplicative.toAdd (WithZero.unzeroD 1 (Ring.ordFrac (X.presheaf.stalk y) _)) = 0
  rw [h1]
  simp

theorem ord_eq_one_of_span {x y : X} (h : y ⤳ x) (hy : coheight y = 1)
    {π : X.presheaf.stalk x} (hπ0 : π ≠ 0) (hπ : pY h = Ideal.span {π}) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField π) y = 1 := by
  letI := stAlg h
  haveI := isLoc h
  set s : X.presheaf.stalk y := X.presheaf.stalkSpecializes h π with hs
  have hs0 : s ≠ 0 := fun h0 =>
    hπ0 (Scheme.stalkSpecializes_injective h (by rw [map_zero]; exact h0))
  have hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk y) = Ideal.span {s} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (pY h) (X.presheaf.stalk y), hπ,
      Ideal.map_span, Set.image_singleton]
    rfl
  have hord : Ring.ord (X.presheaf.stalk y) s = 1 := by
    rw [Ring.ord, Module.length_eq_one_iff]
    have : (Ideal.span {s}).IsMaximal := hmax ▸ IsLocalRing.maximalIdeal.isMaximal _
    rw [isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
      (S := X.presheaf.stalk y ⧸ Ideal.span {s}) Ideal.Quotient.mk_surjective]
    let := Ideal.Quotient.field (Ideal.span {s})
    exact instIsSimpleModule _
  have : Ring.KrullDimLE 1 (X.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  rw [show algebraMap (X.presheaf.stalk x) X.functionField π =
      algebraMap (X.presheaf.stalk y) X.functionField s from
    (Scheme.algebraMap_stalkSpecializes h π).symm, Scheme.ord_eq_ordHom_of_coheight_eq_one hy]
  change Multiplicative.toAdd (WithZero.unzeroD 1 (Ring.ordFrac (X.presheaf.stalk y) _)) = 1
  rw [Ring.ordFrac_eq_ord _ hs0, Ring.ordMonoidWithZeroHom_eq_coe _
    (mem_nonZeroDivisors_iff_ne_zero.2 hs0) (n := 1) (by simpa using hord)]
  simp

theorem eq_of_pY_eq {x y y' : X} (h : y ⤳ x) (h' : y' ⤳ x) (e : pY h = pY h') : y = y' := by
  have key : ∀ (z : X) (hz : z ⤳ x), X.fromSpecStalk x
      (Spec.map (X.presheaf.stalkSpecializes hz) (IsLocalRing.closedPoint (X.presheaf.stalk z) : Spec (X.presheaf.stalk z))) = z := by
    intro z hz
    have hc := Scheme.Hom.comp_apply (Spec.map (X.presheaf.stalkSpecializes hz))
      (X.fromSpecStalk x) (IsLocalRing.closedPoint (X.presheaf.stalk z) : Spec (X.presheaf.stalk z))
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk hz] at hc
    exact hc.symm.trans Scheme.fromSpecStalk_closedPoint
  rw [← key y h, ← key y' h']
  congr 1
  exact PrimeSpectrum.ext e

theorem exists_gen {x : X} [UniqueFactorizationMonoid (X.presheaf.stalk x)] {y : X} (h : y ⤳ x)
    (hy : coheight y = 1) : ∃ π : X.presheaf.stalk x, pY h = Ideal.span {π} ∧ Prime π := by
  have hpr : (pY h).IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (height_pY h hy)
  have hne : pY h ≠ ⊥ := Ideal.ne_bot_of_height_eq_one (height_pY h hy)
  refine ⟨Submodule.IsPrincipal.generator (pY h), (Ideal.span_singleton_generator _).symm, ?_⟩
  have hg0 : Submodule.IsPrincipal.generator (pY h) ≠ 0 := fun h0 => hne (by
    rw [← Ideal.span_singleton_generator (pY h), h0, Ideal.span_singleton_eq_bot.2 rfl])
  rw [← Ideal.span_singleton_prime hg0, Ideal.span_singleton_generator]
  exact pY_isPrime h

theorem ord_zpow {f : X.functionField} (hf : f ≠ 0) (n : ℤ) (z : X) :
    X.ord (f ^ n) z = n * X.ord f z := by
  induction n using Int.induction_on with
  | zero => simp [ord_one]
  | succ n ih =>
    rw [zpow_add_one₀ hf, Scheme.ord_mul (zpow_ne_zero _ hf) hf, ih]; ring
  | pred n ih =>
    rw [zpow_sub_one₀ hf, Scheme.ord_mul (zpow_ne_zero _ hf) (inv_ne_zero hf), ih, ord_inv hf]
    ring

theorem ord_prod {ι : Type*} (s : Finset ι) (f : ι → X.functionField)
    (hf : ∀ i ∈ s, f i ≠ 0) (z : X) :
    X.ord (∏ i ∈ s, f i) z = ∑ i ∈ s, X.ord (f i) z := by
  revert hf
  refine Finset.induction_on s (fun _ => by simp [ord_one]) ?_
  intro a s ha ih hf
  rw [Finset.prod_insert ha, Finset.sum_insert ha,
    Scheme.ord_mul (hf a (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
    ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem isCartierAt_of_isRegPt {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {D : Div X} (hD : D.IsFin) {x : X} (hx : IsRegPt x) : IsCartierAt D x := by
  haveI : IsRegularLocalRing (X.presheaf.stalk x) := hx
  haveI : UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    KLOS.Abh.PL.uniqueFactorizationMonoid_of_isRegularLocalRing _
  have hsp : ∀ y : CodimOne X, x ∈ closure {y.1} → y.1 ⤳ x :=
    fun y hy => specializes_iff_mem_closure.2 hy
  have hex : ∀ (y : CodimOne X) (hy : x ∈ closure {y.1}),
      ∃ π : X.presheaf.stalk x, pY (hsp y hy) = Ideal.span {π} ∧ Prime π :=
    fun y hy => exists_gen (hsp y hy) y.2
  choose! π hπ using hex
  let S : Finset (CodimOne X) :=
    (Set.Finite.toFinset (show (Function.support D).Finite from hD)).filter
      (fun y => x ∈ closure {y.1})
  let t : CodimOne X → X.functionField := fun y => algebraMap (X.presheaf.stalk x) _ (π y)
  have t_ne : ∀ y ∈ S, t y ≠ 0 := by
    intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    exact fun h0 => (hπ y hy').2.ne_zero
      ((IsFractionRing.injective (X.presheaf.stalk x) X.functionField)
        (by rw [map_zero]; exact h0))
  refine ⟨∏ y ∈ S, t y ^ D y, Finset.prod_ne_zero_iff.2 fun y hy => zpow_ne_zero _ (t_ne y hy),
    fun y₀ hy₀ => ?_⟩
  have ev : ∀ y ∈ S, X.ord (t y) y₀.1 = if y = y₀ then 1 else 0 := by
    intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    by_cases hyy : y = y₀
    · subst hyy
      rw [if_pos rfl]
      exact ord_eq_one_of_span (hsp y hy') y.2 (hπ y hy').2.ne_zero (hπ y hy').1
    · rw [if_neg hyy]
      refine ord_eq_zero_of_notMem (hsp y₀ hy₀) y₀.2 (r := π y) ?_
      intro hmem
      rw [(hπ y₀ hy₀).1, Ideal.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      rcases (hπ y hy').2.irreducible.isUnit_or_isUnit hc with hu | hu
      · exact (hπ y₀ hy₀).2.not_unit hu
      · apply hyy
        have h1 : pY (hsp y hy') = pY (hsp y₀ hy₀) := by
          rw [(hπ y hy').1, (hπ y₀ hy₀).1, hc]
          exact Ideal.span_singleton_mul_right_unit hu _
        exact Subtype.ext (eq_of_pY_eq (hsp y hy') (hsp y₀ hy₀) h1)
  rw [ord_prod S _ (fun y hy => zpow_ne_zero _ (t_ne y hy)),
    Finset.sum_congr rfl (fun y hy => by rw [ord_zpow (t_ne y hy), ev y hy])]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · by_contra hne
    exact hmem (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 (Ne.symm hne), hy₀⟩)

end KLOS.RegC

end

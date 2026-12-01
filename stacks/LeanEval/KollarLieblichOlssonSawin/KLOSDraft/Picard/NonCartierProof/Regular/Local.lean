module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.HyperplaneVal

set_option maxSynthPendingDepth 3

/-!
# `𝒪_{X,y}` is the localization of `𝒪_{X,x}` at a prime, for `y ⤳ x`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical IsLocalRing

universe u

namespace KLOS.NCP

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The specialization map `𝒪_{X,x} → 𝒪_{X,y}` for `y ⤳ x`. -/
def phi {x y : X} (h : y ⤳ x) : X.presheaf.stalk x →+* X.presheaf.stalk y :=
  (X.presheaf.stalkSpecializes h).hom

/-- The prime `P_y ⊂ 𝒪_{X,x}`. -/
def qid {x y : X} (h : y ⤳ x) : Ideal (X.presheaf.stalk x) :=
  (maximalIdeal (X.presheaf.stalk y)).comap (phi h)

instance {x y : X} (h : y ⤳ x) : (qid h).IsPrime := Ideal.comap_isPrime _ _

theorem alg_phi {x y : X} (h : y ⤳ x) (a : X.presheaf.stalk x) :
    algebraMap (X.presheaf.stalk y) X.functionField (phi h a) =
      algebraMap (X.presheaf.stalk x) X.functionField a :=
  algebraMap_stalkSpecializes h a

theorem phi_injective {x y : X} (h : y ⤳ x) : Function.Injective (phi h) := by
  intro a b hab
  have := congrArg (algebraMap (X.presheaf.stalk y) X.functionField) hab
  rw [alg_phi, alg_phi] at this
  exact IsFractionRing.injective (X.presheaf.stalk x) X.functionField this

theorem isUnit_phi_iff {x y : X} (h : y ⤳ x) (a : X.presheaf.stalk x) :
    IsUnit (phi h a) ↔ a ∉ qid h := by
  rw [qid, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

/-- Every element of `𝒪_{X,y}` is a fraction `φ r / φ s` with `s ∉ P_y`. -/
theorem stalk_surj {x y : X} (h : y ⤳ x) (b : X.presheaf.stalk y) :
    ∃ r s : X.presheaf.stalk x, s ∉ qid h ∧ b * phi h s = phi h r := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hyU : y ∈ U := h.mem_open U.2 hxU
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hyU⟩ : U)
  haveI := hU.isLocalization_stalk ⟨y, hyU⟩
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj
    (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl b
  have key : ∀ t : Γ(X, U), phi h (X.presheaf.germ U x hxU t) = X.presheaf.germ U y hyU t := by
    intro t
    exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
  have hs : phi h (X.presheaf.germ U x hxU s) = algebraMap Γ(X, U) (X.presheaf.stalk y) s := by
    rw [key]; rfl
  refine ⟨X.presheaf.germ U x hxU r, X.presheaf.germ U x hxU s, ?_, ?_⟩
  · rw [← isUnit_phi_iff, hs]
    exact IsLocalization.map_units (X.presheaf.stalk y) s
  · rw [hs, key]
    exact hrs

theorem ring_ord_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] {a : R}
    (ha : Ideal.span {a} = maximalIdeal R) : Ring.ord R a = 1 := by
  rw [Ring.ord, ha]
  exact Module.length_eq_one_iff.2 (isSimpleModule_iff_quot_maximal.2 ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩)

/-- The point of `Spec 𝒪_{X,x}` corresponding to `y ⤳ x`. -/
def pt {x y : X} (h : y ⤳ x) : Spec (X.presheaf.stalk x) :=
  (Spec.map (X.presheaf.stalkSpecializes h)) (closedPoint (X.presheaf.stalk y))

theorem pt_asIdeal {x y : X} (h : y ⤳ x) : (pt h).asIdeal = qid h := rfl

theorem fromSpecStalk_pt {x y : X} (h : y ⤳ x) : X.fromSpecStalk x (pt h) = y := by
  change (Spec.map (X.presheaf.stalkSpecializes h) ≫ X.fromSpecStalk x) (closedPoint _) = y
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.fromSpecStalk_closedPoint]

theorem qid_injective {x y y' : X} (h : y ⤳ x) (h' : y' ⤳ x) (e : qid h = qid h') : y = y' := by
  rw [← fromSpecStalk_pt h, ← fromSpecStalk_pt h']
  congr 1
  exact PrimeSpectrum.ext e

theorem qid_height {x y : X} (h : y ⤳ x) (hy : coheight y = 1) : (qid h).height = 1 := by
  let g := X.fromSpecStalk x
  have hemb : Topology.IsEmbedding g := g.isEmbedding
  have hmono : StrictMono g := by
    intro u v huv
    refine lt_of_le_not_ge (huv.le.map g.continuous) fun h ↦ huv.not_ge ?_
    exact hemb.isInducing.specializes_iff.mp h
  have hy' : coheight (g (pt h)) = 1 := by rw [fromSpecStalk_pt]; exact hy
  rw [← Order.coheight_eq_of_strictMono g hmono, ← idealHeight_eq_coheight] at hy'
  · exact hy'
  · intro u v huv
    have hgu : g u ⤳ x := by
      have : g u ∈ Set.range g := ⟨u, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have hv : v ⤳ g u := huv.le
    have hv' : v ⤳ x := Specializes.trans hv hgu
    have : v ∈ Set.range g := by rwa [Scheme.range_fromSpecStalk]
    obtain ⟨w, rfl⟩ := this
    refine ⟨w, lt_of_le_not_ge ?_ fun h ↦ huv.not_ge (h.map g.continuous), rfl⟩
    exact hemb.isInducing.specializes_iff.mp huv.le

theorem ord_eq_one_of_qid_span {x y : X} (h : y ⤳ x) (hy : coheight y = 1)
    {π : X.presheaf.stalk x} (hπ : π ≠ 0) (hq : qid h = Ideal.span {π}) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField π) y = 1 := by
  have hspan : Ideal.span {phi h π} = maximalIdeal (X.presheaf.stalk y) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have : π ∈ qid h := hq ▸ Ideal.subset_span rfl
      exact this
    · intro b hb
      obtain ⟨r, s, hs, hbs⟩ := stalk_surj h b
      have hu : IsUnit (phi h s) := (isUnit_phi_iff h s).2 hs
      have hr : r ∈ qid h := by
        show phi h r ∈ maximalIdeal (X.presheaf.stalk y)
        rw [← hbs]; exact Ideal.mul_mem_right _ _ hb
      rw [hq, Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      rw [Ideal.mem_span_singleton]
      refine ⟨phi h c * ↑hu.unit⁻¹, ?_⟩
      have : b = b * phi h s * ↑hu.unit⁻¹ := by
        rw [mul_assoc, hu.mul_val_inv]; simp
      rw [this, hbs, map_mul]; ring
  have hne : phi h π ≠ 0 := fun h0 => hπ (phi_injective h (by simpa using h0))
  rw [← alg_phi h π, ord_algebraMap hy hne, ring_ord_maximalIdeal _ hspan]
  simp

end KLOS.NCP

end

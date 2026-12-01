module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Algebra
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic

set_option maxSynthPendingDepth 3

/-!
# Glue1: proofs of four statements of `Glue.lean` (worker bpt-glue1)

Same statements as in `Glue.lean`, in namespace `KLOS.Link.Res.BP1`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Stacks.Ample KLOS.Bertini KLOS.Link

universe u

namespace KLOS.Link.Res.BP1

variable {X : Scheme.{u}}

theorem stalkMap_subschemeι_surjective (I : X.IdealSheafData) (z : I.subscheme) :
    Function.Surjective (I.subschemeι.stalkMap z).hom :=
  I.subschemeι.stalkMap_surjective z

theorem ker_stalkMap_subschemeι (I : X.IdealSheafData) (z : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap z).hom = IdealSheafData.stalk I (I.subschemeι z) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (I.subschemeι z))
      isOpen_univ
  let U' : X.affineOpens := ⟨U, hU⟩
  rw [IdealSheafData.stalk_eq_map_germ I (I.subschemeι z) U' hxU]
  ext y
  constructor
  · intro hy
    let f := I.subschemeι
    have hz : z ∈ f ⁻¹ᵁ U := hxU
    letI := X.presheaf.algebra_section_stalk ⟨f z, hxU⟩
    haveI := U'.2.isLocalization_stalk ⟨f z, hxU⟩
    obtain ⟨⟨a, s⟩, hs⟩ :=
      IsLocalization.surj (U'.2.primeIdealOf ⟨f z, hxU⟩).asIdeal.primeCompl y
    have hgerm : ∀ a, algebraMap Γ(X, U) (X.presheaf.stalk (f z)) a =
        (X.presheaf.germ U (f z) hxU).hom a := fun a => rfl
    have hy' : (f.stalkMap z).hom y = 0 := hy
    have h0 : (f.stalkMap z).hom ((X.presheaf.germ U (f z) hxU).hom a) = 0 := by
      rw [← hgerm, ← hs, map_mul, hy', zero_mul]
    rw [Scheme.Hom.germ_stalkMap_apply] at h0
    obtain ⟨W, hzW, iW, iV, hW⟩ := I.subscheme.presheaf.germ_eq z hz hz (f.app U a) 0
      (by rw [h0]; exact (map_zero _).symm)
    obtain ⟨W', hW'o, hW'eq⟩ := f.isEmbedding.isInducing.isOpen_iff.mp W.2
    have hfzW : f z ∈ (⟨W', hW'o⟩ : X.Opens) := by
      show f z ∈ W'
      rw [← Set.mem_preimage, hW'eq]; exact hzW
    obtain ⟨g, hgW, hxg⟩ := U'.2.exists_basicOpen_le (V := ⟨W', hW'o⟩) ⟨f z, hfzW⟩ hxU
    let D : X.affineOpens := X.affineBasicOpen g
    have hDU : (D : X.Opens) ≤ U := X.basicOpen_le g
    have hxD : f z ∈ D.1 := hxg
    let aD : Γ(X, D.1) := (X.presheaf.map (homOfLE hDU).op).hom a
    have hDW : f ⁻¹ᵁ D.1 ≤ W := by
      intro w hw
      have : f w ∈ (D : Set X) := hw
      have h2 : f w ∈ W' := hgW this
      have h3 : w ∈ f ⁻¹' W' := h2
      rw [hW'eq] at h3
      exact h3
    have hkD : (f.app D.1).hom aD = 0 := by
      have nat := congrArg (fun h => h.hom a) (f.naturality (homOfLE hDU).op)
      have e1 : (f.app D.1).hom aD =
          (I.subscheme.presheaf.map ((TopologicalSpace.Opens.map f.base).map (homOfLE hDU)).op).hom
            ((f.app U).hom a) := nat
      rw [e1]
      have e2 : (TopologicalSpace.Opens.map f.base).map (homOfLE hDU) =
          homOfLE hDW ≫ iW := Subsingleton.elim _ _
      rw [e2, op_comp, I.subscheme.presheaf.map_comp]
      have hW0 : (I.subscheme.presheaf.map iW.op).hom ((f.app U).hom a) = 0 := by
        rw [hW]; exact map_zero _
      change (I.subscheme.presheaf.map (homOfLE hDW).op).hom
        ((I.subscheme.presheaf.map iW.op).hom ((f.app U).hom a)) = 0
      rw [hW0, map_zero]
    have hmem : aD ∈ I.ideal D := by
      rw [← I.ker_subschemeι_app D]; exact hkD
    have hmem' : aD ∈ (I.ideal U').map (X.presheaf.map (homOfLE hDU).op).hom := by
      have h : Ideal.map (X.presheaf.map (homOfLE hDU).op).hom (I.ideal U') = I.ideal D :=
        I.map_ideal_basicOpen U' g
      rw [h]
      exact hmem
    have hga : (X.presheaf.germ U (f z) hxU).hom a ∈
        (I.ideal U').map (X.presheaf.germ U (f z) hxU).hom := by
      have e3 : (X.presheaf.germ U (f z) hxU).hom a =
          (X.presheaf.germ D.1 (f z) hxD).hom aD := by
        simp [aD]
      rw [e3]
      have := Ideal.mem_map_of_mem (X.presheaf.germ D.1 (f z) hxD).hom hmem'
      rw [Ideal.map_map] at this
      convert this using 2
      ext b
      simp
    have hu : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk (f z)) (s : Γ(X, U))) :=
      IsLocalization.map_units _ s
    rw [← Ideal.mul_unit_mem_iff_mem _ hu, hs, hgerm]
    exact hga
  · intro hy
    refine (Ideal.map_le_iff_le_comap.mpr ?_) hy
    intro a ha
    change (I.subschemeι.stalkMap z).hom ((X.presheaf.germ U (I.subschemeι z) hxU).hom a) = 0
    rw [Scheme.Hom.germ_stalkMap_apply]
    have : (I.subschemeι.app U).hom a = 0 := by
      have := I.ker_subschemeι_app U'
      rw [← RingHom.mem_ker, this]; exact ha
    rw [this, map_zero]

/-- A prime of an affine open containing the ideal of sections lies in the support. -/
theorem bpGlue1_fromSpec_mem_support (I : X.IdealSheafData) (U : X.affineOpens)
    (Q : PrimeSpectrum Γ(X, U.1)) (h : I.ideal U ≤ Q.asIdeal) :
    (show IsAffineOpen U.1 from U.2).fromSpec Q ∈ I.support := by
  have hU : IsAffineOpen U.1 := U.2
  have hmem : hU.fromSpec Q ∈ (U.1 : Set X) := by
    have := Set.mem_range_self (f := hU.fromSpec) Q
    rwa [hU.range_fromSpec] at this
  refine (Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hmem).mpr ?_
  have e : hU.fromSpec ⁻¹' X.zeroLocus (I.ideal U : Set Γ(X, U.1)) =
      PrimeSpectrum.zeroLocus (I.ideal U : Set Γ(X, U.1)) := hU.fromSpec_preimage_zeroLocus _
  have : Q ∈ hU.fromSpec ⁻¹' X.zeroLocus (I.ideal U : Set Γ(X, U.1)) := by
    rw [e]; exact h
  exact this

theorem bpGlue1_ideal_le_comap (I : X.IdealSheafData) (x : X) (U : X.affineOpens) (hx : x ∈ U.1)
    (J : Ideal (X.presheaf.stalk x)) (h : IdealSheafData.stalk I x ≤ J) :
    I.ideal U ≤ J.comap (X.presheaf.germ U.1 x hx).hom := by
  intro b hb
  refine h ?_
  rw [IdealSheafData.stalk_eq_map_germ I x U hx]
  exact Ideal.mem_map_of_mem _ hb

/-- The stalk of the vanishing ideal of a common support is contained in any prime containing
the stalks. -/
theorem bpGlue1_stalk_redIdeal_le {ι : Type*} (S : ι → X.IdealSheafData) (p : X)
    (J : Ideal (X.presheaf.stalk p)) [J.IsPrime]
    (hJ : ∀ i, IdealSheafData.stalk (S i) p ≤ J) :
    IdealSheafData.stalk (redIdeal (⋂ i, ((S i).support : Set X))) p ≤ J := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
  let U' : X.affineOpens := ⟨U, hU⟩
  rw [IdealSheafData.stalk_eq_map_germ _ p U' hxU, Ideal.map_le_iff_le_comap]
  intro a ha
  let Q : PrimeSpectrum Γ(X, U) := ⟨J.comap (X.presheaf.germ U p hxU).hom, Ideal.comap_isPrime _ _⟩
  have hQ : (show IsAffineOpen U from hU).fromSpec Q ∈ (⋂ i, ((S i).support : Set X)) := by
    refine Set.mem_iInter.mpr fun i => ?_
    exact bpGlue1_fromSpec_mem_support (S i) U' Q (bpGlue1_ideal_le_comap (S i) p U' hxU J (hJ i))
  have : a ∈ (redIdeal (⋂ i, ((S i).support : Set X))).ideal U' := ha
  simp only [redIdeal, Scheme.IdealSheafData.vanishingIdeal_ideal] at this
  exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp this Q (subset_closure hQ)

theorem bpGlue1_mem_support_of_stalk_le (I : X.IdealSheafData) (p : X)
    (h : IdealSheafData.stalk I p ≤ maximalIdeal (X.presheaf.stalk p)) : p ∈ I.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
  let U' : X.affineOpens := ⟨U, hU⟩
  letI := X.presheaf.algebra_section_stalk ⟨p, hxU⟩
  haveI := U'.2.isLocalization_stalk ⟨p, hxU⟩
  have h1 : (show IsAffineOpen U from hU).fromSpec ((show IsAffineOpen U from hU).primeIdealOf
      ⟨p, hxU⟩) = p := (show IsAffineOpen U from hU).fromSpec_primeIdealOf ⟨p, hxU⟩
  rw [← h1]
  refine bpGlue1_fromSpec_mem_support I U' _ ?_
  have h2 : (maximalIdeal (X.presheaf.stalk p)).comap (algebraMap Γ(X, U) (X.presheaf.stalk p)) =
      (U'.2.primeIdealOf ⟨p, hxU⟩).asIdeal :=
    IsLocalization.AtPrime.comap_maximalIdeal _ _
  rw [← h2]
  exact bpGlue1_ideal_le_comap I p U' hxU _ h

theorem span_le_stalk_redIdeal [IsLocallyNoetherian X] (M : X.Modules) [IsInvertibleModule X M]
    {c : ℕ} (s : Fin c → Γ(M, ⊤)) (p₀ : X) (t : Fin c → X.presheaf.stalk p₀)
    (ht : ∀ i, IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M (s i)) p₀ =
      Ideal.span {t i}) :
    Ideal.span (Set.range t) ≤
      IdealSheafData.stalk (redIdeal (⋂ i, KLOS.Bertini.zeroLocus M (s i))) p₀ := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have hle : Stacks.Chow.zeroSchemeOfSection X M (s i) ≤
      redIdeal (⋂ i, KLOS.Bertini.zeroLocus M (s i)) := by
    refine (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal
      (Z := ⟨closure (⋂ i, KLOS.Bertini.zeroLocus M (s i)), isClosed_closure⟩)).mp ?_
    intro x hx
    exact closure_minimal (Set.iInter_subset _ i)
      (Stacks.Chow.zeroSchemeOfSection X M (s i)).support.isClosed hx
  have : t i ∈ IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M (s i)) p₀ := by
    rw [ht i]; exact Ideal.mem_span_singleton_self _
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p₀) isOpen_univ
  let U' : X.affineOpens := ⟨U, hU⟩
  rw [IdealSheafData.stalk_eq_map_germ _ p₀ U' hxU] at this ⊢
  exact Ideal.map_mono (hle U') this

theorem regular_stalk_redSub_of_quotient [IsLocallyNoetherian X] (M : X.Modules)
    [IsInvertibleModule X M] {c : ℕ} (s : Fin c → Γ(M, ⊤)) (p₀ : X)
    (t : Fin c → X.presheaf.stalk p₀)
    (ht : ∀ i, IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M (s i)) p₀ =
      Ideal.span {t i})
    (htm : ∀ i, t i ∈ maximalIdeal (X.presheaf.stalk p₀))
    (hprime : (Ideal.span (Set.range t)).IsPrime)
    (hreg : IsRegularLocalRing (X.presheaf.stalk p₀ ⧸ Ideal.span (Set.range t))) :
    ∃ w : redSub (⋂ i, KLOS.Bertini.zeroLocus M (s i)), redSubι _ w = p₀ ∧
      IsRegularLocalRing ((redSub (⋂ i, KLOS.Bertini.zeroLocus M (s i))).presheaf.stalk w) := by
  set S : Fin c → X.IdealSheafData := fun i => Stacks.Chow.zeroSchemeOfSection X M (s i) with hS
  have hWdef : (⋂ i, KLOS.Bertini.zeroLocus M (s i)) = ⋂ i, ((S i).support : Set X) := rfl
  -- p₀ ∈ W
  have hp₀ : p₀ ∈ (⋂ i, KLOS.Bertini.zeroLocus M (s i)) := by
    rw [hWdef]
    refine Set.mem_iInter.mpr fun i => bpGlue1_mem_support_of_stalk_le (S i) p₀ ?_
    show IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M (s i)) p₀ ≤ _
    rw [ht i, Ideal.span_le]
    simpa using htm i
  have hrange : p₀ ∈ Set.range (redSubι (⋂ i, KLOS.Bertini.zeroLocus M (s i))) := by
    have h1 : p₀ ∈ ((redIdeal (⋂ i, KLOS.Bertini.zeroLocus M (s i))).support : Set X) := by
      simpa [redIdeal] using subset_closure hp₀
    exact ((redIdeal (⋂ i, KLOS.Bertini.zeroLocus M (s i))).range_subschemeι ▸ h1 :
      p₀ ∈ Set.range (redIdeal (⋂ i, KLOS.Bertini.zeroLocus M (s i))).subschemeι)
  set W := (⋂ i, KLOS.Bertini.zeroLocus M (s i)) with hW
  obtain ⟨w, hw⟩ := hrange
  refine ⟨w, hw, ?_⟩
  subst hw
  have hker : IdealSheafData.stalk (redIdeal W) (redSubι W w) = Ideal.span (Set.range t) := by
    refine le_antisymm ?_ (span_le_stalk_redIdeal M s _ t ht)
    exact bpGlue1_stalk_redIdeal_le S _ _ fun i => by
      show IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M (s i)) _ ≤ _
      rw [ht i, Ideal.span_le]
      rintro _ rfl
      exact Ideal.subset_span ⟨i, rfl⟩
  let φ : X.presheaf.stalk (redSubι W w) →+* (redSub W).presheaf.stalk w :=
    ((redSubι W).stalkMap w).hom
  have hsurj : Function.Surjective φ := stalkMap_subschemeι_surjective (redIdeal W) w
  have hker' : RingHom.ker φ = Ideal.span (Set.range t) :=
    (ker_stalkMap_subschemeι (redIdeal W) w).trans hker
  exact IsRegularLocalRing.of_ringEquiv
    ((Ideal.quotEquivOfEq hker'.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))

end KLOS.Link.Res.BP1

end

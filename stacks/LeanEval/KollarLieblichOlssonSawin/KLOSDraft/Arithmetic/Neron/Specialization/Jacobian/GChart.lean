module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs

set_option maxSynthPendingDepth 3

/-!
# Charts of `U` over a regular finite-type `k`-domain (port of `Jacobian/Chart.lean`)

Every nonempty affine open `V` of `U` (for `GSetting k Cb U T cb j π`) is a chart:
`Spec Γ(U, V) ↪ U`, with `Γ(U, V)` a regular domain of finite type (indeed smooth) over `k`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G

variable {k : Type u} [Field k] {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}

/-- Every nonempty affine open `V` of `U` is the image of a chart `Spec Ab ↪ U`. -/
theorem exists_chart_of_affineOpen (h : GSetting k Cb U T cb j π) (V : U.Opens)
    (hV : IsAffineOpen V) (hne : (V : Set U).Nonempty) :
    ∃ (Ab : Type u) (_ : CommRing Ab) (_ : Algebra k Ab) (_ : IsGBase k Ab)
      (c : Chart (j ≫ cb) Ab), Set.range c.ι.base = V := by
  haveI := h.isOpenImmersion
  haveI := h.smooth_cb
  haveI := h.cbIntegral
  haveI : AlgebraicGeometry.IsIntegral U := h.isIntegral_U
  haveI : Nonempty V := hne.to_subtype
  let g : Spec Γ(U, V) ⟶ Spec (CommRingCat.of k) := hV.fromSpec ≫ j ≫ cb
  let φ : CommRingCat.of k ⟶ Γ(U, V) := Spec.preimage g
  letI : Algebra k Γ(U, V) := φ.hom.toAlgebra
  have hg : Spec.map φ = g := Spec.map_preimage g
  have hsm : Smooth g := by
    haveI : Smooth (j ≫ cb) := inferInstance
    infer_instance
  have hsm' : Algebra.Smooth k Γ(U, V) := by
    have : (φ.hom).Smooth := by
      rw [← HasRingHomProperty.Spec_iff (P := @Smooth), hg]; exact hsm
    exact RingHom.smooth_algebraMap.mp this
  haveI : IsDomain Γ(U, V) := IsIntegral.component_integral V
  haveI hG : IsGBase k Γ(U, V) :=
    ⟨inferInstance, Algebra.isRegularRing_of_smooth k Γ(U, V), inferInstance⟩
  exact ⟨Γ(U, V), inferInstance, inferInstance, hG, ⟨hV.fromSpec, hg ▸ rfl⟩, hV.range_fromSpec⟩

/-- The rational points of `U` are Zariski dense (automatic for `U ⊂ ℙ¹_k` with `k` infinite). -/
def RatPtDense {U : Scheme.{u}} (p : U ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ W : U.Opens, (W : Set U).Nonempty →
    ∃ a : RatPt p, a.1.base (default : Spec (CommRingCat.of k)) ∈ W

/-- If the rational points of `U` are dense, every chart `Spec Ab ↪ U` has a `k`-point. -/
theorem nonempty_alghom_of_ratPtDense {U : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)}
    (hd : RatPtDense p) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart p Ab) : Nonempty (Ab →ₐ[k] k) := by
  obtain ⟨a, ha⟩ := hd c.ι.opensRange
    (by obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of Ab)) := inferInstance; exact ⟨_, x, rfl⟩)
  have hr : Set.range a.1.base ⊆ Set.range c.ι.base := by
    rintro _ ⟨x, rfl⟩
    obtain rfl : x = default := Subsingleton.elim _ _
    exact ha
  let ℓ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of Ab) := IsOpenImmersion.lift c.ι a.1 hr
  have hℓ : ℓ ≫ c.ι = a.1 := IsOpenImmersion.lift_fac c.ι a.1 hr
  let ψ : CommRingCat.of Ab ⟶ CommRingCat.of k := Spec.preimage ℓ
  have hψ : Spec.map ψ = ℓ := Spec.map_preimage ℓ
  have h1 : CommRingCat.ofHom (algebraMap k Ab) ≫ ψ = 𝟙 (CommRingCat.of k) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, Spec.map_id, ← c.comp, ← Category.assoc, hℓ]
    exact a.2
  have h2 : ∀ r : k, ψ.hom (algebraMap k Ab r) = r := fun r => by
    simpa using congrArg (fun f => f.hom r) h1
  exact ⟨{ toRingHom := ψ.hom, commutes' := h2 }⟩

/-- A chart of `U` exists (`U` is nonempty). -/
theorem exists_chart (h : GSetting k Cb U T cb j π) :
    ∃ (Ab : Type u) (_ : CommRing Ab) (_ : Algebra k Ab) (_ : IsGBase k Ab),
      Nonempty (Chart (j ≫ cb) Ab) := by
  obtain ⟨x⟩ := h.nonempty
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (X := U) (x := x) (U := ⊤)
    trivial
  obtain ⟨Ab, _, _, _, c, -⟩ := exists_chart_of_affineOpen h W hW ⟨x, hxW⟩
  exact ⟨Ab, _, _, _, ⟨c⟩⟩

/-- A chart of `U` has a Dedekind domain as base ring (`U` is a curve). -/
theorem isDedekindDomain_of_chart (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab]
    [Algebra k Ab] [IsGBase k Ab] (c : Chart (j ≫ cb) Ab) : IsDedekindDomain Ab := by
  haveI := h.isOpenImmersion
  have h1 : topologicalKrullDim (Spec (CommRingCat.of Ab)) ≤ 1 :=
    (c.ι.isEmbedding.isInducing.topologicalKrullDim_le).trans h.topologicalKrullDim_U_le
  have h2 : ringKrullDim Ab ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]; exact h1
  haveI : Ring.KrullDimLE 1 Ab := Ring.krullDimLE_iff.2 (by exact_mod_cast h2)
  haveI : IsIntegrallyClosed Ab := IsRegularRing.isIntegrallyClosed Ab
  have hmin : ∀ q : Ideal Ab, q ∈ minimalPrimes Ab → q = ⊥ := by
    intro q hq
    exact le_bot_iff.1 (hq.2 ⟨Ideal.isPrime_bot (α := Ab), bot_le⟩ bot_le)
  haveI : Ring.DimensionLEOne Ab := ⟨fun {q} hq hqp => by
    rcases Ring.krullDimLE_one_iff.1 inferInstance q hqp with hm | hm
    · exact absurd (hmin q hm) hq
    · exact hm⟩
  exact { }

end KLOS.Neron.Spec.G

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.NumEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.HPFamily

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Algebraic t-pencils linearly similar to `H` are recognized topologically (book T-8.9.11)

* `isTPencil_map_num`: `IsTPencil` is transported by a homeomorphism.
* `hpFamily_transport`: for `𝒟 ∈ HPLin f H`, `TPencil.map φ 𝒟` is an algebraic t-pencil on `Y`.
  Proof: by `exists_numEq_family` infinitely many members `{y}` of `𝒟` are pairwise numerically
  equivalent ample primes `~sa H`; by `sim_transport` and `ampleDegEq_transport` their images are
  pairwise numerically equivalent ample primes on `Y`, hence have equal degree against a fixed
  ample `L_Y`; by N-6.3.4' (`isAlgTPencil_iff_bounded`) `map φ 𝒟` is algebraic.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X Y : Scheme.{u}}

theorem closure_singleton_map (φ : X ≃ₜ Y) (x : X) : closure {φ x} = φ '' closure {x} := by
  rw [← Set.image_singleton, φ.image_closure]

theorem tSupp_image_num (φ : X ≃ₜ Y) (S : Set (CodimOne X)) :
    tSupp (codimOneEquiv φ '' S) = φ '' tSupp S := by
  ext y
  simp only [tSupp, Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
    rw [codimOneEquiv_apply, closure_singleton_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
  · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
    refine ⟨codimOneEquiv φ s, ⟨s, hs, rfl⟩, ?_⟩
    rw [codimOneEquiv_apply, closure_singleton_map]
    exact ⟨x, hx, rfl⟩

/-- A homeomorphism transports t-pencils (everything in `IsTPencilWith` is topological). -/
theorem isTPencil_map_num (φ : X ≃ₜ Y) (𝒟 : Set (Set (CodimOne X))) (h : IsTPencil 𝒟) :
    IsTPencil (TPencil.map φ 𝒟) := by
  obtain ⟨B, hB⟩ := h
  have he : Function.Injective (fun S : Set (CodimOne X) => codimOneEquiv φ '' S) :=
    (codimOneEquiv φ).injective.image_injective
  refine ⟨φ '' B, ?_⟩
  constructor
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨hf, hn⟩ := hB.finite_nonempty D hD
    exact ⟨hf.image _, hn.image _⟩
  · intro y hy
    obtain ⟨D, hD, hxD⟩ := hB.cover (φ.symm y) (by
      have : ({φ.symm y} : Set X) = φ.symm '' {y} := by simp
      rw [this]; exact φ.symm.isClosedMap _ hy)
    refine ⟨_, ⟨D, hD, rfl⟩, ?_⟩
    rw [tSupp_image_num]
    exact ⟨_, hxD, by simp⟩
  · refine (hB.almost_irreducible.image (fun S : Set (CodimOne X) => codimOneEquiv φ '' S)).subset ?_
    rintro _ ⟨⟨D, hD, rfl⟩, hns⟩
    refine ⟨D, ⟨hD, fun hs => hns (hs.image _)⟩, rfl⟩
  · exact (isCodimTwo_image_iff φ B).mp hB.codimTwo
  · rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩ hne
    have : D ≠ E := fun h => hne (by rw [h])
    rw [tSupp_image_num, tSupp_image_num, ← Set.image_inter φ.injective]
    exact Set.image_mono (hB.inter_subset D hD E hE this)
  · obtain ⟨F, hF, hFeq⟩ := hB.inter_eq
    refine ⟨(fun S : Set (CodimOne X) => codimOneEquiv φ '' S) '' F, hF.image _, ?_⟩
    rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩ hDF hEF hne
    have hDF' : D ∉ F := fun h => hDF ⟨D, h, rfl⟩
    have hEF' : E ∉ F := fun h => hEF ⟨E, h, rfl⟩
    have : D ≠ E := fun h => hne (by rw [h])
    rw [tSupp_image_num, tSupp_image_num, ← Set.image_inter φ.injective, hFeq D hD E hE hDF' hEF' this]
  · rintro _ ⟨D, hD, rfl⟩
    rw [tSupp_image_num, ← Set.image_diff φ.injective]
    exact (hB.connected D hD).image _ φ.continuous.continuousOn

variable {k l : Type u} [Field k] [Field l] {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of l)}
  [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  [IsProper f] [IsProper g]

/-- **T-8.9.11 (transport form).** -/
theorem hpFamily_transport (hX : NPVar X k f) (hY : NPVar Y l g) {r : ℕ}
    (hr : Admissible r k l) (d : ℕ) (hrd : r + 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) {H : CodimOne X}
    (hH : IsAmpleDiv (primeDiv H)) {𝒟 : Set (Set (CodimOne X))} (h𝒟 : 𝒟 ∈ HPLin f H) :
    IsAlgTPencil g (TPencil.map φ 𝒟) := by
  have hd2 : 2 ≤ d := by have := hr.one_le; omega
  have hd1 : 1 ≤ d := by omega
  have hdY : topologicalKrullDim Y = (d + 1 : ℕ) := by
    rw [← topologicalKrullDim_eq_of_homeomorph φ]; exact hdX
  obtain ⟨LY, hLinv, hLamp⟩ := NPVar.exists_ample hY
  obtain ⟨Λ, hinf, hΛ, hnum⟩ := exists_numEq_family hX d hd1 hdX hH h𝒟
  have hT : IsTPencil (TPencil.map φ 𝒟) :=
    isTPencil_map_num φ 𝒟 (isTPencil_algTPencil_num hX 𝒟 (HPLin.mem_HP hX h𝒟).2)
  rw [isAlgTPencil_iff_bounded hY d hdY LY hLamp _ hT]
  obtain ⟨y₀, hy₀⟩ := hinf.nonempty
  refine ⟨degree l g d LY (codimOneEquiv φ y₀), ?_⟩
  refine Set.Infinite.mono ?_ (hinf.image (codimOneEquiv φ).injective.injOn)
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨⟨{y}, (hΛ y hy).1, by simp⟩, ?_⟩
  have hamp₀ := (sim_transport hX hY d hd2 hdX φ y₀ y₀).1.mp (hΛ y₀ hy₀).2.1
  have hamp := (sim_transport hX hY d hd2 hdX φ y y).1.mp (hΛ y hy).2.1
  have := (ampleDegEq_transport hX hY hr d hrd hdX φ y₀ y (hΛ y₀ hy₀).2.1 (hΛ y hy).2.1).mp
    (hnum y₀ hy₀ y hy) LY hLamp
  exact this.ge

end KLOS

end

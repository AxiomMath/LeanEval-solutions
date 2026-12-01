module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs

set_option maxSynthPendingDepth 3

/-!
# Transport along a homeomorphism (book 6.5.8, "transport by Φ")

Formal lemmas: `tSupp`, `IsCodimTwo`, `IsTPencilWith`, `InGeneralPosition`, `genmin` and `LinTop`
are transported by a homeomorphism `φ : X ≃ₜ Y` (with `Alg`/weights transported compatibly).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X Y : Scheme.{u}}

theorem codimOneEquiv_symm (φ : X ≃ₜ Y) : codimOneEquiv φ.symm = (codimOneEquiv φ).symm := by
  ext y
  change φ.symm y.1 = ((codimOneEquiv φ).symm y).1
  have : codimOneEquiv φ ((codimOneEquiv φ).symm y) = y := Equiv.apply_symm_apply _ _
  have h2 := congrArg Subtype.val this
  rw [codimOneEquiv_apply] at h2
  rw [← h2]
  simp

theorem TPencil.map_apply (φ : X ≃ₜ Y) (𝒟 : Set (Set (CodimOne X))) :
    TPencil.map φ 𝒟 = (fun S => codimOneEquiv φ '' S) '' 𝒟 :=
  rfl

theorem TPencil.map_symm_map (φ : X ≃ₜ Y) (𝒟 : Set (Set (CodimOne X))) :
    TPencil.map φ.symm (TPencil.map φ 𝒟) = 𝒟 := by
  simp only [TPencil.map, Set.image_image, codimOneEquiv_symm]
  simp [Set.image_image, ← Set.image_comp]

theorem tSupp_image (φ : X ≃ₜ Y) (S : Set (CodimOne X)) :
    tSupp (codimOneEquiv φ '' S) = φ '' tSupp S := by
  ext x
  simp only [tSupp, Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
    refine ⟨φ.symm x, ⟨y, hy, ?_⟩, by simp⟩
    have : x ∈ closure {φ y.1} := hx
    have h2 : closure {φ y.1} = φ '' closure {y.1} := by
      rw [← Set.image_singleton]; exact (φ.image_closure _).symm
    rw [h2] at this
    obtain ⟨z, hz, rfl⟩ := this
    simpa using hz
  · rintro ⟨z, ⟨y, hy, hz⟩, rfl⟩
    refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
    have h2 : closure {φ y.1} = φ '' closure {y.1} := by
      rw [← Set.image_singleton]; exact (φ.image_closure _).symm
    change φ z ∈ closure {φ y.1}
    rw [h2]; exact ⟨z, hz, rfl⟩

theorem isCodimTwo_image (φ : X ≃ₜ Y) {B : Set X} (hB : IsCodimTwo B) : IsCodimTwo (φ '' B) := by
  refine ⟨φ.isClosedMap _ hB.1, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  have := hB.2 b hb
  rwa [← coheight_orderIso (homeoOrderIso φ) b] at this

theorem isTPencilWith_map (φ : X ≃ₜ Y) {𝒟 : Set (Set (CodimOne X))} {B : Set X}
    (h : IsTPencilWith 𝒟 B) : IsTPencilWith (TPencil.map φ 𝒟) (φ '' B) := by
  have hinj : Function.Injective (fun S : Set (CodimOne X) => codimOneEquiv φ '' S) :=
    Set.image_injective.2 (codimOneEquiv φ).injective
  refine ⟨?_, ?_, ?_, isCodimTwo_image φ h.codimTwo, ?_, ?_, ?_⟩
  · rintro _ ⟨D, hD, rfl⟩
    exact ⟨(h.finite_nonempty D hD).1.image _, (h.finite_nonempty D hD).2.image _⟩
  · intro x' hx'
    have hx : IsClosed ({φ.symm x'} : Set X) := by
      have := φ.symm.isClosedMap _ hx'
      simpa using this
    obtain ⟨D, hD, hxD⟩ := h.cover _ hx
    refine ⟨_, ⟨D, hD, rfl⟩, ?_⟩
    rw [tSupp_image]
    exact ⟨_, hxD, by simp⟩
  · refine ((h.almost_irreducible).image (fun S => codimOneEquiv φ '' S)).subset ?_
    rintro _ ⟨⟨D, hD, rfl⟩, hsub⟩
    exact ⟨D, ⟨hD, fun hs => hsub (hs.image _)⟩, rfl⟩
  · rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩ hne
    rw [tSupp_image, tSupp_image, ← Set.image_inter φ.injective]
    exact Set.image_mono (h.inter_subset D₁ hD₁ D₂ hD₂ fun e => hne (by rw [e]))
  · obtain ⟨F, hF, hFeq⟩ := h.inter_eq
    refine ⟨(fun S => codimOneEquiv φ '' S) '' F, hF.image _, ?_⟩
    rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩ hn₁ hn₂ hne
    rw [tSupp_image, tSupp_image, ← Set.image_inter φ.injective]
    congr 1
    exact hFeq D₁ hD₁ D₂ hD₂ (fun hh => hn₁ ⟨D₁, hh, rfl⟩) (fun hh => hn₂ ⟨D₂, hh, rfl⟩)
      fun e => hne (by rw [e])
  · rintro _ ⟨D, hD, rfl⟩
    rw [tSupp_image, ← Set.image_diff φ.injective]
    exact (h.connected D hD).image _ φ.continuous.continuousOn

theorem isTPencil_map (φ : X ≃ₜ Y) {𝒟 : Set (Set (CodimOne X))} (h : IsTPencil 𝒟) :
    IsTPencil (TPencil.map φ 𝒟) := by
  obtain ⟨B, hB⟩ := h
  exact ⟨_, isTPencilWith_map φ hB⟩

theorem inGeneralPosition_map (φ : X ≃ₜ Y) {𝒟 : Set (Set (CodimOne X))} {B : Set X} {z : X}
    (h : InGeneralPosition 𝒟 B z) : InGeneralPosition (TPencil.map φ 𝒟) (φ '' B) (φ z) := by
  refine ⟨?_, ?_⟩
  · intro hz1
    have hz1' : 1 ≤ height z := by
      have := height_orderIso (homeoOrderIso φ) z
      rw [show (homeoOrderIso φ) z = φ z from rfl] at this
      rwa [← this]
    rintro _ ⟨D, hD, rfl⟩ hz
    rw [tSupp_image] at hz
    exact h.1 hz1' D hD (φ.injective.mem_set_image.1 hz)
  · rintro _ ⟨hb1, b, hb, rfl⟩
    have hb1' : φ b ∈ closure {φ z} := hb1
    have h2 : closure {φ z} = φ '' closure {z} := by
      rw [← Set.image_singleton]; exact (φ.image_closure _).symm
    rw [h2] at hb1'
    have hbz : b ∈ closure {z} := φ.injective.mem_set_image.1 hb1'
    obtain ⟨w, h1, h2, h3, h4⟩ := h.2 b ⟨hbz, hb⟩
    exact ⟨φ w, φ.isInducing.specializes_iff.2 h1, φ.isInducing.specializes_iff.2 h2,
      fun e => h3 (φ.injective e), fun e => h4 (φ.injective e)⟩

/-- The order automorphism `t ↦ c * t` of `EReal`, `c > 0`. -/
def scaleIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal :=
  OrderIso.withBotCongr (OrderIso.withTopCongr (OrderIso.mulLeft₀ c hc))

theorem scaleIso_coe (c : ℝ) (hc : 0 < c) (r : ℝ) :
    scaleIso c hc (r : EReal) = ((c * r : ℝ) : EReal) :=
  rfl

/-- `genmin` commutes with an order isomorphism of `EReal` applied pointwise along a bijection of
the index sets. -/
theorem genmin_comp (m : EReal ≃o EReal) {ι κ : Type*} (g : ι → ℝ) (g' : κ → ℝ) (σ : ι ≃ κ)
    (h : ∀ i, m (g i : EReal) = (g' (σ i) : EReal)) : genmin g' = m (genmin g) := by
  have key : ∀ t, {j | (g' j : EReal) < m t} = σ '' {i | (g i : EReal) < t} := by
    intro t
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hj
      refine ⟨σ.symm j, ?_, by simp⟩
      have := h (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      rw [← m.lt_iff_lt, this]
      exact hj
    · rintro ⟨i, hi, rfl⟩
      rw [← h i]
      exact m.lt_iff_lt.2 hi
  unfold genmin
  rw [OrderIso.map_sSup, ← sSup_image]
  congr 1
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro ht
    refine ⟨m.symm t, ?_, by simp⟩
    have h2 := key (m.symm t)
    rw [OrderIso.apply_symm_apply] at h2
    rw [h2] at ht
    exact (Set.finite_image_iff σ.injective.injOn).1 ht
  · rintro ⟨s, hs, rfl⟩
    rw [key]
    exact hs.image _

theorem setDeg_image (φ : X ≃ₜ Y) (wX : CodimOne X → ℤ) (wY : CodimOne Y → ℤ) (c : ℝ)
    (hc : 0 < c) (hw : ∀ y, (wY (codimOneEquiv φ y) : ℝ) = c * wX y) (D : Set (CodimOne X)) :
    ((setDeg wY (codimOneEquiv φ '' D) : ℤ) : ℝ) = c * (setDeg wX D : ℝ) := by
  unfold setDeg
  rw [finsum_mem_image (codimOneEquiv φ).injective.injOn, finsum_mem_def, finsum_mem_def]
  have hs : ∀ i, ((D.indicator (fun i => wY (codimOneEquiv φ i)) i : ℤ) : ℝ) =
      c * ((D.indicator wX i : ℤ) : ℝ) := by
    intro i
    by_cases hiD : i ∈ D
    · simp [Set.indicator_of_mem hiD, hw]
    · simp [Set.indicator_of_notMem hiD]
  have hsupp : Function.support (D.indicator fun i => wY (codimOneEquiv φ i)) =
      Function.support (D.indicator wX) := by
    ext i
    simp only [Function.mem_support]
    constructor
    · intro h0 h1
      apply h0
      have := hs i
      rw [h1] at this
      simpa [hc.ne'] using this
    · intro h0 h1
      apply h0
      have := hs i
      rw [h1] at this
      simpa [hc.ne'] using this.symm
  by_cases hfin : (Function.support (D.indicator wX)).Finite
  · rw [finsum_eq_sum _ hfin, finsum_eq_sum_of_support_subset _
      (s := hfin.toFinset) (by rw [hsupp]; simp), Int.cast_sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hs i
  · have hfin' : ¬ (Function.support (D.indicator fun i => wY (codimOneEquiv φ i))).Finite := by
      rwa [hsupp]
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support hfin']
    simp

theorem pencilGenmin_map (φ : X ≃ₜ Y) (wX : CodimOne X → ℤ) (wY : CodimOne Y → ℤ) (c : ℝ)
    (hc : 0 < c) (hw : ∀ y, (wY (codimOneEquiv φ y) : ℝ) = c * wX y)
    (𝒟 : Set (Set (CodimOne X))) :
    pencilGenmin wY (TPencil.map φ 𝒟) = scaleIso c hc (pencilGenmin wX 𝒟) := by
  have hinj : Function.Injective (fun S : Set (CodimOne X) => codimOneEquiv φ '' S) :=
    Set.image_injective.2 (codimOneEquiv φ).injective
  unfold pencilGenmin
  refine (genmin_comp (scaleIso c hc) _ _ (Equiv.Set.image _ 𝒟 hinj) ?_).trans rfl
  intro D
  rw [scaleIso_coe]
  simp only [Equiv.Set.image_apply]
  rw [← setDeg_image φ wX wY c hc hw]

/-- Generically minimal members are transported by a degree-scaling homeomorphism. -/
theorem isGenMinMember_map_iff (φ : X ≃ₜ Y) (wX : CodimOne X → ℤ) (wY : CodimOne Y → ℤ) (c : ℝ)
    (hc : 0 < c) (hw : ∀ y, (wY (codimOneEquiv φ y) : ℝ) = c * wX y)
    (𝒟 : Set (Set (CodimOne X))) (D : Set (CodimOne X)) :
    IsGenMinMember wY (TPencil.map φ 𝒟) (codimOneEquiv φ '' D) ↔ IsGenMinMember wX 𝒟 D := by
  have hinj : Function.Injective (fun S : Set (CodimOne X) => codimOneEquiv φ '' S) :=
    Set.image_injective.2 (codimOneEquiv φ).injective
  unfold IsGenMinMember
  rw [pencilGenmin_map φ wX wY c hc hw, TPencil.map_apply,
    show codimOneEquiv φ '' D = (fun S : Set (CodimOne X) => codimOneEquiv φ '' S) D from rfl,
    hinj.mem_set_image]
  refine and_congr_right fun _ => ?_
  have : (((setDeg wY ((fun S : Set (CodimOne X) => codimOneEquiv φ '' S) D) : ℤ) : ℝ) : EReal) =
      scaleIso c hc (((setDeg wX D : ℤ) : ℝ) : EReal) := by
    rw [scaleIso_coe]
    simp only
    rw [setDeg_image φ wX wY c hc hw]
  rw [this]
  exact (scaleIso c hc).injective.eq_iff

theorem TPencil.map_map_symm (φ : X ≃ₜ Y) (𝒟 : Set (Set (CodimOne Y))) :
    TPencil.map φ (TPencil.map φ.symm 𝒟) = 𝒟 :=
  TPencil.map_symm_map φ.symm 𝒟

/-- One direction of the transport of `P(A₁, A₂)`. -/
theorem linTop_map (φ : X ≃ₜ Y) (AlgX : Set (Set (CodimOne X)) → Prop)
    (AlgY : Set (Set (CodimOne Y)) → Prop) (wX : CodimOne X → ℤ) (wY : CodimOne Y → ℤ) (c : ℝ)
    (hc : 0 < c) (hAlg : ∀ 𝒟, AlgX 𝒟 ↔ AlgY (TPencil.map φ 𝒟))
    (hw : ∀ y, (wY (codimOneEquiv φ y) : ℝ) = c * wX y) (A₁ A₂ : Set (CodimOne X))
    (hP : LinTop AlgX wX A₁ A₂) :
    LinTop AlgY wY (codimOneEquiv φ '' A₁) (codimOneEquiv φ '' A₂) := by
  obtain ⟨W, hW, hP⟩ := hP
  refine ⟨φ '' W, isCodimTwo_image φ hW, ?_⟩
  intro 𝒟' B' hAlg' hT hGP hBW
  have h𝒟 : TPencil.map φ (TPencil.map φ.symm 𝒟') = 𝒟' := TPencil.map_map_symm φ 𝒟'
  have hAlgX : AlgX (TPencil.map φ.symm 𝒟') := by
    rw [hAlg, h𝒟]; exact hAlg'
  have hTX : IsTPencilWith (TPencil.map φ.symm 𝒟') (φ.symm '' B') := isTPencilWith_map φ.symm hT
  have hGPX : ∀ y ∈ A₁ ∪ A₂, InGeneralPosition (TPencil.map φ.symm 𝒟') (φ.symm '' B') y.1 := by
    intro y hy
    have h1 : codimOneEquiv φ y ∈ codimOneEquiv φ '' A₁ ∪ codimOneEquiv φ '' A₂ := by
      rw [← Set.image_union]; exact ⟨y, hy, rfl⟩
    have := inGeneralPosition_map φ.symm (hGP _ h1)
    simpa [codimOneEquiv_apply] using this
  have hBWX : ¬ φ.symm '' B' ⊆ W := by
    intro hsub
    apply hBW
    intro b hb
    exact ⟨φ.symm b, hsub ⟨b, hb, rfl⟩, by simp⟩
  obtain ⟨Λ, hΛ1, hΛ2, hΛ3⟩ := hP _ _ hAlgX hTX hGPX hBWX
  set 𝒟 := TPencil.map φ.symm 𝒟' with h𝒟def
  have hgm : ∀ D, IsGenMinMember wY 𝒟' (codimOneEquiv φ '' D) ↔ IsGenMinMember wX 𝒟 D := by
    intro D
    rw [← h𝒟]
    exact isGenMinMember_map_iff φ wX wY c hc hw 𝒟 D
  refine ⟨(fun S => codimOneEquiv φ '' S) '' Λ, ?_, ?_, ?_⟩
  · rintro _ ⟨D, hD, rfl⟩
    exact (hgm D).2 (hΛ1 hD)
  · refine (hΛ2.image (fun S => codimOneEquiv φ '' S)).subset ?_
    rintro D' ⟨hD'1, hD'2⟩
    have hD'mem : D' ∈ 𝒟' := hD'1.1
    rw [← h𝒟] at hD'mem
    obtain ⟨D, hD𝒟, rfl⟩ := hD'mem
    refine ⟨D, ⟨(hgm D).1 hD'1, fun hDΛ => hD'2 ⟨D, hDΛ, rfl⟩⟩, rfl⟩
  · rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩ hne
    obtain ⟨𝒢, hG1, hG2, hG3⟩ := hΛ3 D₁ hD₁ D₂ hD₂ fun e => hne (by rw [e])
    refine ⟨TPencil.map φ 𝒢, (hAlg 𝒢).1 hG1, ?_, ?_⟩
    · rw [← Set.image_union]
      exact (isGenMinMember_map_iff φ wX wY c hc hw 𝒢 _).2 hG2
    · rw [← Set.image_union]
      exact (isGenMinMember_map_iff φ wX wY c hc hw 𝒢 _).2 hG3

/-- **Transport of the predicate `P(A₁, A₂)`.** -/
theorem linTop_map_iff (φ : X ≃ₜ Y) (AlgX : Set (Set (CodimOne X)) → Prop)
    (AlgY : Set (Set (CodimOne Y)) → Prop) (wX : CodimOne X → ℤ) (wY : CodimOne Y → ℤ) (c : ℝ)
    (hc : 0 < c) (hAlg : ∀ 𝒟, AlgX 𝒟 ↔ AlgY (TPencil.map φ 𝒟))
    (hw : ∀ y, (wY (codimOneEquiv φ y) : ℝ) = c * wX y) (A₁ A₂ : Set (CodimOne X)) :
    LinTop AlgX wX A₁ A₂ ↔ LinTop AlgY wY (codimOneEquiv φ '' A₁) (codimOneEquiv φ '' A₂) := by
  refine ⟨linTop_map φ AlgX AlgY wX wY c hc hAlg hw A₁ A₂, fun h => ?_⟩
  have := linTop_map φ.symm AlgY AlgX wY wX c⁻¹ (inv_pos.2 hc)
    (fun 𝒟' => by rw [hAlg, TPencil.map_map_symm])
    (fun y' => by
      have := hw (codimOneEquiv φ.symm y')
      rw [codimOneEquiv_symm, Equiv.apply_symm_apply] at this
      rw [codimOneEquiv_symm]
      field_simp
      linarith) _ _ h
  simpa [Set.image_image, codimOneEquiv_symm] using this

end KLOS

end

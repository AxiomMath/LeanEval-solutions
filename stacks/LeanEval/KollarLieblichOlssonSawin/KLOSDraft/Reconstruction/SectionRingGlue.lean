module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingCharts

set_option maxSynthPendingDepth 3

/-!
# Affine charts of `X` and of `Proj R(D)`, and the gluing morphism `X ⟶ Proj R(D)` (KLOS EF-15)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {D : Div X}

/-- An affine chart `X ∖ supp (div g + nD)`, `g ∈ L(nD)`, `n ≥ 1`. -/
structure Chart (κ : Type u) [Field κ] [Algebra κ X.functionField] (D : Div X) where
  n : ℕ
  hn : 1 ≤ n
  g : X.functionField
  hg0 : g ≠ 0
  hg : g ∈ L κ (n • D)
  hop : IsOpen (nvLocus D n g)
  haff : IsAffineOpen (nvOpen D n g hop)
  ne : (nvLocus D n g).Nonempty

namespace Chart

variable (c : Chart κ D)

/-- The open set. -/
abbrev U : X.Opens := nvOpen D c.n c.g c.hop

instance : Nonempty c.U := by obtain ⟨x, hx⟩ := c.ne; exact ⟨⟨x, hx⟩⟩

instance : Nonempty (nvOpen D c.n c.g c.hop) := by obtain ⟨x, hx⟩ := c.ne; exact ⟨⟨x, hx⟩⟩

/-- The homogeneous element `g T^n` of the section ring. -/
abbrev elt : SectionRing κ D := secG (V := secFamily κ D) c.hg

theorem elt_mem : c.elt ∈ secGrade (secFamily κ D) c.n := secMonomial_mem _ _ _

theorem g_mem : c.g ∈ secFamily κ D c.n := c.hg

variable [CompactSpace X]

theorem range_awayEval_eq (hκ : IsConstantField X κ) :
    (awayEval (V := secFamily κ D) c.g_mem c.hg0).range =
      (X.germToFunctionField c.U).hom.range := by
  ext y
  rw [mem_range_awayEval]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨s, hs⟩ := (section_iff D hκ c.hg0 c.hg c.hop y).2 ⟨k, hk⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact (section_iff D hκ c.hg0 c.hg c.hop y).1 ⟨s, hs⟩

/-- A ring with an injective hom is isomorphic to its range. -/
def ringEquivRange {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (h : Function.Injective f) :
    R ≃+* f.range :=
  RingEquiv.ofBijective f.rangeRestrict ⟨fun a b e => h (congrArg Subtype.val e),
    f.rangeRestrict_surjective⟩

theorem coe_ringEquivRange {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (h : Function.Injective f) (a : R) : ((ringEquivRange f h a : f.range) : S) = f a := rfl

/-- `A⁰_(g T^n) ≃ Γ(X ∖ supp (div g + nD))` (the key identification, KLOS EF-15). -/
def ringEquiv (hκ : IsConstantField X κ) :
    HomogeneousLocalization.Away (secGrade (secFamily κ D)) c.elt ≃+* Γ(X, c.U) :=
  (ringEquivRange (awayEval (V := secFamily κ D) c.g_mem c.hg0)
      (awayEval_injective c.g_mem c.hg0)).trans
    ((RingEquiv.subringCongr (c.range_awayEval_eq hκ)).trans
      (ringEquivRange (X.germToFunctionField c.U).hom
        (X.germToFunctionField_injective c.U)).symm)

theorem germ_ringEquiv (hκ : IsConstantField X κ) (a : HomogeneousLocalization.Away
    (secGrade (secFamily κ D)) c.elt) :
    X.germToFunctionField c.U (c.ringEquiv hκ a) = awayEval (V := secFamily κ D) c.g_mem c.hg0 a := by
  have h := congrArg Subtype.val ((ringEquivRange (X.germToFunctionField c.U).hom
    (X.germToFunctionField_injective c.U)).apply_symm_apply
    ((RingEquiv.subringCongr (c.range_awayEval_eq hκ))
      (ringEquivRange (awayEval (V := secFamily κ D) c.g_mem c.hg0)
        (awayEval_injective c.g_mem c.hg0) a)))
  exact h

/-- The chart morphism `X ∖ supp (div g + nD) ⟶ Proj R(D)`. -/
def toProj (hκ : IsConstantField X κ) : c.U.toScheme ⟶ Proj (secGrade (secFamily κ D)) :=
  c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (c.ringEquiv hκ).toRingHom) ≫
    Proj.awayι (secGrade (secFamily κ D)) c.elt c.elt_mem c.hn

theorem germ_res (i h : Chart κ D) (hle : h.U ≤ i.U) (t : Γ(X, i.U)) :
    X.germToFunctionField h.U (X.presheaf.map (homOfLE hle).op t) = X.germToFunctionField i.U t :=
  X.presheaf.germ_res_apply (homOfLE hle) (genericPoint X) _ t

theorem awayEval_awayMap (i h : Chart κ D) {e : ℕ} {s : SectionRing κ D}
    (hs : s ∈ secGrade (secFamily κ D) e) (hx : h.elt = i.elt * s)
    (a : HomogeneousLocalization.Away (secGrade (secFamily κ D)) i.elt) :
    awayEval (V := secFamily κ D) h.g_mem h.hg0
      (HomogeneousLocalization.awayMap (secGrade (secFamily κ D)) hs hx a) =
    awayEval (V := secFamily κ D) i.g_mem i.hg0 a := by
  obtain ⟨k, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (secGrade (secFamily κ D))
    i.elt_mem a
  rw [HomogeneousLocalization.awayMap_mk, awayEval_mk, awayEval_mk (V := secFamily κ D) i.g_mem i.hg0 i.elt_mem]
  have hg : h.g = i.g * secEval s := by
    have := congrArg secEval hx
    rwa [map_mul, show secEval h.elt = h.g from secEval_secMonomial _ _ _,
      show secEval i.elt = i.g from secEval_secMonomial _ _ _] at this
  have hse : secEval s ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg; exact h.hg0 hg
  rw [map_mul, map_pow, hg, mul_pow]
  field_simp [i.hg0]

theorem ringEquiv_awayMap (hκ : IsConstantField X κ) (i h : Chart κ D) {e : ℕ} {s : SectionRing κ D}
    (hs : s ∈ secGrade (secFamily κ D) e) (hx : h.elt = i.elt * s) (hle : h.U ≤ i.U)
    (a : HomogeneousLocalization.Away (secGrade (secFamily κ D)) i.elt) :
    h.ringEquiv hκ (HomogeneousLocalization.awayMap (secGrade (secFamily κ D)) hs hx a) =
      X.presheaf.map (homOfLE hle).op (i.ringEquiv hκ a) := by
  apply X.germToFunctionField_injective h.U
  rw [germ_ringEquiv, germ_res, germ_ringEquiv, awayEval_awayMap i h hs hx]

theorem awayι_awayMap_aux {A : Type*} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f x g : A} {m e N : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (hg : g ∈ 𝒜 e) (hx : x = f * g) (hxN : x ∈ 𝒜 N) (hN : N = m + e) (hpos : 0 < N) :
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hg hx)) ≫ Proj.awayι 𝒜 f hf hm =
      Proj.awayι 𝒜 x hxN hpos := by
  subst hN
  exact Proj.SpecMap_awayMap_awayι 𝒜 hf hm hg hx

theorem homOfLE_toProj (hκ : IsConstantField X κ) (i h : Chart κ D) {e : ℕ} {s : SectionRing κ D}
    (hs : s ∈ secGrade (secFamily κ D) e) (hx : h.elt = i.elt * s) (hdeg : h.n = i.n + e)
    (hle : h.U ≤ i.U) : X.homOfLE hle ≫ i.toProj hκ = h.toProj hκ := by
  unfold toProj
  have e1 : X.homOfLE hle ≫ i.U.toSpecΓ =
      h.U.toSpecΓ ≫ Spec.map (X.presheaf.map (homOfLE hle).op) :=
    (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map _ _ hle).symm
  rw [← Category.assoc, e1, Category.assoc,
    ← awayι_awayMap_aux (secGrade (secFamily κ D)) i.elt_mem i.hn hs hx h.elt_mem hdeg h.hn]
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  ext a
  exact (ringEquiv_awayMap hκ i h hs hx hle a).symm

theorem nvLocus_inter_eq (hκ : IsConstantField X κ) (i j : Chart κ D) :
    nvLocus D (i.n + j.n) (i.g * j.g) = nvLocus D i.n i.g ∩ nvLocus D j.n j.g :=
  nvLocus_mul D hκ i.hg0 j.hg0 i.hg j.hg

/-- The product chart `U_i ∩ U_j`. -/
def mul (hκ : IsConstantField X κ) (i j : Chart κ D) : Chart κ D where
  n := i.n + j.n
  hn := le_add_right i.hn
  g := i.g * j.g
  hg0 := mul_ne_zero i.hg0 j.hg0
  hg := by
    have := mul_mem_L κ i.hg j.hg
    rwa [← add_nsmul] at this
  hop := by
    rw [nvLocus_inter_eq hκ]
    exact i.hop.inter j.hop
  haff := by
    obtain ⟨s, hs⟩ := exists_basicOpen_eq D hκ (m := j.n) (n := i.n) i.hn j.hg0 i.hg0 j.hg i.hg
      i.hop i.ne
    have e : nvOpen D (i.n + j.n) (i.g * j.g) (by rw [nvLocus_inter_eq hκ]; exact i.hop.inter j.hop) =
        X.basicOpen s := by
      apply TopologicalSpace.Opens.ext
      rw [hs]; exact (nvLocus_inter_eq hκ i j)
    rw [e]
    exact i.haff.basicOpen s
  ne := by
    rw [nvLocus_inter_eq hκ]
    obtain ⟨x, hx⟩ := i.ne
    obtain ⟨y, hy⟩ := j.ne
    obtain ⟨z, -, hz1, hz2⟩ := PreirreducibleSpace.isPreirreducible_univ (X := X) _ _ i.hop j.hop
      ⟨x, trivial, hx⟩ ⟨y, trivial, hy⟩
    exact ⟨z, hz1, hz2⟩

theorem mul_elt (hκ : IsConstantField X κ) (i j : Chart κ D) :
    (mul hκ i j).elt = i.elt * j.elt :=
  (secMonomial_mul _ _ _ _ _ _).symm

theorem mul_U (hκ : IsConstantField X κ) (i j : Chart κ D) : (mul hκ i j).U = i.U ⊓ j.U := by
  apply TopologicalSpace.Opens.ext
  exact nvLocus_inter_eq hκ i j

theorem homOfLE_toProj_of_eq (hκ : IsConstantField X κ) (i h : Chart κ D) {e : ℕ}
    {s : SectionRing κ D} (hs : s ∈ secGrade (secFamily κ D) e) (hx : h.elt = i.elt * s)
    (hdeg : h.n = i.n + e) {V : X.Opens} (hV : V = h.U) (hle : V ≤ i.U) :
    X.homOfLE hle ≫ i.toProj hκ = (X.isoOfEq hV).hom ≫ h.toProj hκ := by
  subst hV
  simp only [Scheme.isoOfEq_hom, Scheme.homOfLE_rfl, Category.id_comp]
  exact homOfLE_toProj hκ i h hs hx hdeg hle

theorem compat (hκ : IsConstantField X κ) (c c' : Chart κ D) :
    X.homOfLE (inf_le_left : c.U ⊓ c'.U ≤ c.U) ≫ c.toProj hκ =
      X.homOfLE (inf_le_right : c.U ⊓ c'.U ≤ c'.U) ≫ c'.toProj hκ := by
  have hV : c.U ⊓ c'.U = (mul hκ c c').U := (mul_U hκ c c').symm
  have h1 := homOfLE_toProj_of_eq hκ c (mul hκ c c') c'.elt_mem (mul_elt hκ c c') rfl hV
    (inf_le_left : c.U ⊓ c'.U ≤ c.U)
  have h2 := homOfLE_toProj_of_eq hκ c' (mul hκ c c') c.elt_mem
    (by rw [mul_elt, mul_comm]) (add_comm _ _) hV (inf_le_right : c.U ⊓ c'.U ≤ c'.U)
  rw [h1, h2]

end Chart

theorem exists_chart (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) (x : X) :
    ∃ c : Chart κ D, x ∈ c.U := by
  obtain ⟨n, hn, g, hg0, hg, hop, haff, hx, -⟩ := exists_affine_nv_subset D hκ hD
    (x := x) (W := ⊤) trivial
  exact ⟨⟨n, hn, g, hg0, hg, hop, haff, ⟨x, hx⟩⟩, hx⟩

/-- The open cover of `X` by the charts. -/
def chartCover (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) : X.OpenCover :=
  X.openCoverOfIsOpenCover (fun c : Chart κ D => c.U) (by
    refine eq_top_iff.2 ?_
    intro x _
    obtain ⟨c, hc⟩ := exists_chart hκ hD x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨c, hc⟩)

variable [CompactSpace X]

namespace Chart

theorem ι_image_toProj_preimage (hκ : IsConstantField X κ) (c : Chart κ D) {m : ℕ} (hm : 1 ≤ m)
    {f : X.functionField} (hf : f ∈ L κ (m • D)) :
    c.U.ι ''ᵁ (c.toProj hκ ⁻¹ᵁ Proj.basicOpen (secGrade (secFamily κ D)) (secMonomial m f hf)) =
      X.basicOpen (c.ringEquiv hκ (HomogeneousLocalization.Away.isLocalizationElem c.elt_mem
        (secMonomial_mem m f hf))) := by
  unfold toProj
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (secGrade (secFamily κ D)) c.elt_mem c.hn
      (secMonomial_mem m f hf) hm, SpecMap_preimage_basicOpen, Scheme.Opens.toSpecΓ]
  erw [Scheme.Hom.comp_preimage]
  erw [SpecMap_preimage_basicOpen, Scheme.toSpecΓ_preimage_basicOpen]
  exact Scheme.Opens.ι_image_basicOpen_topIso_inv _ _

end Chart

/-- The glued morphism `X ⟶ Proj R(D)`. -/
def glueHom (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) :
    X ⟶ Proj (secGrade (secFamily κ D)) :=
  (chartCover hκ hD).glueMorphisms (fun c => c.toProj hκ) (by
    intro (c : Chart κ D) (c' : Chart κ D)
    show Limits.pullback.fst c.U.ι c'.U.ι ≫ c.toProj hκ = Limits.pullback.snd c.U.ι c'.U.ι ≫ c'.toProj hκ
    rw [← cancel_epi (isPullback_opens_inf c.U c'.U).isoPullback.hom, ← Category.assoc, ← Category.assoc,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd]
    exact Chart.compat hκ c c')

theorem ι_glueHom (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) (c : Chart κ D) :
    c.U.ι ≫ glueHom hκ hD = c.toProj hκ :=
  (chartCover hκ hD).ι_glueMorphisms _ _ c

theorem mem_basicOpen_glueHom (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) {m : ℕ} (hm : 1 ≤ m)
    {f : X.functionField} (hf0 : f ≠ 0) (hf : f ∈ L κ (m • D)) (x : X) :
    glueHom hκ hD x ∈ (Proj.basicOpen (secGrade (secFamily κ D)) (secMonomial m f hf) : Set _) ↔
      x ∈ nvLocus D m f := by
  obtain ⟨c, hc⟩ := exists_chart hκ hD x
  have h1 : glueHom hκ hD x = c.toProj hκ ⟨x, hc⟩ := by
    rw [← ι_glueHom hκ hD c]; rfl
  rw [h1]
  have h2 : (c.toProj hκ ⟨x, hc⟩ ∈ (Proj.basicOpen (secGrade (secFamily κ D))
      (secMonomial m f hf) : Set _)) ↔ x ∈ (c.U.ι ''ᵁ (c.toProj hκ ⁻¹ᵁ
      Proj.basicOpen (secGrade (secFamily κ D)) (secMonomial m f hf)) : Set X) := by
    constructor
    · intro h; exact ⟨⟨x, hc⟩, h, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have : y = ⟨x, hc⟩ := Subtype.ext hyx
      rw [this] at hy; exact hy
  rw [h2, Chart.ι_image_toProj_preimage hκ c hm hf]
  show x ∈ X.basicOpen _ ↔ _
  rw [Scheme.mem_basicOpen _ _ x hc]
  refine Iff.symm (mem_nvLocus_iff_isUnit D hκ c.hn hf0 c.hg0 hf hc
    (X.presheaf.germ c.U x hc (c.ringEquiv hκ (HomogeneousLocalization.Away.isLocalizationElem
      c.elt_mem (secMonomial_mem m f hf)))) ?_)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Chart.germ_ringEquiv]
  rw [HomogeneousLocalization.Away.isLocalizationElem, awayEval_mk (V := secFamily κ D) c.g_mem c.hg0 c.elt_mem]
  rw [map_pow, secEval_secMonomial (V := secFamily κ D) m f hf, div_eq_mul_inv]

end KLOS

end

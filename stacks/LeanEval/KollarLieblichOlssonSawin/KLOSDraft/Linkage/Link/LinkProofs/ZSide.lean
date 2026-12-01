module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Steps
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.OrbitAlong
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.ZGroup.Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.ZGroup.YOrdMul

set_option maxSynthPendingDepth 3

/-!
# `zSide_group` (book 8.7.7 Step 4 on `Z`; L-sim 8.3.7 (2), (3))

Proof.  Let `Y = redSub Z`, `B = ι⁻¹(PD H_Z)`.  Pairs `(m, s₁, s₂)` of sections of `L^m` with
`Z(sᵢ) ∩ Z = PD H_Z ∩ Z` form a commutative semigroup (`secMul`) with a swap; the ratio
`u(p) ∈ Γ(T, 𝒪)ˣ` is multiplicative, and the order-vector difference `δ(p) ∈ ℤ^{Jset B}`
(`ZGroup.YOrd`) is additive.  If `δ p = 0`, then `s₂|_Y = v · s₁|_Y` with `v ∈ Γ(Y, 𝒪)ˣ`
(`assoc_of_dOrd_eq_zero`), so `u p ∈ im Γ(Y)ˣ`.  `ZGroup.Alg` finishes.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

namespace KLOS.Link.LP

open Stacks.AlgebraicGeometry.ProjChartFromRatios (mulSections)

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)} (L : X.Modules) [IsInvertibleModule X L] (Z W : Set X)

theorem RatioT.mul {a b : ℕ} {s₁ s₂ : Γ(tensorPowModule X L (a : ℤ), ⊤)}
    {t₁ t₂ : Γ(tensorPowModule X L (b : ℤ), ⊤)} {u v : Γ(interSch Z W, ⊤)ˣ}
    (h₁ : RatioT L Z W s₁ s₂ u) (h₂ : RatioT L Z W t₁ t₂ v) :
    RatioT L Z W (secMul L s₁ t₁) (secMul L s₂ t₂) (u * v) := by
  unfold RatioT resT at *
  rw [KLOS.Gen.pullbackGlobalSections_secMul_smul (ι := ιT Z W) L h₁ h₂, Units.val_mul]

/-- A unit multiple on `Y` restricts to a ratio on `T`. -/
theorem ratio_of_unit_smul {Y : Set X} (hY : IsClosed Y) (g : interSch Z W ⟶ redSub Y)
    (hg : g ≫ redSubι Y = ιT Z W) {m : ℕ} (s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤))
    (v : Γ(redSub Y, ⊤)ˣ) (hv : pullbackGlobalSections (redSubι Y) _ s₂ =
      (v : Γ(redSub Y, ⊤)) • pullbackGlobalSections (redSubι Y) _ s₁) :
    RatioT L Z W s₁ s₂ (unitsMap Z W g v) := by
  have e := resAlong_unit_smul L (redSubι Y) g s₁ (v : Γ(redSub Y, ⊤))
  have e2 : resAlong (redSubι Y) g L m (pullbackGlobalSections (redSubι Y) _ s₂) =
      pullbackGlobalSections (g ≫ redSubι Y) _ s₂ :=
    AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp g (redSubι Y) _ s₂
  rw [← hv, e2] at e
  have gen : ∀ (ι' : interSch Z W ⟶ X) (e' : g ≫ redSubι Y = ι'),
      pullbackGlobalSections ι' _ s₂ = g.appTop (v : Γ(redSub Y, ⊤)) •
        pullbackGlobalSections ι' _ s₁ := by
    intro ι' e'; subst e'; exact e
  exact gen (ιT Z W) hg

/-- A pair of sections of the same `L^m` with zero set `PD H ∩ Z` on `Z`. -/
structure Pair (H : CodimOne X) where
  m : ℕ
  s₁ : Γ(tensorPowModule X L (m : ℤ), ⊤)
  s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)
  h₁ : zeroSet L s₁ ∩ Z = PD H ∩ Z
  h₂ : zeroSet L s₂ ∩ Z = PD H ∩ Z

variable {L Z}

namespace Pair

variable {H : CodimOne X} {W}

/-- Product of two pairs: the exponents add and the sections are multiplied; the zero sets stay `PD H ∩ Z` since both factors vanish there exactly. -/
def mul (p q : Pair L Z H) : Pair L Z H where
  m := p.m + q.m
  s₁ := secMul L p.s₁ q.s₁
  s₂ := secMul L p.s₂ q.s₂
  h₁ := by rw [zeroSet_secMul, Set.union_inter_distrib_right, p.h₁, q.h₁, Set.union_self]
  h₂ := by rw [zeroSet_secMul, Set.union_inter_distrib_right, p.h₂, q.h₂, Set.union_self]

/-- The pair obtained by exchanging the two sections `s₁` and `s₂`. -/
def swap (p : Pair L Z H) : Pair L Z H where
  m := p.m
  s₁ := p.s₂
  s₂ := p.s₁
  h₁ := p.h₂
  h₂ := p.h₁

theorem disjoint_zeroSet₁ (hHZ : Disjoint (PD H) (Z ∩ W)) (p : Pair L Z H) :
    Disjoint (zeroSet L p.s₁) (Z ∩ W) := by
  rw [Set.disjoint_left]
  intro x hx hxT
  have : x ∈ zeroSet L p.s₁ ∩ Z := ⟨hx, hxT.1⟩
  rw [p.h₁] at this
  exact Set.disjoint_left.1 hHZ this.1 hxT

theorem disjoint_zeroSet₂ (hHZ : Disjoint (PD H) (Z ∩ W)) (p : Pair L Z H) :
    Disjoint (zeroSet L p.s₂) (Z ∩ W) :=
  disjoint_zeroSet₁ hHZ (swap p)

end Pair

variable {W}

/-- The ratio `s₂|_T = u • s₁|_T` of a pair. -/
def Pair.ratio {H : CodimOne X} (hZ : IsClosed Z) (hW : IsClosed W) (hHZ : Disjoint (PD H) (Z ∩ W))
    (p : Pair L Z H) : Γ(interSch Z W, ⊤)ˣ :=
  Classical.choose (ratio_exists L hZ hW p.s₁ p.s₂ (p.disjoint_zeroSet₁ hHZ)
    (p.disjoint_zeroSet₂ hHZ))

theorem Pair.ratio_spec {H : CodimOne X} (hZ : IsClosed Z) (hW : IsClosed W)
    (hHZ : Disjoint (PD H) (Z ∩ W)) (p : Pair L Z H) :
    RatioT L Z W p.s₁ p.s₂ (p.ratio hZ hW hHZ) :=
  Classical.choose_spec (ratio_exists L hZ hW p.s₁ p.s₂ (p.disjoint_zeroSet₁ hHZ)
    (p.disjoint_zeroSet₂ hHZ))

theorem Pair.ratio_mul {H : CodimOne X} (hZ : IsClosed Z) (hW : IsClosed W)
    (hHZ : Disjoint (PD H) (Z ∩ W)) (p q : Pair L Z H) :
    (p.mul q).ratio hZ hW hHZ = p.ratio hZ hW hHZ * q.ratio hZ hW hHZ :=
  ratio_unique L hZ hW _ _ ((p.mul q).disjoint_zeroSet₁ hHZ) ((p.mul q).ratio_spec hZ hW hHZ)
    (RatioT.mul L Z W (p.ratio_spec hZ hW hHZ) (q.ratio_spec hZ hW hHZ))

theorem Pair.ratio_swap {H : CodimOne X} (hZ : IsClosed Z) (hW : IsClosed W)
    (hHZ : Disjoint (PD H) (Z ∩ W)) (p : Pair L Z H) :
    p.swap.ratio hZ hW hHZ = (p.ratio hZ hW hHZ)⁻¹ :=
  ratio_unique L hZ hW _ _ (p.swap.disjoint_zeroSet₁ hHZ) (p.swap.ratio_spec hZ hW hHZ)
    (RatioT.symm (p.ratio_spec hZ hW hHZ))

variable (L Z W)

/-- The zero set on `Y = redSub Z` of the Y-level section attached to `s`. -/
theorem zeroSetOf_cmp_eq {Z : Set X} (hZ : IsClosed Z) (H : CodimOne X) (m : ℕ)
    (s : Γ(tensorPowModule X L (m : ℤ), ⊤)) (hs : zeroSet L s ∩ Z = PD H ∩ Z) :
    zeroSetOf (Stacks.TensorPowers.natTensorPow ((Scheme.Modules.pullback (redSubι Z)).obj L) m)
      (KLOS.Gen.cmp (redSubι Z) L m (pullbackGlobalSections (redSubι Z) _ s)) =
      redSubι Z ⁻¹' PD H := by
  have hrange : Set.range (redSubι Z) = Z := range_redSubι hZ
  unfold zeroSetOf
  rw [KLOS.Gen.nonvanishingLocus_cmp,
    ← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
  ext y
  have hyY : (redSubι Z).base y ∈ Z := hrange.subset ⟨y, rfl⟩
  have := Set.ext_iff.1 hs ((redSubι Z).base y)
  simp only [Set.mem_inter_iff, zeroSet, Set.mem_compl_iff] at this
  simp only [Set.mem_compl_iff, Set.mem_preimage, hyY, and_true] at this ⊢
  exact this

/-- **Step 4 on `Z`** (book 8.7.7.1; 8.3.7 (2), (3), 8.3.4).  Let `H_Z` be a prime divisor whose
trace `B' = H_Z ∩ Z` avoids `Σ(Z)` and `T = Z ∩ W`.  Then there is a finitely generated subgroup
`Γ_Z ≤ Γ(T, 𝒪)ˣ` (the restrictions to `T` of the rational functions on `Z` with divisor supported on
`B'`, which form a finitely generated group modulo `k[Z]ˣ` because `Γ_{⊂B'}(Z, L)/k[Z]ˣ` embeds in
a finitely generated free monoid) such that any two sections `s₁, s₂ ∈ Γ(X, L^m)` with
`Z(sᵢ) ∩ Z = B'` have `s₂|_T = u · s₁|_T` with `u ∈ k[Z]ˣ · Γ_Z`.  PROVED here via order-vector differences (`ZGroup/*`). -/
theorem zSide_group {n r : ℕ} (h : Hr X k f n r) (hL : IsAmple X L)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW : IsClosed W ∧ IsIrreducible W)
    (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) (HZ : CodimOne X)
    (hHZ : Disjoint (PD HZ) (SigmaX Z ∪ (Z ∩ W))) :
    ∃ Γz : Subgroup Γ(interSch Z W, ⊤)ˣ, Γz.FG ∧ ∀ (m : ℕ)
      (s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)), zeroSet L s₁ ∩ Z = PD HZ ∩ Z →
      zeroSet L s₂ ∩ Z = PD HZ ∩ Z →
      ∃ u ∈ (unitsMap Z W (fstI Z W)).range ⊔ Γz, RatioT L Z W s₁ s₂ u := by
  classical
  haveI : IsProper f := h.np.isProper
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : IsIntegral (redSub Z) := redSub_isIntegral hZ
  haveI : IsProper (redSubι Z ≫ f) := inferInstance
  haveI : LocallyOfFiniteType (redSubι Z ≫ f) := inferInstance
  haveI : CompactSpace (redSub Z) :=
    QuasiCompact.compactSpace_of_compactSpace (redSubι Z ≫ f) (Y := Spec (.of k))
  haveI : IsNoetherian (redSub Z) := ⟨⟩
  have hT : Disjoint (PD HZ) (Z ∩ W) := hHZ.mono_right Set.subset_union_right
  set ι := redSubι Z with hι
  set B : Set (redSub Z) := ι ⁻¹' PD HZ with hB
  have hBclosed : IsClosed B := (isClosed_closure).preimage ι.continuous
  have hSigB : Disjoint B (KLOS.Sigma (redSub Z)) := by
    rw [Set.disjoint_left]
    intro y hyB hyS
    exact Set.disjoint_left.1 hHZ hyB (Or.inl ⟨y, hyS, rfl⟩)
  have hJ : (KLOS.Lsim.Jset B).Finite := KLOS.Lsim.Jset_finite B hBclosed
  haveI : Finite (KLOS.Lsim.Jset B) := hJ.to_subtype
  set L' : (redSub Z).Modules := (Scheme.Modules.pullback ι).obj L with hL'
  let σ : ∀ m : ℕ, Γ(tensorPowModule X L (m : ℤ), ⊤) →
      Γ(Stacks.TensorPowers.natTensorPow L' m, ⊤) := fun m s =>
    KLOS.Gen.cmp ι L m (pullbackGlobalSections ι _ s)
  have hσ₁ : ∀ p : Pair L Z HZ, zeroSetOf (Stacks.TensorPowers.natTensorPow L' p.m) (σ p.m p.s₁) = B :=
    fun p => zeroSetOf_cmp_eq L hZ.1 HZ p.m p.s₁ p.h₁
  have hσ₂ : ∀ p : Pair L Z HZ, zeroSetOf (Stacks.TensorPowers.natTensorPow L' p.m) (σ p.m p.s₂) = B :=
    fun p => zeroSetOf_cmp_eq L hZ.1 HZ p.m p.s₂ p.h₂
  have hreg : ∀ b : KLOS.Lsim.Jset B, ringKrullDim ((redSub Z).presheaf.stalk b.1) = 1 ∧
      IsRegularLocalRing ((redSub Z).presheaf.stalk b.1) := by
    intro b
    refine ⟨b.2.2, ?_⟩
    by_contra hnr
    exact Set.disjoint_left.1 hSigB b.2.1.1 (Or.inr (Or.inl ⟨b.2.2, hnr⟩))
  have hdisj : ∀ (N : (redSub Z).Modules) [SheafOfModules.IsInvertible (redSub Z).presheaf
      (redSub Z).ringCatSheaf.2 N] (τ : Γ(N, ⊤)), zeroSetOf N τ = B →
      Disjoint (zeroSetOf N τ) (KLOS.Sigma (redSub Z)) := by
    intro N _ τ hτ; rw [hτ]; exact hSigB
  let δ : Pair L Z HZ → KLOS.Lsim.Jset B → ℤ := fun p b =>
    KLOS.Lsim.ZO.dOrd (Stacks.TensorPowers.natTensorPow L' p.m) b.1 (σ p.m p.s₁) (σ p.m p.s₂)
  obtain ⟨Γz, hfg, hall⟩ := ZG.exists_fg_of_additive (unitsMap Z W (fstI Z W)).range
    Pair.mul Pair.swap (fun p => p.ratio hZ.1 hW.1 hT) δ
    (fun p q => Pair.ratio_mul hZ.1 hW.1 hT p q)
    (fun p => Pair.ratio_swap hZ.1 hW.1 hT p)
    (fun p q => by
      funext b
      have e : σ (p.m + q.m) (secMul L p.s₁ q.s₁) = mulSections L' (σ p.m p.s₁) (σ q.m q.s₁) :=
        KLOS.Gen.cmp_secMul ι L p.s₁ q.s₁
      have e2 : σ (p.m + q.m) (secMul L p.s₂ q.s₂) = mulSections L' (σ p.m p.s₂) (σ q.m q.s₂) :=
        KLOS.Gen.cmp_secMul ι L p.s₂ q.s₂
      show KLOS.Lsim.ZO.dOrd (Stacks.TensorPowers.natTensorPow L' (p.m + q.m)) b.1
          (σ (p.m + q.m) (secMul L p.s₁ q.s₁)) (σ (p.m + q.m) (secMul L p.s₂ q.s₂)) =
        δ p b + δ q b
      rw [e, e2]
      exact KLOS.Lsim.ZO.dOrd_mul L' (hreg b) _ _ _ _
        (hdisj _ _ (hσ₁ p)) (hdisj _ _ (hσ₂ p)) (hdisj _ _ (hσ₁ q)) (hdisj _ _ (hσ₂ q))
        (by rw [← e]; exact hdisj _ _ (hσ₁ (p.mul q))) (by rw [← e2]; exact hdisj _ _ (hσ₂ (p.mul q))))
    (fun p => by
      funext b
      exact KLOS.Lsim.ZO.dOrd_swap _ b.1 _ _)
    (fun p hp => by
      have hz : ∀ b ∈ KLOS.Lsim.Jset B, KLOS.Lsim.ZO.dOrd
          (Stacks.TensorPowers.natTensorPow L' p.m) b (σ p.m p.s₁) (σ p.m p.s₂) = 0 :=
        fun b hb => congrFun hp ⟨b, hb⟩
      obtain ⟨v, hv⟩ := KLOS.Lsim.ZO.assoc_of_dOrd_eq_zero
        (Stacks.TensorPowers.natTensorPow L' p.m) (redSubι Z ≫ f) B hBclosed hSigB _ _
        (hσ₁ p).le (hσ₂ p).le hz
      have hv' : pullbackGlobalSections ι _ p.s₂ =
          (v : Γ(redSub Z, ⊤)) • pullbackGlobalSections ι _ p.s₁ := by
        apply KLOS.Gen.cmp_injective ι L p.m
        have : KLOS.Gen.cmp ι L p.m (pullbackGlobalSections ι _ p.s₂) =
            (v : Γ(redSub Z, ⊤)) • KLOS.Gen.cmp ι L p.m (pullbackGlobalSections ι _ p.s₁) := hv
        rw [this, KLOS.Gen.cmp_smul]
      have hr := ratio_of_unit_smul L Z W hZ.1 (fstI Z W) (fst_comp_eq Z W) p.s₁ p.s₂ v hv'
      have := ratio_unique L hZ.1 hW.1 p.s₁ p.s₂ (p.disjoint_zeroSet₁ hT)
        (p.ratio_spec hZ.1 hW.1 hT) hr
      exact ⟨v, this.symm⟩)
  refine ⟨Γz, hfg, fun m s₁ s₂ h₁ h₂ => ?_⟩
  let p : Pair L Z HZ := ⟨m, s₁, s₂, h₁, h₂⟩
  exact ⟨p.ratio hZ.1 hW.1 hT, hall p, p.ratio_spec hZ.1 hW.1 hT⟩

end KLOS.Link.LP

end

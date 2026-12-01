module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Glue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem

set_option maxSynthPendingDepth 3

/-!
# Sections vanishing on a closed set, and (S3): prescribed behaviour near two disjoint closed sets

`sectionsVanishingOn k f T M` is the `k`-subspace of `Γ(X, M)` of sections restricting to `0` on the
reduced closed subscheme `T`. For `Z₁, Z₂` disjoint closed and `m ≫ 0`, any pair of sections
`u₁, u₂` of `L^m` is matched near `Z₁`, `Z₂` by a section `t₀`, uniquely up to
`sectionsVanishingOn (Z₁ ∪ Z₂)` and a nonzero scalar (as far as zero sets are concerned).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace KLOS.Serre

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- The reduced closed subscheme structure on a closed set, as ideal sheaf data. -/
abbrev redIdeal (T : Set X) (hT : IsClosed T) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨T, hT⟩

theorem range_redIdeal (T : Set X) (hT : IsClosed T) :
    Set.range (redIdeal T hT).subschemeι.base = T := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨T, hT⟩

/-- The `k`-subspace of sections of `M` restricting to zero on the reduced closed subscheme `T`. -/
def sectionsVanishingOn (f : X ⟶ Spec (.of k)) (T : Set X) (hT : IsClosed T) (M : X.Modules) :
    Submodule k (Stacks.Bertini.globalSections k f M) :=
  LinearMap.ker (Stacks.SectionsVanishingOnSubscheme.restrictionMap k f (redIdeal T hT) M)

theorem mem_sectionsVanishingOn_iff (f : X ⟶ Spec (.of k)) (T : Set X) (hT : IsClosed T)
    (M : X.Modules) (s : Stacks.Bertini.globalSections k f M) :
    s ∈ sectionsVanishingOn f T hT M ↔
      resSec (redIdeal T hT).subschemeι M (show Γ(M, ⊤) from s) = 0 := by
  have e := Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection
    (redIdeal T hT).subschemeι M (show Γ(M, ⊤) from s)
  refine Iff.trans (Iff.rfl : _ ↔ pullbackGlobalSections (redIdeal T hT).subschemeι M
    (show Γ(M, ⊤) from s) = 0) ?_
  rw [e]
  rfl

theorem restrictionMap_apply_eq_resSec (f : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    (M : X.Modules) (y : Stacks.Bertini.globalSections k f M) :
    (Stacks.SectionsVanishingOnSubscheme.restrictionMap k f I M y :
      Γ((Scheme.Modules.pullback I.subschemeι).obj M, ⊤)) =
      resSec I.subschemeι M (show Γ(M, ⊤) from y) :=
  Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection I.subschemeι M
    (show Γ(M, ⊤) from y)

/-- Compatibility of nonvanishing loci with restriction (Stacks 0H78). -/
theorem preimage_nv_resSec {W : Scheme.{u}} (i : W ⟶ X) (M : X.Modules) (s : Γ(M, ⊤)) :
    i.base ⁻¹' Stacks.Ample.nonvanishingLocus M s =
      Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback i).obj M) (resSec i M s) :=
  Stacks.NonvanishingPullback.preimage_nonvanishingLocus i M s

/-- Sections vanishing on `T` vanish at every point of `T`. -/
theorem subset_zeroSetOf_of_mem_sectionsVanishingOn (f : X ⟶ Spec (.of k)) (T : Set X)
    (hT : IsClosed T) (M : X.Modules) (s : Stacks.Bertini.globalSections k f M)
    (hs : s ∈ sectionsVanishingOn f T hT M) : T ⊆ zeroSetOf M s := by
  intro x hx
  rw [← range_redIdeal T hT] at hx
  obtain ⟨w, rfl⟩ := hx
  intro hnv
  have h := preimage_nv_resSec (redIdeal T hT).subschemeι M (show Γ(M, ⊤) from s)
  have h2 : w ∈ Stacks.Ample.nonvanishingLocus
      ((Scheme.Modules.pullback (redIdeal T hT).subschemeι).obj M)
      (resSec (redIdeal T hT).subschemeι M (show Γ(M, ⊤) from s)) := by
    rw [← h]; exact hnv
  have hs' : resSec (redIdeal T hT).subschemeι M (show Γ(M, ⊤) from s) = 0 :=
    (mem_sectionsVanishingOn_iff f T hT M s).1 hs
  rw [hs', Stacks.Ample.nonvanishingLocus_zero] at h2
  exact h2

/-- Scaling by a nonzero scalar of `k` does not change the nonvanishing locus. -/
theorem nonvanishingLocus_smul_k {W : Scheme.{u}} (g : W ⟶ Spec (.of k)) (M : W.Modules) (b : k)
    (hb : b ≠ 0) (s : Stacks.Bertini.globalSections k g M) :
    Stacks.Ample.nonvanishingLocus M (b • s : Stacks.Bertini.globalSections k g M) =
      Stacks.Ample.nonvanishingLocus M (show Γ(M, ⊤) from s) := by
  let r : Γ(W, ⊤) := Stacks.Bertini.baseRingHom k g b
  have hu : IsUnit r := (IsUnit.mk0 b hb).map _
  let s' : Γ(M, ⊤) := s
  have h := Stacks.Ample.nonvanishingLocus_smul M r s'
  rw [W.basicOpen_of_isUnit hu] at h
  have h2 : Stacks.Ample.nonvanishingLocus M (r • s') = Stacks.Ample.nonvanishingLocus M s' := by
    rw [h]; simp
  exact h2

/-- If `s = b • t + κ` with `b ≠ 0` and `κ` vanishing on `T`, then `s` and `t` have the same
nonvanishing locus at the points of `T`. -/
theorem mem_nv_iff_of_vanishingOn (f : X ⟶ Spec (.of k)) (T : Set X) (hT : IsClosed T)
    (M : X.Modules) (t κ : Stacks.Bertini.globalSections k f M) (b : k) (hb : b ≠ 0)
    (hκ : κ ∈ sectionsVanishingOn f T hT M) (x : X) (hx : x ∈ T) :
    x ∈ Stacks.Ample.nonvanishingLocus M (show Γ(M, ⊤) from (b • t + κ)) ↔
      x ∈ Stacks.Ample.nonvanishingLocus M (show Γ(M, ⊤) from t) := by
  rw [← range_redIdeal T hT] at hx
  obtain ⟨w, rfl⟩ := hx
  set ι := (redIdeal T hT).subschemeι with hι
  have key : Stacks.SectionsVanishingOnSubscheme.restrictionMap k f (redIdeal T hT) M
      (b • t + κ) = b • Stacks.SectionsVanishingOnSubscheme.restrictionMap k f (redIdeal T hT) M t := by
    rw [map_add, map_smul]
    have : Stacks.SectionsVanishingOnSubscheme.restrictionMap k f (redIdeal T hT) M κ = 0 := hκ
    rw [this, add_zero]
  have e : ∀ y : Stacks.Bertini.globalSections k f M,
      (Stacks.SectionsVanishingOnSubscheme.restrictionMap k f (redIdeal T hT) M y :
        Γ((Scheme.Modules.pullback ι).obj M, ⊤)) = resSec ι M (show Γ(M, ⊤) from y) := by
    intro y
    exact (Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection ι M
      (show Γ(M, ⊤) from y))
  rw [← Set.mem_preimage, ← Set.mem_preimage, preimage_nv_resSec, preimage_nv_resSec,
    ← e, ← e, key, nonvanishingLocus_smul_k (ι ≫ f) _ b hb]

/-- **(S3)** For `m ≫ 0`, two sections `u₁, u₂` of `L^m` can be matched near the disjoint closed sets
`Z₁, Z₂` by a single global section `t₀`: every `b • t₀ + κ` with `b ≠ 0` and `κ` vanishing on
`Z₁ ∪ Z₂` has the same nonvanishing locus as `uᵢ` at the points of `Zᵢ`. -/
theorem exists_prescribed_sections (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) (Z₁ Z₂ : Set X) (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂)
    (hd : Disjoint Z₁ Z₂) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ u₁ u₂ : Γ(tpow X L m, ⊤),
      ∃ t₀ : Stacks.Bertini.globalSections k f (tpow X L m),
        ∀ (b : k) (κ : Stacks.Bertini.globalSections k f (tpow X L m)), b ≠ 0 →
          κ ∈ sectionsVanishingOn f (Z₁ ∪ Z₂) (hZ₁.union hZ₂) (tpow X L m) →
          (∀ x ∈ Z₁, x ∈ Stacks.Ample.nonvanishingLocus (tpow X L m)
              (show Γ(tpow X L m, ⊤) from (b • t₀ + κ)) ↔
            x ∈ Stacks.Ample.nonvanishingLocus (tpow X L m) u₁) ∧
          (∀ x ∈ Z₂, x ∈ Stacks.Ample.nonvanishingLocus (tpow X L m)
              (show Γ(tpow X L m, ⊤) from (b • t₀ + κ)) ↔
            x ∈ Stacks.Ample.nonvanishingLocus (tpow X L m) u₂) := by
  obtain ⟨M₀, hM₀⟩ := exists_surjective_resSec f L hL (redIdeal (Z₁ ∪ Z₂) (hZ₁.union hZ₂))
  refine ⟨M₀, fun m hm u₁ u₂ => ?_⟩
  set T := Z₁ ∪ Z₂ with hT
  have hTc : IsClosed T := hZ₁.union hZ₂
  set ι := (redIdeal T hTc).subschemeι with hι
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_section_nv_prescribed ι
    ((Scheme.Modules.pullback ι).obj (tpow X L m)) Z₁ Z₂ hZ₁ hZ₂ hd
    (by rw [hι, range_redIdeal]) (resSec ι _ u₁) (resSec ι _ u₂)
  obtain ⟨t₀, ht₀⟩ := hM₀ m hm τ
  refine ⟨t₀, fun b κ hb hκ => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · have hxT : x ∈ T := Or.inl hx
    rw [mem_nv_iff_of_vanishingOn f T hTc _ t₀ κ b hb hκ x hxT]
    have hxr : x ∈ Set.range ι.base := by rw [hι, range_redIdeal]; exact hxT
    obtain ⟨w, rfl⟩ := hxr
    rw [← Set.mem_preimage, ← Set.mem_preimage, preimage_nv_resSec, preimage_nv_resSec]
    rw [show resSec ι (tpow X L m) (show Γ(tpow X L m, ⊤) from t₀) = τ from ht₀]
    exact hτ₁ w hx
  · have hxT : x ∈ T := Or.inr hx
    rw [mem_nv_iff_of_vanishingOn f T hTc _ t₀ κ b hb hκ x hxT]
    have hxr : x ∈ Set.range ι.base := by rw [hι, range_redIdeal]; exact hxT
    obtain ⟨w, rfl⟩ := hxr
    rw [← Set.mem_preimage, ← Set.mem_preimage, preimage_nv_resSec, preimage_nv_resSec]
    rw [show resSec ι (tpow X L m) (show Γ(tpow X L m, ⊤) from t₀) = τ from ht₀]
    exact hτ₂ w hx

end KLOS.Serre

end

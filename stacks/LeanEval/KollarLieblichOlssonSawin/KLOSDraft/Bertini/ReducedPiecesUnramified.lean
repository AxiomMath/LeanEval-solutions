module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedPiecesDefs

set_option maxSynthPendingDepth 3

/-!
# Piece P4: an immersion makes the chart maps unramified

For an affine open `V ≤ nvCover s j`, put `R = Γ(Z, V)` and `A = k[Tᵢ : i ≠ j]`, and let
`φ : A → R` be the chart map `Tᵢ ↦ sᵢ / s_j`. The morphism `Spec φ : Spec R ⟶ Spec A` followed by
the morphism `Spec A ⟶ ℙ^N_k` of the sections `(Tᵢ)` (with `T_j = 1`) is `Spec R ≅ V ⊆ Z` followed
by `ν`. Since `ν` is an immersion, the composite is a monomorphism, hence so is `Spec φ`; so `φ` is
an epimorphism of rings, and an epimorphism of rings is formally unramified.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ProjectiveFromSections

universe u

namespace KLOS

/-- An epimorphism of commutative rings is formally unramified. -/
theorem formallyUnramified_of_epi {A R : CommRingCat.{u}} (φ : A ⟶ R) [Epi φ] :
    φ.hom.FormallyUnramified := by
  letI := φ.hom.toAlgebra
  change Algebra.FormallyUnramified A R
  rw [Algebra.FormallyUnramified.iff_comp_injective_of_small.{u}]
  intro B _ _ I _ g₁ g₂ _
  have h : CommRingCat.ofHom g₁.toRingHom = CommRingCat.ofHom g₂.toRingHom := by
    rw [← cancel_epi φ]
    ext a
    change g₁ (algebraMap A R a) = g₂ (algebraMap A R a)
    rw [g₁.commutes, g₂.commutes]
  ext x
  exact congr(($h).hom x)

variable {k : Type u} [Field k] {N : ℕ} {Z : Scheme.{u}} {L : Z.Modules}

variable [Stacks.Ample.IsInvertibleModule Z L]

/-- **P4.** An immersion `ν` makes `Spec Γ(Z,V) → 𝔸^N_k`, `uᵢ = sᵢ/s_j`, unramified. -/
theorem piece_chartUnramified (f : Z ⟶ Spec (.of k))
    [SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L]
    (s : Fin (N + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    [IsImmersion (toProjectiveSpaceOver s hs f)] (j : Fin (N + 1)) (V : Z.Opens)
    (hV : V ≤ nvCover s j) (hVa : IsAffineOpen V) :
    ChartUnramified k (pieceRatio f s j hV) j (by rw [pieceRatio_self]; exact isUnit_one) := by
  set hj : IsUnit (pieceRatio f s j hV j) := by rw [pieceRatio_self]; exact isUnit_one
  let A := MvPolynomial {i // i ≠ j} k
  let φa := chartMap k (pieceRatio f s j hV) j hj
  let φ : CommRingCat.of A ⟶ Γ(Z, V) := CommRingCat.ofHom φa.toRingHom
  let t : Fin (N + 1) → A := fun i => if h : i = j then 1 else MvPolynomial.X ⟨i, h⟩
  let tW : Fin (N + 1) → Γ(Spec (.of A), ⊤) := fun i => (Scheme.ΓSpecIso (.of A)).inv (t i)
  have htW : Ideal.span (Set.range tW) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, rfl⟩) (by simp [tW, t])
  let ψ : Spec (.of A) ⟶ projectiveSpaceOver N (Spec (.of k)) :=
    Stacks.AmpleProjectiveImmersion.liftOver (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Stacks.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse tW htW)
  have hφt : ∀ i, φ (t i) = pieceRatio f s j hV i := by
    intro i
    by_cases h : i = j
    · subst h
      simp only [t, dif_pos rfl, map_one]
      exact (pieceRatio_self f s i hV).symm
    · simp only [t, dif_neg h]
      change chartMap k (pieceRatio f s j hV) j hj (MvPolynomial.X ⟨i, h⟩) = _
      have hu : (↑(hj.unit⁻¹) : PieceRing f V) = 1 := by
        calc (↑(hj.unit⁻¹) : PieceRing f V) = ↑(hj.unit⁻¹) * 1 := (mul_one _).symm
          _ = ↑(hj.unit⁻¹) * pieceRatio f s j hV j := congrArg _ (pieceRatio_self f s j hV).symm
          _ = 1 := hj.val_inv_mul
      simp [chartMap, hu]
  have hcomm : Spec.map φ ≫ ψ = hVa.fromSpec ≫ toProjectiveSpaceOver s hs f := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Stacks.AmpleProjectiveImmersion.liftOver_fst,
        toProjectiveSpaceOver_fst,
        ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hVa le_top,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      exact φa.commutes a
    · have h1 : ψ ≫ pullback.snd _ _ =
          Stacks.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse tW htW :=
        Stacks.AmpleProjectiveImmersion.liftOver_snd _ _
      have h2 : toProjectiveSpaceOver s hs f ≫ pullback.snd _ _ =
          toProjectiveSpaceAtUniverse s hs := toProjectiveSpaceOver_snd s hs f
      let ρ : Spec Γ(Z, V) ⟶ (nvCover s j).toScheme := hVa.isoSpec.inv ≫ Z.homOfLE hV
      have hA : Ideal.span (Set.range fun i => (Spec.map φ).appTop (tW i)) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, rfl⟩) (by simp [tW, t])
      have key : (fun i => (Spec.map φ).appTop (tW i)) =
          fun i => ρ.appTop (chartRatio s j i) := by
        funext i
        have hl : (Spec.map φ).appTop (tW i) = (Scheme.ΓSpecIso Γ(Z, V)).inv (φ (t i)) :=
          (CategoryTheory.ConcreteCategory.congr_hom
            (Scheme.ΓSpecIso_inv_naturality φ) (t i)).symm
        have hr : ρ.appTop (chartRatio s j i) =
            (Scheme.ΓSpecIso Γ(Z, V)).inv (pieceRatio f s j hV i) := by
          simp only [ρ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, chartRatio,
            homOfLE_appTop_topIso_inv, IsAffineOpen.isoSpec_inv_appTop]
          rw [Iso.inv_hom_id_apply]
          rfl
        rw [hl, hr, hφt]
      have hB : Ideal.span (Set.range fun i => ρ.appTop (chartRatio s j i)) = ⊤ := key ▸ hA
      have hfr : hVa.fromSpec = ρ ≫ (nvCover s j).ι := by
        rw [Category.assoc, Z.homOfLE_ι hV, hVa.isoSpec_inv_ι]
      rw [Category.assoc, Category.assoc, h1, h2, hfr, Category.assoc,
        ι_toProjectiveSpaceAtUniverse,
        Stacks.ProjGlobalSectionsAppTop.hasPullbackNaturality _ _ _ hA,
        Stacks.ProjGlobalSectionsAppTop.hasPullbackNaturality _ _ _ hB]
      exact Stacks.SectionsToProjectiveSpace.toProjectiveSpaceAtUniverse_congr key _ _
  have hmono : Mono (Spec.map φ) := by
    have : Mono (Spec.map φ ≫ ψ) := by rw [hcomm]; infer_instance
    exact mono_of_mono _ ψ
  have : Epi φ := ⟨fun g₁ g₂ h => Spec.map_injective
    ((cancel_mono (Spec.map φ)).1 (by rw [← Spec.map_comp, ← Spec.map_comp, h]))⟩
  exact formallyUnramified_of_epi φ

end KLOS

end

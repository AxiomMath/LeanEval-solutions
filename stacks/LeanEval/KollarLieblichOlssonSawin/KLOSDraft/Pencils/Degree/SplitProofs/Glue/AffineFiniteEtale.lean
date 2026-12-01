module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Field
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.GenericFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.BasicOpenMap
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.Models
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.EtaleAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.AffineData
public import StacksFrontier.RingTheory.QuasiFinite.GenericFiniteness

set_option maxSynthPendingDepth 3

/-!
# Generic structure of a quasi-finite dominant morphism: finite étale over a small affine open
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

namespace Split

section

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)

theorem appLE_injective' (hdom : π (genericPoint Y) = genericPoint X)
    (U : X.Opens) (hne : (U : Set X).Nonempty) :
    Function.Injective (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom := by
  haveI : Nonempty U := hne.to_subtype
  haveI : Nonempty (π ⁻¹ᵁ U) := nonempty_preimage_of_dominant π hdom U hne
  intro a b hab
  apply Scheme.germToFunctionField_injective X U
  apply fieldHom_injective π hdom
  rw [fieldHom_germToFunctionField, fieldHom_germToFunctionField]
  rw [Scheme.Hom.appLE_eq_app] at hab
  exact congrArg (Y.germToFunctionField (π ⁻¹ᵁ U)) hab

theorem genericPoint_mem_basicOpen (U : X.Opens) [Nonempty U] (h : Γ(X, U)) (hh : h ≠ 0) :
    genericPoint X ∈ X.basicOpen h := by
  have hη : genericPoint X ∈ U :=
    (genericPoint_spec X).mem_open_set_iff U.isOpen |>.2 (by simpa using ‹Nonempty U›)
  rw [X.mem_basicOpen h (genericPoint X) hη]
  have : X.germToFunctionField U h ≠ 0 := fun h0 =>
    hh (X.germToFunctionField_injective U (by simpa using h0))
  exact isUnit_iff_ne_zero.2 this

variable [LocallyOfFiniteType π] [LocallyQuasiFinite π]

/-- Step 1: shrinking the base makes `π` finite. -/
theorem finite_step (hdom : π (genericPoint Y) = genericPoint X) (U : X.Opens)
    (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty) (hV : IsAffineOpen (π ⁻¹ᵁ U)) :
    ∃ g : Γ(X, U), g ≠ 0 ∧
      (π.appLE (X.basicOpen g) (π ⁻¹ᵁ X.basicOpen g) le_rfl).hom.Finite := by
  haveI : Nonempty U := hne.to_subtype
  haveI : Nonempty (π ⁻¹ᵁ U) := nonempty_preimage_of_dominant π hdom U hne
  letI : Algebra Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  haveI : Algebra.FiniteType Γ(X, U) Γ(Y, π ⁻¹ᵁ U) :=
    HasRingHomProperty.appLE @LocallyOfFiniteType π ‹_› ⟨U, hU⟩ ⟨π ⁻¹ᵁ U, hV⟩ le_rfl
  have h𝔭 : (⊥ : Ideal Γ(X, U)) ∈ minimalPrimes Γ(X, U) :=
    ⟨⟨inferInstance, le_rfl⟩, fun q _ _ => bot_le⟩
  haveI : Algebra.QuasiFinite Γ(X, U) Γ(Y, π ⁻¹ᵁ U) :=
    LocallyQuasiFinite.quasiFinite_appLE hU hV le_rfl
  have hfinp : ((⊥ : Ideal Γ(X, U)).primesOver Γ(Y, π ⁻¹ᵁ U)).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  obtain ⟨g, hg, hmod⟩ : ∃ g ∉ (⊥ : Ideal Γ(X, U)), ∀ (Rg Sg : Type u) [CommRing Rg]
      [CommRing Sg] [Algebra Γ(X, U) Rg] [Algebra Γ(Y, π ⁻¹ᵁ U) Sg]
      [IsLocalization.Away g Rg]
      [IsLocalization.Away (algebraMap Γ(X, U) Γ(Y, π ⁻¹ᵁ U) g) Sg],
      (IsLocalization.Away.map Rg Sg (algebraMap Γ(X, U) Γ(Y, π ⁻¹ᵁ U)) g).Finite :=
    Stacks.QuasiFinite.GenericFiniteness.solution h𝔭 hfinp
  refine ⟨g, fun h0 => hg (by simp [h0]), ?_⟩
  obtain ⟨haff, hVV, h1, h2, h3⟩ := step_models π hU hV g
  letI : Algebra Γ(X, U) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  letI : Algebra Γ(Y, π ⁻¹ᵁ U) Γ(Y, π ⁻¹ᵁ X.basicOpen g) :=
    (Y.presheaf.map (homOfLE hVV).op).hom.toAlgebra
  have key := hmod Γ(X, X.basicOpen g) Γ(Y, π ⁻¹ᵁ X.basicOpen g)
  have heq : (π.appLE (X.basicOpen g) (π ⁻¹ᵁ X.basicOpen g) le_rfl).hom =
      IsLocalization.Away.map Γ(X, X.basicOpen g) Γ(Y, π ⁻¹ᵁ X.basicOpen g)
        (algebraMap Γ(X, U) Γ(Y, π ⁻¹ᵁ U)) g := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    rw [h3]
    exact (IsLocalization.map_comp _).symm
  rw [heq]
  exact key

/-- Step 2: for `π` finite over `U`, shrinking the base makes it finite étale (characteristic
zero). -/
theorem etale_step (hdom : π (genericPoint Y) = genericPoint X) (U : X.Opens)
    (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty) (hV : IsAffineOpen (π ⁻¹ᵁ U))
    [IsNoetherianRing Γ(X, U)] [CharZero Γ(X, U)]
    (hfin : (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.Finite) :
    ∃ g : Γ(X, U), g ≠ 0 ∧
      (π.appLE (X.basicOpen g) (π ⁻¹ᵁ X.basicOpen g) le_rfl).hom.Finite ∧
      (π.appLE (X.basicOpen g) (π ⁻¹ᵁ X.basicOpen g) le_rfl).hom.Etale := by
  haveI : Nonempty U := hne.to_subtype
  haveI : Nonempty (π ⁻¹ᵁ U) := nonempty_preimage_of_dominant π hdom U hne
  letI : Algebra Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  haveI : Module.Finite Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := hfin
  haveI : FaithfulSMul Γ(X, U) Γ(Y, π ⁻¹ᵁ U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (appLE_injective' π hdom U hne)
  obtain ⟨g, hg, H⟩ := exists_finite_etale_away (R := Γ(X, U)) (B := Γ(Y, π ⁻¹ᵁ U))
  obtain ⟨hfg, heg⟩ := H g dvd_rfl hg
  refine ⟨g, hg, ?_⟩
  obtain ⟨haff, hVV, h1, h2, h3⟩ := step_models π hU hV g
  letI : Algebra Γ(X, U) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  letI : Algebra Γ(Y, π ⁻¹ᵁ U) Γ(Y, π ⁻¹ᵁ X.basicOpen g) :=
    (Y.presheaf.map (homOfLE hVV).op).hom.toAlgebra
  exact finite_etale_of_models g _ h3 hfg heg

end

section

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)

/-- **Generic structure of a quasi-finite dominant morphism** (glue for
`Split.exists_affine_finite_etale`). -/
theorem exists_affine_finite_etale_aux {k : Type u} [Field k] [CharZero k]
    {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)} [LocallyOfFiniteType fX]
    [LocallyOfFiniteType fY] (hπ : π ≫ fX = fY) [LocallyQuasiFinite π] [QuasiCompact π]
    (hdom : π (genericPoint Y) = genericPoint X) (V : X.Opens) (hV : (V : Set X).Nonempty) :
    ∃ U : X.Opens, U ≤ V ∧ (U : Set X).Nonempty ∧ IsAffineOpen U ∧ IsAffineOpen (π ⁻¹ᵁ U) ∧
      (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.Finite ∧ (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.Etale := by
  haveI : LocallyOfFiniteType (π ≫ fX) := hπ ▸ ‹LocallyOfFiniteType fY›
  haveI : LocallyOfFiniteType π := locallyOfFiniteType_of_comp π fX
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian fY
  have hηV : genericPoint X ∈ V :=
    (genericPoint_spec X).mem_open_set_iff V.isOpen |>.2 (by simpa using hV)
  obtain ⟨U₀, hU₀, hηU₀, hU₀V⟩ := exists_isAffineOpen_mem_and_subset hηV
  have hηT : genericPoint Y ∈ π ⁻¹ᵁ U₀ := by
    show π (genericPoint Y) ∈ U₀
    rw [hdom]; exact hηU₀
  obtain ⟨W, hW, hηW, hWT0⟩ := exists_isAffineOpen_mem_and_subset hηT
  have hWT : W ≤ π ⁻¹ᵁ U₀ := hWT0
  obtain ⟨U', hU'U₀, hηU', hpre⟩ := exists_preimage_le π hdom U₀ hU₀ W hWT hηW hηU₀
  obtain ⟨h', hb, hηb⟩ := hU₀.exists_basicOpen_le (V := U') ⟨genericPoint X, hηU'⟩ hηU₀
  have hU₁ : IsAffineOpen (X.basicOpen h') := hU₀.basicOpen h'
  have hb2 : Y.basicOpen (π.appLE U₀ W hWT h') = π ⁻¹ᵁ X.basicOpen h' := by
    have hs : π.appLE U₀ W hWT h' = Y.presheaf.map (homOfLE hWT).op (π.app U₀ h') := rfl
    rw [hs, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    exact inf_eq_right.2 (fun y hy => hpre (hb hy)) 
  have hV₁ : IsAffineOpen (π ⁻¹ᵁ X.basicOpen h') := hb2 ▸ hW.basicOpen _
  haveI : Nonempty (X.basicOpen h') := ⟨⟨genericPoint X, hηb⟩⟩
  obtain ⟨g₁, hg₁, hfin₁⟩ := finite_step π hdom (X.basicOpen h') hU₁ ⟨genericPoint X, hηb⟩ hV₁
  have hU₂ : IsAffineOpen (X.basicOpen g₁) := hU₁.basicOpen g₁
  have hV₂ : IsAffineOpen (π ⁻¹ᵁ X.basicOpen g₁) := (step_models π hU₁ hV₁ g₁).1
  have hη₂ : genericPoint X ∈ X.basicOpen g₁ :=
    genericPoint_mem_basicOpen (X.basicOpen h') g₁ hg₁
  haveI : Nonempty (X.basicOpen g₁) := ⟨⟨_, hη₂⟩⟩
  obtain ⟨hN, hC⟩ := noetherian_charZero_of_affine (fX := fX) (X.basicOpen g₁) hU₂ ⟨_, hη₂⟩
  haveI := hN
  haveI := hC
  obtain ⟨g₂, hg₂, hfin₂, het₂⟩ := etale_step π hdom (X.basicOpen g₁) hU₂ ⟨_, hη₂⟩ hV₂ hfin₁
  have hη₃ : genericPoint X ∈ X.basicOpen g₂ := genericPoint_mem_basicOpen (X.basicOpen g₁) g₂ hg₂
  exact ⟨X.basicOpen g₂, fun x hx => hU₀V (X.basicOpen_le h' (X.basicOpen_le g₁
    (X.basicOpen_le g₂ hx))), ⟨_, hη₃⟩, hU₂.basicOpen g₂, (step_models π hU₂ hV₂ g₂).1, hfin₂,
    het₂⟩

end

end Split

end KLOS

end

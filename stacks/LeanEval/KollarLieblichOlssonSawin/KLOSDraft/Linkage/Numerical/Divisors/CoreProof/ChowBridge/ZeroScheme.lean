module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Ideal
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Stalk
public import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.ChernRootsTotal
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DirectSum
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic

set_option maxSynthPendingDepth 3

/-!
# Zero scheme of a direct sum of sections

For `F ⊞ G` and the section `inl a + inr b` the zero scheme is `Z(a) ⊔ Z(b)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Chow CategoryTheory.Limits
open scoped ZeroObject

universe u

namespace KLOS.CoreProof.ChowBridge

variable {X : Scheme.{u}}

theorem res_biprod_section (F G : X.Modules) (U : X.Opens) (a : Γ(F, ⊤)) (b : Γ((G : X.Modules), ⊤)) :
    (F ⊞ G : X.Modules).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        ((biprod.inl : F ⟶ F ⊞ G).app ⊤ a + (biprod.inr : G ⟶ F ⊞ G).app ⊤ b) =
      (biprod.inl : F ⟶ F ⊞ G).app U (F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a) +
        (biprod.inr : G ⟶ F ⊞ G).app U (G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op b) := by
  have nat : ∀ {A B : X.Modules} (φ : A ⟶ B) (x : Γ(A, ⊤)),
      B.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (φ.app ⊤ x) =
        φ.app U (A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x) := by
    intro A B φ x
    exact (congr($(φ.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op) x)).symm
  rw [map_add, nat, nat]

/-- A morphism of modules acts `Γ(X, U)`-linearly on sections. -/
def appLinear {A B : X.Modules} (φ : A ⟶ B) (U : X.Opens) : Γ(A, U) →ₗ[Γ(X, U)] Γ(B, U) where
  toFun x := φ.app U x
  map_add' x y := map_add _ x y
  map_smul' r x := Scheme.Modules.Hom.app_smul φ r x

theorem zeroSchemeOfSection_biprod (F G : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F]
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (F ⊞ G : X.Modules)]
    (a : Γ(F, ⊤)) (b : Γ((G : X.Modules), ⊤)) :
    zeroSchemeOfSection X (F ⊞ G : X.Modules)
        ((biprod.inl : F ⟶ F ⊞ G).app ⊤ a + (biprod.inr : G ⟶ F ⊞ G).app ⊤ b) =
      zeroSchemeOfSection X F a ⊔ zeroSchemeOfSection X G b := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply,
    SectionZeroScheme.zeroSchemeOfSection_ideal, SectionZeroScheme.zeroSchemeOfSection_ideal,
    SectionZeroScheme.zeroSchemeOfSection_ideal, res_biprod_section]
  set a' := F.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op a
  set b' := G.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op b
  have key : ∀ {A B C : X.Modules} (φ : A ⟶ B) (ψ : B ⟶ C) (x : Γ(A, U.1)),
      ψ.app U.1 (φ.app U.1 x) = (φ ≫ ψ).app U.1 x := fun _ _ _ => rfl
  have e1 : ∀ x : Γ(F, U.1), (biprod.fst : F ⊞ G ⟶ F).app U.1 ((biprod.inl : F ⟶ F ⊞ G).app U.1 x)
      = x := fun x => by rw [key, biprod.inl_fst]; rfl
  have e2 : ∀ y : Γ(G, U.1), (biprod.fst : F ⊞ G ⟶ F).app U.1 ((biprod.inr : G ⟶ F ⊞ G).app U.1 y)
      = 0 := fun y => by rw [key, biprod.inr_fst]; rfl
  have e3 : ∀ x : Γ(F, U.1), (biprod.snd : F ⊞ G ⟶ G).app U.1 ((biprod.inl : F ⟶ F ⊞ G).app U.1 x)
      = 0 := fun x => by rw [key, biprod.inl_snd]; rfl
  have e4 : ∀ y : Γ(G, U.1), (biprod.snd : F ⊞ G ⟶ G).app U.1 ((biprod.inr : G ⟶ F ⊞ G).app U.1 y)
      = y := fun y => by rw [key, biprod.inr_snd]; rfl
  refine le_antisymm (Ideal.span_le.mpr ?_) (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_))
  · rintro _ ⟨φ, rfl⟩
    rw [map_add]
    refine Submodule.add_mem_sup (Ideal.subset_span ⟨φ.comp (appLinear biprod.inl U.1), rfl⟩)
      (Ideal.subset_span ⟨φ.comp (appLinear biprod.inr U.1), rfl⟩)
  · rintro _ ⟨ψ, rfl⟩
    refine Ideal.subset_span ?_
    refine ⟨ψ.comp (appLinear biprod.fst U.1), ?_⟩
    simp [appLinear, e1, e2]
  · rintro _ ⟨ψ, rfl⟩
    refine Ideal.subset_span ?_
    refine ⟨ψ.comp (appLinear biprod.snd U.1), ?_⟩
    simp [appLinear, e3, e4]

theorem iSup_fin_succ_castSucc {α : Type*} [CompleteLattice α] {d : ℕ} (f : Fin (d + 1) → α) :
    (⨆ j, f j) = (⨆ j : Fin d, f j.castSucc) ⊔ f (Fin.last d) := by
  refine le_antisymm (iSup_le fun j => ?_) (sup_le (iSup_le fun j => le_iSup f _) (le_iSup f _))
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact le_sup_right
  · exact le_sup_of_le_left (le_iSup (fun j : Fin d => f j.castSucc) i)

open Stacks.Chow in
/-- A direct sum of invertible modules with a section, filtered with prescribed quotients, whose
zero scheme is the common zero locus. The quotients are `N (Fin.rev i)`, so the first quotient is
the last summand. -/
theorem exists_filtered_sum :
    ∀ (d : ℕ) (N : Fin d → X.Modules)
      [∀ j, AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (N j)]
      (s : ∀ j, Γ(N j, ⊤)),
      ∃ (E : X.Modules)
        (_ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E d)
        (σ : Γ(E, ⊤)),
        HasQuotients X d E (fun i => N i.rev) ∧
          zeroSchemeOfSection X E σ = ⨆ j, zeroSchemeOfSection X (N j) (s j) := by
  intro d
  induction d with
  | zero =>
    intro N _ s
    have hz : IsZero (0 : X.Modules) := isZero_zero _
    haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
        (0 : X.Modules) 0 := AlgebraicGeometry.isFiniteLocallyFreeOfRank_zero_of_isZero hz
    refine ⟨0, this, 0, hz, ?_⟩
    rw [iSup_of_empty]
    exact SectionZeroScheme.zeroSchemeOfSection_eq_bot_of_rank_zero _ _
  | succ d ih =>
    intro N _ s
    obtain ⟨F, hF, σ, hq, hz⟩ := ih (fun j => N j.castSucc) (fun j => s j.castSucc)
    have hj0 : (0 : Fin (d + 1)).rev = Fin.last d := Fin.rev_zero d
    have hN1 : ∀ j, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (N j) 1 :=
      fun j => @AlgebraicGeometry.VectorBundleKZero.isFiniteLocallyFreeOfRank_one_of_isInvertible
        X (N j) (‹∀ j, AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj
          X.ringCatSheaf.property (N j)› j)
    haveI := hN1 (0 : Fin (d + 1)).rev
    haveI hE := Stacks.Chow.isFiniteLocallyFreeOfRank_biprod F (N (0 : Fin (d + 1)).rev) d 1
    haveI := hF
    haveI := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree F d
    haveI := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
      (N (0 : Fin (d + 1)).rev) 1
    haveI := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
      (F ⊞ N (0 : Fin (d + 1)).rev : X.Modules) (d + 1)
    refine ⟨F ⊞ N (0 : Fin (d + 1)).rev, hE,
      (biprod.inl : F ⟶ F ⊞ N (0 : Fin (d + 1)).rev).app ⊤ σ +
        (biprod.inr : N (0 : Fin (d + 1)).rev ⟶ F ⊞ N (0 : Fin (d + 1)).rev).app ⊤
          (s (0 : Fin (d + 1)).rev), ?_, ?_⟩
    · refine ⟨F, hF, biprod.inl, biprod.snd, by simp, ?_, ?_⟩
      · exact (ShortComplex.Splitting.ofHasBinaryBiproduct F _).shortExact
      · have hfun : (fun i : Fin d => N (Fin.rev i.succ)) = (fun i => N (Fin.rev i).castSucc) :=
          funext fun i => by rw [Fin.rev_succ]
        show HasQuotients X d F (fun i : Fin d => N (Fin.rev i.succ))
        rw [hfun]; exact hq
    · rw [zeroSchemeOfSection_biprod, hz, iSup_fin_succ_castSucc, hj0]

end KLOS.CoreProof.ChowBridge

end

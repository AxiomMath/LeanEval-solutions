module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.RatioGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Gen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# Image dimension of the vanishing system (leaf of `Vanishing.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Serre

variable {X : Scheme.{u}} {k : Type u} [Field k]

section FieldTheory

theorem exists_two_algIndep {k K : Type*} [Field k] [Field K] [Algebra k K] (G : Set K)
    (hG : ∀ x : K, ∃ a ∈ Algebra.adjoin k G, ∃ b ∈ Algebra.adjoin k G, b ≠ 0 ∧ x = a / b)
    (h2 : 2 ≤ Algebra.trdeg k K) :
    ∃ g : Fin 2 → K, (∀ i, g i ∈ G) ∧ AlgebraicIndependent k g := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k G) K := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hG x
    refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - Polynomial.C ⟨a, ha⟩, ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.coeff · 1) h
      simp at this
      exact hb0 (congrArg Subtype.val this)
    · simp [Polynomial.aeval_def, Polynomial.eval₂_sub, mul_div_cancel₀ _ hb0]
  obtain ⟨t, htG, ht⟩ := exists_isTranscendenceBasis_subset (R := k) G
  have hcard : 2 ≤ Cardinal.mk t := by
    have e : Cardinal.mk t = Algebra.trdeg k K := by
      simpa using ht.lift_cardinalMk_eq_trdeg
    rwa [e]
  obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.1 hcard
  refine ⟨![a.1, b.1], fun i => ?_, ?_⟩
  · fin_cases i
    · exact htG a.2
    · exact htG b.2
  · have := ht.1.comp ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    funext i; fin_cases i <;> rfl

theorem topologicalKrullDim_eq_trdeg_functionField (f : X ⟶ Spec (.of k)) [IsIntegral X]
    [LocallyOfFiniteType f] :
    letI := functionFieldAlgebra f
    topologicalKrullDim X = (Cardinal.toENat (Algebra.trdeg k X.functionField) : WithBot ℕ∞) := by
  letI := functionFieldAlgebra f
  have h := topologicalKrullDim_eq_trdeg f
  letI : Algebra k (X.residueField (genericPoint X)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation (genericPoint X)).hom.toAlgebra
  refine h.trans ?_
  congr 2
  let φ : X.functionField →ₐ[k] X.residueField (genericPoint X) :=
    { IsLocalRing.residue (X.presheaf.stalk (genericPoint X)) with
      commutes' := fun c => rfl }
  have hb : Function.Bijective φ :=
    ⟨fun a b h => φ.toRingHom.injective h, IsLocalRing.residue_surjective⟩
  exact (AlgEquiv.ofBijective φ hb).trdeg_eq.symm

theorem exists_div_germ [IsIntegral X] (U : X.Opens) (hU : IsAffineOpen U)
    (hη : genericPoint X ∈ U) (x : X.functionField) :
    ∃ a b : Γ(X, U), b ≠ 0 ∧
      x = X.presheaf.germ U (genericPoint X) hη a / X.presheaf.germ U (genericPoint X) hη b := by
  haveI : Nonempty U := ⟨⟨genericPoint X, hη⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) x
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [← h]
  rfl

end FieldTheory

section Pair

open Stacks.Ample Stacks.ProjectiveFromSections

/-- The two algebraically independent ratios (step 1–2 of the plan for the image dimension). -/
theorem exists_ratio_pair {f : X ⟶ Spec (.of k)} [IsIntegral X] (hX : NPVar X k f)
    (hn2 : 2 ≤ topologicalKrullDim X) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) :
    letI := functionFieldAlgebra f
    ∃ (N₁ : ℕ) (M : ℕ) (s : Fin (M + 1) → Γ(tensorPowModule X L (N₁ : ℤ), ⊤)) (_ : 1 ≤ N₁)
      (j : Fin (M + 1)) (hηj : genericPoint X ∈ nvCover s j) (β : Fin 2 → Fin (M + 1)),
      AlgebraicIndependent k (fun i => X.presheaf.germ (nvCover s j) (genericPoint X) hηj
        (ratio s j (β i))) := by
  letI := functionFieldAlgebra f
  have hft : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  obtain ⟨N₁, M, s, hN₁, -, hch⟩ := exists_ratio_generation f L hL hft
  obtain ⟨j, V, hle, hηj, haff, hgen⟩ := hch (genericPoint X)
  refine ⟨N₁, M, s, hN₁, j, hηj, ?_⟩
  have hV : V = ⊤ := by
    refine top_le_iff.mp fun p _ => ?_
    have hfη : f.base (genericPoint X) ∈ V := hle hηj
    have : p = f.base (genericPoint X) := Subsingleton.elim _ _
    rw [this]; exact hfη
  subst hV
  let ρ := X.presheaf.germ (nvCover s j) (genericPoint X) hηj
  let G : Set X.functionField := Set.range (fun β => ρ.hom (ratio s j β))
  have hmem : ∀ y : Γ(X, nvCover s j), ρ.hom y ∈ Algebra.adjoin k G := by
    intro y
    have hc : Subring.closure (Set.range (fun r => (f.appLE ⊤ (nvCover s j) hle).hom r) ∪
        Set.range (ratio s j)) ≤ (Algebra.adjoin k G).toSubring.comap ρ.hom := by
      refine Subring.closure_le.2 ?_
      rintro z (⟨r, rfl⟩ | ⟨β, rfl⟩)
      · obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2 r
        show ρ.hom _ ∈ Algebra.adjoin k G
        have e : ρ.hom ((f.appLE ⊤ (nvCover s j) hle).hom
            ((Scheme.ΓSpecIso (.of k)).inv.hom c)) = algebraMap k X.functionField c := by
          have := X.presheaf.germ_res (homOfLE (le_top : nvCover s j ≤ ⊤)) (genericPoint X) hηj
          exact congrArg (fun φ : X.presheaf.obj (op ⊤) ⟶ X.presheaf.stalk (genericPoint X) =>
            φ.hom (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c))) this
        rw [e]
        exact Subalgebra.algebraMap_mem _ c
      · exact Algebra.subset_adjoin ⟨β, rfl⟩
    exact hc (hgen y)
  have hG : ∀ x : X.functionField, ∃ a ∈ Algebra.adjoin k G, ∃ b ∈ Algebra.adjoin k G,
      b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := exists_div_germ (nvCover s j) haff hηj x
    refine ⟨ρ.hom a, hmem a, ρ.hom b, hmem b, ?_, rfl⟩
    intro h0
    apply hb
    haveI : Nonempty (nvCover s j) := ⟨⟨genericPoint X, hηj⟩⟩
    exact X.germToFunctionField_injective (nvCover s j) (h0.trans (map_zero _).symm)
  have h2 : 2 ≤ Algebra.trdeg k X.functionField := by
    have h := topologicalKrullDim_eq_trdeg_functionField (k := k) f
    rw [h] at hn2
    by_contra hlt
    rw [not_le] at hlt
    have h2a : (2 : Cardinal) < Cardinal.aleph0 := by
      exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2)
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (hlt.trans h2a)
    rw [hn] at hn2 hlt
    have hn1 : n ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast hlt)
    simp at hn2
    omega
  obtain ⟨g, hgG, hgi⟩ := exists_two_algIndep G hG h2
  choose β hβ using hgG
  refine ⟨β, ?_⟩
  have e : g = fun i => X.presheaf.germ (nvCover s j) (genericPoint X) hηj (ratio s j (β i)) :=
    funext fun i => (hβ i).symm
  rw [e] at hgi
  exact hgi

end Pair

end KLOS.Serre

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.GeomIrred.MixedInduction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.GeomIrred.Transfer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.SurfaceProof.PackageGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow

set_option maxSynthPendingDepth 3

/-!
# Geometric irreducibility of a general complete intersection (mixed degrees)

Wiring of `Bertini.Tuple` (`bertini_step_uniform`, `isGeneral_tuple_of_dense`, in the mixed-degree
form of `MixedFamily`/`MixedInduction`) to the `IsGeneric` / `ciSet` formulation of
`ci_geomIrred_general`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order KLOS.Bertini KLOS.Bertini.Tuple KLOS.Bertini.Tuple.Proved

universe u

namespace KLOS.Lsim.Dense.GeomIrred

open Mixed

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- Positive powers of an ample sheaf are ample (for `tpow`). -/
theorem isAmple_tpow' [IsIntegral X] [IsLocallyNoetherian X] (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) {m : ℕ} (hm : 1 ≤ m) :
    Scheme.Modules.IsAmple X (KLOS.tpow X A m) := by
  have h1 := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).1 hA
  have h2 := Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple A m hm h1
  exact Scheme.Modules.isAmple_of_iso (Stacks.PowerFamilyBridge.tensorPowerModuleIso X A (m : ℤ)).symm
    (Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple _ _ h2)

/-- One-step Bertini for the complete system of `tpow X A m`, transported from `VS f A ∅ m`. -/
theorem step_tpow [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m : ℕ)
    [FiniteDimensional k (Stacks.Bertini.globalSections k f (KLOS.tpow X A m))]
    [FiniteDimensional k (VS f A ∅ (m : ℤ))]
    (D : X.IdealSheafData)
    (h : IsGeneral (k := k) (V := VS f A ∅ (m : ℤ)) (fun s =>
      GI f (D ⊔ Stacks.Chow.zeroSchemeOfSection X (Stacks.Ample.tensorPowModule X A (m : ℤ)) (sec s)) ∧
        ¬ (D.support : Set X) ⊆ KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X A (m : ℤ)) (sec s))) :
    IsGeneral (k := k) (V := (⊤ : KLOS.Bertini.LinSys f (KLOS.tpow X A m))) (fun y =>
      GI f (D ⊔ Stacks.Chow.zeroSchemeOfSection X (KLOS.tpow X A m) (sec y)) ∧
        ¬ (D.support : Set X) ⊆ KLOS.Bertini.zeroLocus (KLOS.tpow X A m) (sec y)) := by
  let θ := KLOS.Gen.tpowIso A m
  have hVS : VS f A ∅ (m : ℤ) = ⊤ := vanishingSections_vanishingIdeal_empty A _
  let E : (⊤ : KLOS.Bertini.LinSys f (KLOS.tpow X A m)) ≃ₗ[k] VS f A ∅ (m : ℤ) :=
    Submodule.topEquiv ≪≫ₗ sectionsEquiv (k := k) (f := f) θ ≪≫ₗ Submodule.topEquiv.symm ≪≫ₗ
      LinearEquiv.ofEq _ _ hVS.symm
  refine (IsGeneral.of_linearEquiv E h).mono fun v hv => ?_
  have e1 : sec (E v) = θ.hom.app ⊤ (sec v) := rfl
  have e2 := GProofs.zeroSchemeOfSection_iso θ (sec v)
  rw [e1, e2] at hv
  have e3 : KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X A (m : ℤ)) (θ.hom.app ⊤ (sec v)) =
      KLOS.Bertini.zeroLocus (KLOS.tpow X A m) (sec v) := congrArg (fun I : X.IdealSheafData => (I.support : Set X)) e2
  rw [e3] at hv
  exact hv

/-- **Geometric irreducibility of a general complete intersection** (the statement of
`ci_geomIrred_general`, with `a = 1`). -/
theorem ci_geomIrred_main [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) :
    ∃ a : ℕ, 0 < a ∧ ∃ M : ℕ, ∀ m' : Fin c → ℕ, (∀ i, M ≤ m' i ∧ a ∣ m' i) →
      ∃ G : Set (∀ j : Fin c, Γ(KLOS.tpow X A (m' j), ⊤)),
        IsGeneric f (fun j : Fin c => KLOS.tpow X A (m' j)) G ∧
        ∀ s ∈ G, ∀ (Zs : Scheme.{u}) (_ : IsIntegral Zs) (_ : IsLocallyNoetherian Zs)
          (ι : Zs ⟶ X) (_ : IsClosedImmersion ι),
          Set.range ι = ciSet (fun j : Fin c => KLOS.tpow X A (m' j)) s →
          GeometricallyIrreducible (ι ≫ f) := by
  classical
  haveI := hX.charZero
  haveI := hX.isProper
  haveI : Infinite k := inferInstance
  haveI : GeometricallyIrreducible f := isGeometricallyIrreducible_of_npvar hX
  have hdim : topologicalKrullDim X = (n : WithBot ℕ∞) := hn
  obtain ⟨m₀, hm₀⟩ := bertini_step_uniform f A hA ∅ Set.finite_empty (by simp)
  refine ⟨1, one_pos, max m₀.toNat 1, fun m' hm' => ?_⟩
  have hm0 : ∀ i, m₀ ≤ (m' i : ℤ) := fun i => by
    have h1 := (hm' i).1
    have h2 : m₀.toNat ≤ m' i := le_trans (le_max_left _ _) h1
    have := Int.self_le_toNat m₀
    omega
  have hm1 : ∀ i, 1 ≤ m' i := fun i => le_trans (le_max_right _ _) (hm' i).1
  let L : Fin c → X.Modules := fun j => KLOS.tpow X A (m' j)
  haveI : ∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i) := fun i => inferInstance
  haveI : ∀ i, Stacks.Ample.IsInvertibleModule X (L i) := fun i => inferInstance
  haveI hFD : ∀ i, FiniteDimensional k (Stacks.Bertini.globalSections k f (L i)) :=
    fun i => Serre.finiteDimensional_globalSections_invertible f _
  let V : ∀ i, KLOS.Bertini.LinSys f (L i) := fun _ => ⊤
  haveI : ∀ i, FiniteDimensional k (V i) := fun i => inferInstance
  have hL : ∀ i, Scheme.Modules.IsAmple X (L i) := fun i => isAmple_tpow' A hA (hm1 i)
  have hstep : ∀ (i : Fin c) (D : X.IdealSheafData), GI f D →
      (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X) →
      IsGeneral (k := k) (V := V i) (fun y =>
        GI f (D ⊔ Stacks.Chow.zeroSchemeOfSection X (L i) (sec y)) ∧
          ¬ (D.support : Set X) ⊆ KLOS.Bertini.zeroLocus (L i) (sec y)) := by
    intro i D hD hD2
    haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f
        (Stacks.Ample.tensorPowModule X A (m' i : ℤ))) :=
      Serre.finiteDimensional_globalSections_invertible f _
    have hVS : VS f A ∅ (m' i : ℤ) = ⊤ := vanishingSections_vanishingIdeal_empty A _
    haveI : FiniteDimensional k (VS f A ∅ (m' i : ℤ)) := by
      rw [hVS]; infer_instance
    exact step_tpow A (m' i) D (hm₀ (m' i) (hm0 i) D hD hD2 (Set.empty_subset _))
  have hgood := isGeneral_goodD (f := f) hdim c L hL V hstep (by omega)
  obtain ⟨F0, hF0, hQ⟩ := hgood
  obtain ⟨P, hP0, hP⟩ := exists_poly_of_basis (Mixed.tupleBasis f L V)
    (Module.finBasis k (∀ i, V i)) F0 hF0
  refine ⟨{s | GI f (tupleIdealD L s)}, ?_, ?_⟩
  · let nn : Fin c → ℕ := fun i => Module.finrank k (V i)
    let b : ∀ i, letI := kModule f (L i); Module.Basis (Fin (nn i)) k Γ(L i, ⊤) :=
      fun i => by
        letI := kModule f (L i)
        exact (Module.finBasis k (V i)).map
          (Submodule.topEquiv (R := k) (M := Stacks.Bertini.globalSections k f (L i)))
    let φ : Avoid.Idx f L V → (Σ i, Fin (nn i)) := fun j => ⟨j.1, j.2.down⟩
    have hφ : Function.Injective φ := by
      rintro ⟨i, ⟨a⟩⟩ ⟨i', ⟨a'⟩⟩ h
      simp only [φ, Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    refine ⟨nn, b, MvPolynomial.rename φ P, ?_, ?_⟩
    · intro h
      apply hP0
      apply MvPolynomial.rename_injective φ hφ
      simpa using h
    · intro s hs
      let t : ∀ i, V i := fun i => ⟨s i, trivial⟩
      have hcoord : (fun ij : Σ i, Fin (nn i) =>
          letI := kModule f (L ij.1); (b ij.1).repr (s ij.1) ij.2) ∘ φ = Avoid.tupleCoords f L V t := by
        funext j
        rfl
      rw [MvPolynomial.eval_rename, hcoord] at hs
      have h1 : MvPolynomial.eval (⇑((Mixed.tupleBasis f L V).repr t)) P ≠ 0 := by
        rw [Mixed.tupleBasis_repr_fun]; exact hs
      rw [hP] at h1
      exact (hQ t h1).1
  · intro s hs Zs hZ hN ι hι hr
    haveI : IsReduced Zs := inferInstance
    refine geometricallyIrreducible_of_range_eq (tupleIdealD L s) hs ι ?_
    rw [hr, support_tupleIdealD]
    unfold ciSet
    refine Set.iInter_congr fun i => ?_
    exact (Avoid.zeroLocus_eq_zeroSetOf' (L i) (s i)).symm

end KLOS.Lsim.Dense.GeomIrred

end

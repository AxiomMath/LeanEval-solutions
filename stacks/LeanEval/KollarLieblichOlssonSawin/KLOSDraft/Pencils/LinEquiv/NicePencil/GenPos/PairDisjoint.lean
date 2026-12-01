module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.GeomIntegral.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Curve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.AvoidGeneral

set_option maxSynthPendingDepth 3

/-!
# Surface case: a general pair of sections of `V_m(x₀)` has no common zero on `Y`

For `d = 1`, `m ≫ 0`: some pair has no common zero on `Y` (`exists_disjoint_pair`), and the incidence
variety is proper over the parameter space (`isGeneral_pair_disjoint`), so a general pair has none.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.NicePencil.GenPos

open KLOS KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem pair_disjoint_general [IsProper f] (hX : NPVar X k f)
    (hdX : topologicalKrullDim X = 2) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (y : CodimOne X) (hy : x₀ ∉ closure ({y.1} : Set X)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V → ∃ U : Set (V × V), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
        ∀ p ∈ U, (p.1 : X.functionField) ≠ 0 → (p.2 : X.functionField) ≠ 0 →
          Disjoint (HP647.pairBase (m • A) (p.1 : X.functionField) (p.2 : X.functionField))
            (closure ({y.1} : Set X)) := by
  letI := functionFieldAlgebra f
  have hc : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  haveI : PerfectField k := PerfectField.ofCharZero
  obtain ⟨Mo₁⟩ := exists_sheafModel (kStr hX) hX.normal hc hA
  haveI := Mo₁.inv'
  obtain ⟨m₁, hm₁, hex⟩ := exists_disjoint_pair hX hdX A hA x₀ hcl y hy
  set W : X.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨closure ({x₀} : Set X), isClosed_closure⟩ with hW
  refine ⟨m₁, hm₁, fun n hn V hV => ?_⟩
  have hn1 : 1 ≤ n := le_trans hm₁ hn
  obtain ⟨Mm, ψ, hZ⟩ := exists_transport hX hA Mo₁ n hn1
  have hAn : IsBasisAmple X (n • A) := hA.smul hn1
  haveI : FiniteDimensional k (L k (n • A)) := finiteDimensional_L hX.normal f hX.proj k hc hAn
  haveI : FiniteDimensional k V :=
    Submodule.finiteDimensional_of_le (fun g hg => ((hV g).1 hg).1)
  haveI hfd := finiteDimensional_sections (f := f) (tensorPowModule X Mo₁.M (n : ℤ))
  -- membership in `V'`
  have hmemV : ∀ s : Stacks.Bertini.globalSections k f (tensorPowModule X Mo₁.M (n : ℤ)),
      (ψ s : X.functionField) ≠ 0 →
      (s ∈ vanishingSections k f W Mo₁.M (n : ℤ) ↔
        x₀ ∈ (divisorOf (ψ s : X.functionField) + n • A).supp) := by
    intro s hs0
    show s ∈ LinearMap.ker (restrictionMap k f W (tensorPowModule X Mo₁.M (n : ℤ))) ↔ _
    rw [mem_ker_restriction_iff, ← hZ s]
    have hgs : ψ s ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
    have hsupp := Mm.support_eq (ψ s) hgs
    rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    constructor
    · intro h
      have hP : x₀ ∈ (Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support :=
        h (subset_closure rfl)
      have : x₀ ∈ ((Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support : Set X) := hP
      rw [hsupp] at this
      exact this
    · intro h
      have hP : x₀ ∈ ((Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support : Set X) := by
        rw [hsupp]; exact h
      intro x hx
      exact (Stacks.Divisors.zeroScheme X Mm.M (Mm.e (ψ s))).support.isClosed.closure_subset_iff.2
        (Set.singleton_subset_iff.2 hP) hx
  have hmem' : ∀ s ∈ vanishingSections k f W Mo₁.M (n : ℤ), (ψ s : X.functionField) ∈ V := by
    intro s hs
    rw [hV]
    refine ⟨(ψ s).2, ?_⟩
    by_cases h0 : (ψ s : X.functionField) = 0
    · exact Or.inl h0
    · exact Or.inr ((hmemV s h0).1 hs)
  let Θ : vanishingSections k f W Mo₁.M (n : ℤ) →ₗ[k] V :=
    (((L k (n • A)).subtype.comp ψ.toLinearMap).comp
      (vanishingSections k f W Mo₁.M (n : ℤ)).subtype).codRestrict _ (fun v => hmem' v.1 v.2)
  have hΘinj : Function.Injective Θ := by
    intro v w h
    have h1 := Subtype.ext_iff.1 h
    have h2 : ψ v.1 = ψ w.1 := Subtype.ext h1
    exact Subtype.ext (ψ.injective h2)
  have hΘsurj : Function.Surjective Θ := by
    intro g
    have hg := (hV g.1).1 g.2
    let s := ψ.symm ⟨g.1, hg.1⟩
    have hψs : ψ s = ⟨g.1, hg.1⟩ := ψ.apply_symm_apply _
    have hsV : s ∈ vanishingSections k f W Mo₁.M (n : ℤ) := by
      by_cases h0 : (g.1 : X.functionField) = 0
      · have : s = 0 := by
          apply ψ.injective
          rw [hψs, map_zero]; exact Subtype.ext h0
        rw [this]; exact Submodule.zero_mem _
      · have hne : (ψ s : X.functionField) ≠ 0 := by rw [hψs]; exact h0
        rw [hmemV s hne, hψs]
        exact hg.2.resolve_left h0
    refine ⟨⟨s, hsV⟩, ?_⟩
    apply Subtype.ext
    exact congrArg (fun x : ↥(L k (n • A)) => (x : X.functionField)) hψs
  let ΘE := LinearEquiv.ofBijective Θ ⟨hΘinj, hΘsurj⟩
  have hΘE : ∀ v, ((ΘE v : V) : X.functionField) = (ψ v.1 : X.functionField) := fun v => rfl
  haveI := hX.irreducible
  have hloc : ∀ s : vanishingSections k f W Mo₁.M (n : ℤ), (ψ s.1 : X.functionField) ≠ 0 →
      Bertini.zeroLocus (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec s) =
        (divisorOf (ψ s.1 : X.functionField) + n • A).supp := by
    intro s hs
    have hgs : ψ s.1 ≠ 0 := fun h => hs (congrArg Subtype.val h)
    have hsupp := Mm.support_eq (ψ s.1) hgs
    have := congrArg (fun D : X.IdealSheafData => (D.support : Set X)) (hZ s.1)
    simp only at this
    show ((zeroSchemeOfSection X (tensorPowModule X Mo₁.M (n : ℤ))
      (show Γ(tensorPowModule X Mo₁.M (n : ℤ), ⊤) from s.1)).support : Set X) = _
    rw [← this]
    exact hsupp
  let Φ : (Fin 2 → vanishingSections k f W Mo₁.M (n : ℤ)) ≃ₗ[k] V × V :=
    (LinearEquiv.piCongrRight (fun _ => ΘE)).trans (LinearEquiv.finTwoArrow k V)
  have hBp : ∀ p : V × V, (p.1 : X.functionField) ≠ 0 → (p.2 : X.functionField) ≠ 0 →
      HP647.pairBase (n • A) (p.1 : X.functionField) (p.2 : X.functionField) =
        ⋂ i, Bertini.zeroLocus (tensorPowModule X Mo₁.M (n : ℤ)) (Bertini.sec (Φ.symm p i)) := by
    intro p hp1ne hp2ne
    have e0 : (Φ.symm p) 0 = ΘE.symm p.1 := by simp [Φ]
    have e1 : (Φ.symm p) 1 = ΘE.symm p.2 := by simp [Φ]
    have hp1 : (ψ (Φ.symm p 0).1 : X.functionField) = (p.1 : X.functionField) := by
      rw [← hΘE, e0]; simp
    have hp2 : (ψ (Φ.symm p 1).1 : X.functionField) = (p.2 : X.functionField) := by
      rw [← hΘE, e1]; simp
    have hn0 : (ψ (Φ.symm p 0).1 : X.functionField) ≠ 0 := hp1 ▸ hp1ne
    have hn1' : (ψ (Φ.symm p 1).1 : X.functionField) ≠ 0 := hp2 ▸ hp2ne
    ext x
    simp only [HP647.pairBase, Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_two]
    rw [hloc _ hn0, hloc _ hn1', hp1, hp2]
  obtain ⟨s, hsV, t, htV, hs0, ht0, hdis⟩ := hex n hn V hV
  have hgood : ∃ s' : Fin 2 → vanishingSections k f W Mo₁.M (n : ℤ),
      Disjoint (⋂ i, Bertini.locus (s' i)) (closure ({y.1} : Set X)) := by
    refine ⟨Φ.symm (⟨s, hsV⟩, ⟨t, htV⟩), ?_⟩
    have := hBp (⟨s, hsV⟩, ⟨t, htV⟩) hs0 ht0
    refine Set.disjoint_left.2 fun b hbB hbZ => ?_
    have hbB' : b ∈ HP647.pairBase (n • A) s t := by
      rw [this]; exact hbB
    exact hdis b hbZ hbB'.1 hbB'.2
  have hgen := isGeneral_pair_disjoint f (tensorPowModule X Mo₁.M (n : ℤ))
    (vanishingSections k f W Mo₁.M (n : ℤ)) (closure ({y.1} : Set X)) isClosed_closure hgood
  have h1' := Bertini.IsGeneral.of_linearEquiv Φ.symm hgen
  obtain ⟨U₀, hU₀, hne₀, hP₀⟩ := IsGeneral.exists_open h1'
  refine ⟨U₀, hU₀, hne₀, fun p hp hp1ne hp2ne => ?_⟩
  rw [hBp p hp1ne hp2ne]
  exact hP₀ p hp

end KLOS.NicePencil.GenPos

end

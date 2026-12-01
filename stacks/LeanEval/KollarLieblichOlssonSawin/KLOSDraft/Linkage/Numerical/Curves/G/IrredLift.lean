module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLiftDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim

set_option maxSynthPendingDepth 3

/-!
# (GB) Bertini II + Serre: `exists_irreducible_lift` (book 8.9.5)

Let `W` be the reduced closed subscheme `⋃ closure {c i}`. For `M ≫ 0` the sections of `L^M`
vanishing on `W` generate `L^M` off `W` and form a system of image dimension `≥ 2`
(`IrredLiftExternal`). Then `V = k·t + H⁰(I_W ⊗ L^M)` is mobile of image dimension `≥ 2`, and
`core_bertini` (Bertini II, `bertini_irreducible`) gives `t' = t + u`, `u ∈ H⁰(I_W ⊗ L^M)`, with
irreducible zero locus avoiding `Sg`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow KLOS.Bertini KLOS

universe u

namespace KLOS.GProofs

open KLOS.GProofs.IrredLift

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

namespace IrredLift

/-- A point of height `1` on a surface has coheight `1`. -/
theorem coheight_eq_one_of_height_eq_one [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) {x : X} (hx : height x = 1) :
    coheight x = 1 := by
  have h := height_add_coheight_eq (f := f) x
  rw [hdim, hx] at h
  have h2 : ((1 : ℕ∞) + coheight x : ℕ∞) = 2 := by
    apply WithBot.coe_injective
    rw [WithBot.coe_add]
    convert h.symm using 1
    all_goals (norm_cast)
  generalize coheight x = c at h2 ⊢
  cases c with
  | top => simp at h2
  | coe n =>
    have : (1 : ℕ) + n = 2 := by exact_mod_cast h2
    have : n = 1 := by omega
    subst this; rfl

theorem coheight_eq_zero_of_closure_eq_univ {x : X} (h : closure {x} = Set.univ) :
    coheight x = 0 := by
  refine Order.coheight_eq_zero.2 ?_
  intro z _
  exact Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 (by rw [h]; trivial))

end IrredLift

/-- **(GB)** (Bertini II + Serre, book 8.9.5 proof). -/
theorem exists_irreducible_lift (hX : NPVar X k f)
    (hdim : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) {ι : Type} [Finite ι] [Nonempty ι]
    (c : ι → X) (hc : ∀ i, height (c i) = 1) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLa : Scheme.Modules.IsAmple X L) (Sg : Set X) (hSg : Sg.Finite) :
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∀ t : Γ(Nt L M, ⊤),
      (∀ i, c i ∉ zl L M t) → (∀ i, (closure {c i} ∩ zl L M t).Finite) →
      (∀ x ∈ Sg, x ∉ zl L M t) →
      ∃ t' : Γ(Nt L M, ⊤),
        (∀ i, (Stacks.Chow.zeroSchemeOfSection X (Nt L M) t').comap
            (Stacks.Chow.integralComponentAt (c i)).subschemeι =
          (Stacks.Chow.zeroSchemeOfSection X (Nt L M) t).comap
            (Stacks.Chow.integralComponentAt (c i)).subschemeι) ∧
        IsIrreducible (zl L M t') ∧ (∀ x ∈ Sg, x ∉ zl L M t') := by
  haveI := hX.charZero
  haveI : LocallyOfFiniteType f := inferInstance
  have hcod : ∀ i, coheight (c i) = 1 := fun i =>
    coheight_eq_one_of_height_eq_one (f := f) hdim (hc i)
  let Zc : TopologicalSpace.Closeds X :=
    ⟨⋃ i, closure {c i}, isClosed_iUnion_of_finite fun i => isClosed_closure⟩
  let W : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zc
  have hWs : (W.support : Set X) = ⋃ i, closure {c i} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal Zc
  have hWle : ∀ i, W ≤ integralComponentAt (c i) := fun i =>
    Scheme.IdealSheafData.vanishingIdeal_antimono (fun x hx =>
      Set.mem_iUnion.2 ⟨i, by simpa using hx⟩)
  have hne : (W.support : Set X) ≠ Set.univ := by
    intro hu
    have hη : genericPoint X ∈ (W.support : Set X) := hu ▸ Set.mem_univ _
    rw [hWs] at hη
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hη
    have hcl : closure {c i} = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← (genericPoint_spec X).def]
      exact closure_minimal (Set.singleton_subset_iff.2 hi) isClosed_closure
    have := coheight_eq_zero_of_closure_eq_univ hcl
    rw [hcod i] at this
    exact one_ne_zero this
  obtain ⟨M₀, hM₀⟩ := exists_vanishing_generated (f := f) L hLa W
  obtain ⟨M₂, hM₂⟩ := exists_vanishing_imageDimGE (f := f) L hX hdim hLa W hne
  refine ⟨max M₀ M₂, fun M hM t hct _ hSgt => ?_⟩
  haveI : Stacks.Ample.IsInvertibleModule X (Nt L M) :=
    Stacks.SheafOfModules.Invertible.tensorPower_isInvertible _ _ _ _
  haveI := finiteDimensional_globalSections (f := f) (Nt L M)
  exact core_bertini (f := f) (Nt L M) W c hcod hWle hWs
    (hM₀ M (le_trans (le_max_left _ _) hM)) (hM₂ M (le_trans (le_max_right _ _) hM)) Sg hSg t hct hSgt

end KLOS.GProofs

end

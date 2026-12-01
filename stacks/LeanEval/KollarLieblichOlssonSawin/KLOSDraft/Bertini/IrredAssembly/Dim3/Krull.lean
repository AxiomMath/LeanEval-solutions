module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Krull

set_option maxSynthPendingDepth 3

/-!
# Components of a divisor of a section are of codimension one (dim3, step K)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Dim3

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- (Krull's Hauptidealsatz.) Let `X` be an integral locally noetherian scheme, `σ` a section of
a line bundle not vanishing at the generic point, and `C ⊆ Z(σ)` a maximal irreducible subset of
`Z(σ)` (an irreducible component). Then the generic point of `C` is a point of codimension one:
`C` contains a codimension-one point. -/
theorem exists_codimOne_mem_of_isMaximalIrreducible [IsIntegral X] [IsLocallyNoetherian X]
    (σ : Γ(L, ⊤)) (hσ : genericPoint X ∉ zeroLocus L σ) (C : Set X) (hCsub : C ⊆ zeroLocus L σ)
    (hCirr : IsIrreducible C)
    (hCmax : ∀ C' : Set X, C ⊆ C' → C' ⊆ zeroLocus L σ → IsIrreducible C' → C' = C) :
    ∃ z : KLOS.CodimOne X, z.1 ∈ C := by
  have hZ : IsClosed (zeroLocus L σ) := KLOS.Bertini.Jouanolou.Ratio.isClosed_zeroLocus σ
  have hCcl : IsClosed C := by
    have := hCmax (closure C) subset_closure (closure_minimal hCsub hZ) hCirr.closure
    rw [← this]; exact isClosed_closure
  set c := hCirr.genericPoint with hcdef
  have hcgen : IsGenericPoint c C := by
    have := hCirr.isGenericPoint_genericPoint_closure
    rwa [hCcl.closure_eq] at this
  have hcC : c ∈ C := hcgen.mem
  have key : ∀ y, y ∈ zeroLocus L σ → c ∈ closure ({y} : Set X) → y = c := by
    intro y hy hcy
    have h1 : C ⊆ closure ({y} : Set X) := by
      rw [← hcgen.def]; exact closure_minimal (by simpa using hcy) isClosed_closure
    have h2 : closure ({y} : Set X) ⊆ zeroLocus L σ := closure_minimal (by simpa using hy) hZ
    have h3 := hCmax _ h1 h2 isIrreducible_singleton.closure
    have hyC : y ∈ C := by
      rw [← h3]; exact subset_closure rfl
    have hcy' : c ⤳ y := specializes_iff_mem_closure.mpr (by rw [hcgen.def]; exact hyC)
    exact ((specializes_iff_mem_closure.mpr hcy).antisymm hcy').eq
  have hcne : c ≠ genericPoint X := fun h => hσ (h ▸ hCsub hcC)
  obtain ⟨W, hW, hcW, a, ha⟩ := KLOS.Bertini.Jouanolou.Local.exists_affineOpen_zeroLocus_eq σ c
  haveI : Nonempty W := ⟨⟨c, hcW⟩⟩
  let m := (hW.primeIdealOf ⟨c, hcW⟩)
  have ham : a ∈ m.asIdeal := by
    rw [KLOS.Bertini.Jouanolou.Krull.mem_primeIdealOf_iff]
    exact (ha c hcW).mp (hCsub hcC)
  have hmin : m.asIdeal ∈ (Ideal.span {a}).minimalPrimes := by
    refine ⟨⟨m.isPrime, Ideal.span_le.mpr (by simpa using ham)⟩, ?_⟩
    rintro q ⟨hq, haq⟩ hqm
    let qs : PrimeSpectrum Γ(X, W) := ⟨q, hq⟩
    have hyW : hW.fromSpec qs ∈ W := by
      have h : hW.fromSpec qs ∈ Set.range hW.fromSpec := ⟨qs, rfl⟩
      rw [hW.range_fromSpec] at h
      exact h
    have hinj : Function.Injective hW.fromSpec :=
      (inferInstance : IsOpenImmersion hW.fromSpec).base_open.injective
    have hpid : hW.primeIdealOf ⟨hW.fromSpec qs, hyW⟩ = qs :=
      hinj (hW.fromSpec_primeIdealOf ⟨hW.fromSpec qs, hyW⟩)
    have haqs : a ∈ q := haq (Ideal.subset_span rfl)
    have hyZ : hW.fromSpec qs ∈ zeroLocus L σ := by
      refine (ha _ hyW).mpr ?_
      rw [← KLOS.Bertini.Jouanolou.Krull.mem_primeIdealOf_iff hW a ⟨hW.fromSpec qs, hyW⟩, hpid]
      exact haqs
    have hspec : qs ⤳ m := (PrimeSpectrum.le_iff_specializes qs m).mp hqm
    have hspec' : hW.fromSpec qs ⤳ c := by
      have := hspec.map hW.fromSpec.continuous
      rwa [show hW.fromSpec m = c from hW.fromSpec_primeIdealOf ⟨c, hcW⟩] at this
    have hyc := key _ hyZ (specializes_iff_mem_closure.mp hspec')
    have hqm' : qs = m := by
      apply hinj
      rw [hyc]
      exact (hW.fromSpec_primeIdealOf ⟨c, hcW⟩).symm
    exact hqm' ▸ le_rfl
  haveI : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have hht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  have hle : Order.coheight c ≤ 1 := by
    let := X.presheaf.algebra_section_stalk ⟨c, hcW⟩
    have h := (hW.isLocalization_stalk ⟨c, hcW⟩).ringKrullDim_eq_height
    rw [ringKrullDim_stalk_eq_coheight] at h
    have h2 : (Order.coheight c : WithBot ℕ∞) ≤ 1 := by
      rw [h]; exact_mod_cast hht
    exact_mod_cast h2
  have hge : 1 ≤ Order.coheight c := by
    have hlt : c < genericPoint X :=
      lt_of_le_not_ge (Scheme.le_iff_specializes.2 (genericPoint_specializes c)) (fun h => hcne
        ((Scheme.le_iff_specializes.1 h).antisymm (genericPoint_specializes c) |>.eq))
    have := Order.coheight_add_one_le hlt
    exact le_trans (by simp) this
  exact ⟨⟨c, le_antisymm hle hge⟩, hcC⟩

end KLOS.Bertini.Dim3

end

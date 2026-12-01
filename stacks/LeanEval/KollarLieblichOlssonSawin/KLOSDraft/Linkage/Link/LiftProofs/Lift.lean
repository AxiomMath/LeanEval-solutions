module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Bertini
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSystemFiniteness
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Core of `exists_goodLift` (book 8.6.2), assembled from the helper nodes

For `m ≫ 0`: lift `τ` to `s₀` (Serre surjectivity), let `W` be the sections vanishing on `T`, the system
`U = W + k s₀` is base point free (`serre_generated`), a general member of `U` is nonzero, irreducible,
avoids `S` and meets each `W' ∈ Ws` irreducibly (`isGeneral_good`), and it is a lift after
translating to `s₀ + W` (`exists_affine_translate`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

open KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- Restriction of sections to a closed subscheme (any morphism `ι : T ⟶ X`) as a `k`-linear map. -/
def resLin {T : Scheme.{u}} (ι : T ⟶ X) (M : X.Modules) :
    Stacks.Bertini.globalSections k f M →ₗ[k]
      Stacks.Bertini.globalSections k (ι ≫ f) ((Scheme.Modules.pullback ι).obj M) where
  toFun s := pullbackGlobalSections ι M s
  map_add' s t := map_add (ConcreteCategory.hom (pullbackGlobalSections ι M)) s t
  map_smul' _ s := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul ι M _ s

theorem resLin_apply {T : Scheme.{u}} (ι : T ⟶ X) (M : X.Modules)
    (s : Stacks.Bertini.globalSections k f M) : resLin (f := f) ι M s = pullbackGlobalSections ι M s :=
  rfl

/-- Existence of a good member in the translate `a₀ + ker(res)`, for an abstract ample `M`. -/
theorem exists_good_member {n r : ℕ} [IsIntegral X] [IsLocallyNoetherian X] (h : Hr X k f n r)
    (M : X.Modules) [IsInvertibleModule X M] (hM : Scheme.Modules.IsAmple X M)
    [FiniteDimensional k (Stacks.Bertini.globalSections k f M)] {T : Scheme.{u}} (ι : T ⟶ X) (a₀ : Stacks.Bertini.globalSections k f M)
    (hgen : ∀ x : X, x ∉ Set.range ι → ∃ s : Γ(M, ⊤), pullbackGlobalSections ι M s = 0 ∧
      x ∈ Stacks.Ample.nonvanishingLocus M s)
    (hnv : ∀ y : T, ι y ∈ Stacks.Ample.nonvanishingLocus M (secA a₀))
    (S : Set X) (hS : S.Finite) (Ws : Set (Set X)) (hWs : Ws.Finite)
    (hW : ∀ W ∈ Ws, IsClosed W ∧ IsIrreducible W ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim W)
    (Extra : Γ(M, ⊤) → Prop)
    (hex : ∀ P : Stacks.Bertini.globalSections k f M → Prop,
      IsGeneral (k := k) (V := (LinearMap.ker (resLin (f := f) ι M) ⊔ Submodule.span k {a₀} :
        Submodule k _)) (fun v => P v) →
      (∀ c : k, c ≠ 0 → ∀ v, P v → P (c • v)) →
      ∃ w ∈ LinearMap.ker (resLin (f := f) ι M), P (a₀ + w) ∧ Extra (secA (a₀ + w))) :
    ∃ s : Γ(M, ⊤), pullbackGlobalSections ι M s = pullbackGlobalSections ι M (secA a₀) ∧ s ≠ 0 ∧
      IsIrreducible (Stacks.Ample.nonvanishingLocus M s)ᶜ ∧
      Disjoint (Stacks.Ample.nonvanishingLocus M s)ᶜ S ∧
      (∀ W ∈ Ws, IsIrreducible (W ∩ (Stacks.Ample.nonvanishingLocus M s)ᶜ)) ∧ Extra s := by
  haveI := h.np.isProper
  haveI := h.np.charZero
  let W : Submodule k (Stacks.Bertini.globalSections k f M) := LinearMap.ker (resLin (f := f) ι M)
  let U : LinSys f M := W ⊔ Submodule.span k {a₀}
  haveI : FiniteDimensional k U := inferInstance
  have hbpf : IsBaseFree U := by
    intro x
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨y, rfl⟩ := hx
      refine ⟨a₀, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), ?_⟩
      change ι y ∉ KLOS.Bertini.zeroLocus M (secA a₀)
      rw [← compl_nonvanishingLocus_eq M]
      exact fun hc => hc (hnv y)
    · obtain ⟨s, hs0, hsx⟩ := hgen x hx
      refine ⟨(s : Stacks.Bertini.globalSections k f M), Submodule.mem_sup_left ?_, ?_⟩
      · exact hs0
      · change x ∉ KLOS.Bertini.zeroLocus M s
        rw [← compl_nonvanishingLocus_eq M]
        exact fun hc => hc hsx
  have hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    have h1 : 1 ≤ r := by rcases h.adm with rfl | ⟨rfl, _⟩ <;> omega
    rw [h.dim]
    have : 2 ≤ n := by have := h.lt; omega
    exact_mod_cast this
  have hgood := isGeneral_good h.np hM U hbpf hdim S hS Ws hWs hW
  let P : Stacks.Bertini.globalSections k f M → Prop := fun a => secA a ≠ 0 ∧
    IsIrreducible (KLOS.Bertini.zeroLocus M (secA a)) ∧ Disjoint (KLOS.Bertini.zeroLocus M (secA a)) S ∧
      ∀ W ∈ Ws, IsIrreducible (W ∩ KLOS.Bertini.zeroLocus M (secA a))
  have hscale : ∀ (c : k), c ≠ 0 → ∀ v, P v → P (c • v) := by
    intro c hc v hv
    simp only [P, zeroLocus_smul M c hc v]
    refine ⟨?_, hv.2⟩
    intro h0
    have h1 : c • v = 0 := h0
    exact hv.1 ((smul_eq_zero.1 h1).resolve_left hc)
  obtain ⟨w, hwW, hw, hex'⟩ := hex P hgood hscale
  refine ⟨secA (a₀ + w), ?_, hw.1, ?_, ?_, ?_, hex'⟩
  · have hw0 : resLin (f := f) ι M w = 0 := hwW
    have : resLin (f := f) ι M (a₀ + w) = resLin (f := f) ι M a₀ := by rw [map_add, hw0, add_zero]
    exact this
  · rw [compl_nonvanishingLocus_eq M]; exact hw.2.1
  · rw [compl_nonvanishingLocus_eq M]; exact hw.2.2.1
  · rw [compl_nonvanishingLocus_eq M]; exact hw.2.2.2

/-- **Core of 8.6.2.** -/
theorem exists_lift_core {n r : ℕ} [IsIntegral X] [IsLocallyNoetherian X] (h : Hr X k f n r)
    (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L) (S : Set X) (hS : S.Finite) {T : Scheme.{u}} (ι : T ⟶ X) [IsClosedImmersion ι]
    (hdisj : Disjoint S (Set.range ι)) (Ws : Set (Set X)) (hWs : Ws.Finite)
    (hW : ∀ W ∈ Ws, IsClosed W ∧ IsIrreducible W ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim W) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ τ : SecAlong ι L m, Stacks.Ample.nonvanishingLocus _ τ = Set.univ →
      ∃ (H : CodimOne X) (s : Γ(tensorPowModule X L m, ⊤)),
        pullbackGlobalSections ι _ s = τ ∧ (Stacks.Ample.nonvanishingLocus _ s)ᶜ = PD H ∧
          Disjoint (PD H) S ∧ ∀ W ∈ Ws, IsIrreducible (W ∩ PD H) := by
  haveI := h.np.isProper
  haveI := h.np.charZero
  obtain ⟨m₁, hm₁⟩ := serre_surjective h.np L hL ι
  obtain ⟨m₂, hm₂⟩ := serre_generated h.np L hL ι
  refine ⟨max (max m₁ m₂) 1, fun m hm τ hτ => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm3 : 0 < m := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hm)
  obtain ⟨s₀, hs₀⟩ := hm₁ m hm1 τ
  have hMamp : Scheme.Modules.IsAmple X (tensorPowModule X L m) :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple X _).1 (isAmple_tensorPowModule L hL hm3)
  have hnv : ∀ y : T, ι y ∈ Stacks.Ample.nonvanishingLocus (tensorPowModule X L m) (secA (k := k) (f := f) s₀) := by
    intro y
    have hy : y ∈ Stacks.Ample.nonvanishingLocus _ τ := by rw [hτ]; trivial
    rw [← hs₀, nonvanishingLocus_pullbackGlobalSections] at hy
    exact hy
  let a₀ : Stacks.Bertini.globalSections k f (tensorPowModule X L m) := s₀
  obtain ⟨s, hs, hs0, hirr, hdS, hWI, -⟩ := exists_good_member h (tensorPowModule X L m) hMamp ι a₀
    (hm₂ m hm2) hnv S hS Ws hWs hW (fun _ => True) (fun P hP hsc => by
      obtain ⟨w, hw, hPw⟩ : ∃ w ∈ LinearMap.ker (resLin (f := f) ι (tensorPowModule X L m)), P (a₀ + w) :=
        exists_affine_translate (k := k) _ _ a₀ rfl P hP hsc
      exact ⟨w, hw, hPw, trivial⟩)
  obtain ⟨H, hH⟩ := exists_codimOne_of_irreducible _ s hs0 hirr
  refine ⟨H, s, hs.trans hs₀, hH, ?_, ?_⟩
  · rw [← hH]; exact hdS
  · intro W hWm; rw [← hH]; exact hWI W hWm

end KLOS.Link.Lift

end

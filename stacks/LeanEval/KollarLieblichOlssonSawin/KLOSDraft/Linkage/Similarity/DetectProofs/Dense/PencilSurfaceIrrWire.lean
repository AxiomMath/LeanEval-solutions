module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrCodim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrGalois

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C: wiring `ReducibleCodimQ` (codimension `≥ 2`) to `IrrQ` (irreducibility of the members)

Given the codimension claim for the surface `ι : Zs ⟶ X` and a section `σ'`, the line algebra
`exists_poly_line_misses` gives a nonzero polynomial `P` in the coordinates of `τ'` (w.r.t. a
`k`-basis of `V = Γ(Zs, ι^*A^{m₁})`, finite-dimensional) such that for `P(τ') ≠ 0` all geometric
members `M_u` (`u ∈ k̄^×`) and `M_∞` are irreducible.  The members over `k`-points `u` are images of
the geometric ones, and the members over closed points of `ℙ¹_k` are handled by Galois descent
(`isIrreducible_pencilFormZero_of_geom`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- Irreducibility of the members for the pencil `(σ', τ')`, generic `τ'`. -/
def IrrQ (xs : Finset (CodimOne X)) (m₁ : ℕ) : Prop :=
  ∀ σ' : Γ(resMod ι A m₁, ⊤), ∃ G' : Set (∀ _ : Fin 1, Γ(resMod ι A m₁, ⊤)),
    IsGeneric (ι ≫ f) (fun _ : Fin 1 => resMod ι A m₁) G' ∧
    ∀ τ' ∈ G', IrrFacts (ι ≫ f) (resMod ι A m₁) σ' (τ' 0)

theorem SurfUniform.mono {c : ℕ} {xs : Finset (CodimOne X)}
    {Q₁ Q₂ : ∀ (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
      [IsClosedImmersion ι] (m₁ : ℕ), Prop}
    (h : SurfUniform (c := c) f A xs Q₁)
    (himp : ∀ (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
      [IsClosedImmersion ι] (m₁ : ℕ), Q₁ Zs ι m₁ → Q₂ Zs ι m₁) :
    SurfUniform (c := c) f A xs Q₂ := by
  obtain ⟨a₁, ha₁, N, h⟩ := h
  refine ⟨a₁, ha₁, N, fun m' hm' => ?_⟩
  obtain ⟨M₂, U, hU, hQ⟩ := h m' hm'
  exact ⟨M₂, U, hU, fun s' hs' Zs _ _ ι _ hw m₁ hm ha => himp Zs ι m₁ (hQ s' hs' Zs ι hw m₁ hm ha)⟩

section General

variable {Z : Scheme.{u}} (gS : Z ⟶ Spec (.of k)) (K' : Type u) [Field K'] [Algebra k K']
  (L : Z.Modules)

/-- Geometric members of `(σ, τ)` are irreducible when the coordinate vectors avoid `R`. -/
theorem bcMember_irr_of_avoid {J : Type} [Fintype J]
    (b : letI := kModule gS L; Module.Basis J k Γ(L, ⊤)) (σ τ : Γ(L, ⊤))
    (h : letI := kModule gS L
      (fun i => algebraMap k K' (b.repr τ i)) ∉ bcRed gS K' L (fun i => b i) ∧
      ∀ u : K', u ≠ 0 →
        (fun i => algebraMap k K' (b.repr σ i) + u * algebraMap k K' (b.repr τ i)) ∉
          bcRed gS K' L (fun i => b i)) :
    ∀ p : Option K', p ≠ some 0 → IsIrreducible (bcMember gS K' L σ τ p) := by
  letI := kModule gS L
  intro p hp
  cases p with
  | none =>
    have := h.1
    simp only [bcRed, Set.mem_setOf_eq, not_not] at this
    simp only [bcMember]
    rw [bcSec_expand gS K' L b τ]
    exact this
  | some u =>
    have hu : u ≠ 0 := fun h0 => hp (by rw [h0])
    have := h.2 u hu
    simp only [bcRed, Set.mem_setOf_eq, not_not] at this
    simp only [bcMember]
    rw [bcSec_expand gS K' L b τ, bcSec_expand gS K' L b σ, bcComb_add_smul]
    exact this

end General

/-- **Leaf C, wiring.** -/
theorem irrQ_of_reducibleCodim (hX : NPVar X k f) (xs : Finset (CodimOne X)) (m₁ : ℕ)
    (h : ReducibleCodimQ (f := f) ι A m₁) : IrrQ (f := f) ι A xs m₁ := by
  classical
  intro σ'
  letI := kModule (ι ≫ f) (resMod ι A m₁)
  haveI := finiteDimensional_Γ_res ι A hX m₁
  let bs := Module.finBasis k Γ(resMod ι A m₁, ⊤)
  have hc := h _ bs
  obtain ⟨P, hP0, hP⟩ := exists_poly_line_misses (K' := AlgebraicClosure k) hc
    (fun i => bs.repr σ' i)
  refine ⟨{t | MvPolynomial.eval (fun i => bs.repr (t 0) i) P ≠ 0}, ?_, ?_⟩
  · refine ⟨fun _ => Module.finrank k Γ(resMod ι A m₁, ⊤), fun _ => bs,
      MvPolynomial.rename (fun i => (⟨0, i⟩ : Σ _ : Fin 1, Fin (Module.finrank k Γ(resMod ι A m₁, ⊤)))) P,
      ?_, fun t ht => ?_⟩
    · intro h0
      have hinj := MvPolynomial.rename_injective (R := k)
        (fun i => (⟨0, i⟩ : Σ _ : Fin 1, Fin (Module.finrank k Γ(resMod ι A m₁, ⊤))))
        (fun a b hab => by simpa using hab)
      exact hP0 (hinj (by rw [h0, map_zero]))
    · rw [MvPolynomial.eval_rename] at ht
      exact ht
  · intro τ' hτ
    have hmem := hP (fun i => bs.repr (τ' 0) i) hτ
    have hgeo := bcMember_irr_of_avoid (ι ≫ f) (AlgebraicClosure k) (resMod ι A m₁) bs σ' (τ' 0) hmem
    refine ⟨fun u hu => ?_, fun g hh hirr hX0 => ?_⟩
    · have hv : algebraMap k (AlgebraicClosure k) u ≠ 0 := by simpa using hu
      have hm := hgeo (some (algebraMap k (AlgebraicClosure k) u)) (by
        intro h0; exact hv (Option.some.inj h0))
      have key : zeroSetOf (resMod ι A m₁) (KLOS.pencilSec (resMod ι A m₁) σ' (τ' 0) u (ι ≫ f)) =
          bcP (ι ≫ f) (AlgebraicClosure k) ''
            bcMember (ι ≫ f) (AlgebraicClosure k) (resMod ι A m₁) σ' (τ' 0)
              (some (algebraMap k (AlgebraicClosure k) u)) := by
        rw [← bcP_image_preimage (ι ≫ f) (AlgebraicClosure k)
          (zeroSetOf (resMod ι A m₁) (KLOS.pencilSec (resMod ι A m₁) σ' (τ' 0) u (ι ≫ f))),
          zeroSetOf_bcSec]
        congr 2
        simp only [KLOS.pencilSec, bcMember, bcSec_add, bcSec_smul]
      rw [key]
      exact hm.image _ (bcP (ι ≫ f) (AlgebraicClosure k)).base.hom.continuous.continuousOn
    · exact isIrreducible_pencilFormZero_of_geom (ι ≫ f) (AlgebraicClosure k) (resMod ι A m₁)
        σ' (τ' 0) g hh hirr hX0 (fun p _ hp => hgeo p hp)

end KLOS.Lsim.Dense

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Decomposition of `surface_pencil_uniform`: definitions and the assembly lemmas

`PencilData` (PencilDefs) is the conjunction of four independent groups of facts about a pencil
`(σ, τ)` on a surface `S`, whose zero set `Z(σ)` has the components `c i`:

* `PencilShape L σ c` : `c` is injective and `Z(σ) = ⋃ closure {c i}` (choice of `σ`: Bertini II
  for the reflexive sheaf `𝒪(m₁H − Σ D_x)`, leaf `PencilSurfaceMobile`);
* `BaseFacts L σ τ c` : finite base locus of closed points, private base point on each component
  (G5; leaf `PencilSurfaceBase`);
* `SmoothFacts gS L σ τ` : regular locus `V`, cofinite `G` of smooth integral members inside `V`,
  an irreducible member `closure {b}` (G6; leaf `PencilSurfaceSmooth`);
* `IrrFacts gS L σ τ` : every member `σ + uτ`, `u ≠ 0`, is irreducible (non-composite pencil;
  leaf `PencilSurfaceIrr`).

`SurfUniform Q` says that a per-surface property `Q` holds for all `m₁ ≥ M₂` divisible by `a₁` on
every good surface `S_{s'}` with `s'` in a generic set `U` (the uniformity over the family of
general surfaces).  Generic sets intersect, so `SurfUniform` is closed under `∧`
(`SurfUniform.and`), which is how the leaves are combined.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

section Facts

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  (gS : S ⟶ Spec (.of K)) {W : Type u}
  (L : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  (s₀ s₁ : Γ(L, ⊤)) (c : Option W → CodimOne S)

/-- `c` lists distinct codimension-one points whose closures are the components of `Z(s₀)`. -/
def PencilShape : Prop :=
  Function.Injective c ∧ zeroSetOf L s₀ = ⋃ i, closure {(c i).1}

/-- Finite base locus of closed points and a private base point on each component (G5). -/
def BaseFacts : Prop :=
  ∃ (r : ℕ) (p : Fin r → S), Function.Injective p ∧ (∀ i, IsClosed ({p i} : Set S)) ∧
    zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p ∧
    ∀ i, ∃ q : Fin r, p q ∈ closure {(c i).1} ∧ ∀ i' ≠ i, p q ∉ closure {(c i').1}

include L in
/-- Smooth integral general members inside the regular locus (G6), and an irreducible member
`closure {b}` with parameter `u₁ ≠ 0`. -/
def SmoothFacts : Prop :=
  ∃ (V : S.Opens), (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)} ∧
    ∃ G : Set K, Gᶜ.Finite ∧ (0 : K) ∉ G ∧
      (∀ u ∈ G, IsIntegral (KLOS.pencilMember L s₀ s₁ u gS) ∧
        IsLocallyNoetherian (KLOS.pencilMember L s₀ s₁ u gS) ∧
        SmoothOfRelativeDimension 1
          ((Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ u gS)).subschemeι ≫ gS) ∧
        Set.range (Stacks.Chow.zeroSchemeOfSection S L
          (KLOS.pencilSec L s₀ s₁ u gS)).subschemeι ⊆ V) ∧
      ∃ (b : CodimOne S) (u₁ : K), u₁ ≠ 0 ∧
        closure {b.1} = zeroSetOf L (KLOS.pencilSec L s₀ s₁ u₁ gS)

include gS in
/-- All members `σ + uτ`, `u ≠ 0`, are irreducible, and so is every member `M_g = Z(g(σ,τ))` over a
closed point of `ℙ¹_K` (`g` an irreducible binary form not associated to `X₀`, the special member):
no member other than the special one is geometrically reducible, so `PencilData.badDiv` can be
taken empty. -/
def IrrFacts : Prop :=
  (∀ u : K, u ≠ 0 → IsIrreducible (zeroSetOf L (KLOS.pencilSec L s₀ s₁ u gS))) ∧
  ∀ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree → Irreducible g →
    ¬ Associated g (MvPolynomial.X 0) →
    IsIrreducible (KLOS.pencilFormZero L s₀ s₁ gS g)

/-- Assembly of `PencilData` from its four groups of facts. -/
theorem pencilData_of_facts (hsh : PencilShape L s₀ c) (hb : BaseFacts L s₀ s₁ c)
    (hs : SmoothFacts gS L s₀ s₁) (hi : IrrFacts gS L s₀ s₁) :
    ∃ P : PencilData gS L s₀ s₁ c, P.badDiv = ∅ := by
  obtain ⟨hinj, hz⟩ := hsh
  obtain ⟨r, p, hpi, hpc, hbase, hpriv⟩ := hb
  obtain ⟨V, hV, G, hGc, h0, hG, b, u₁, hu₁, hbu⟩ := hs
  obtain ⟨hirr, hform⟩ := hi
  exact ⟨⟨hinj, hz, r, p, hpi, hpc, hbase, hpriv, V, hV, G, hGc, h0, hG, hirr, ∅, by simp,
    fun g hh hg h0 hred _ _ => (hred (hform g hh hg h0)).elim, b, u₁, hu₁, hbu⟩, rfl⟩

end Facts

section SurfPencil0

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- `SurfacePencil` with the extra information that the pencil has no extra bad divisors
(`PencilData.badDiv = ∅`): the shape in which the surface leaves deliver pencils. -/
def SurfacePencil0 (xs : Finset (CodimOne X)) (m₁ : ℕ) : Prop :=
  ∃ σ' : Γ(resMod ι A m₁, ⊤), ∃ G' : Set (∀ _ : Fin 1, Γ(resMod ι A m₁, ⊤)),
    IsGeneric (ι ≫ f) (fun _ : Fin 1 => resMod ι A m₁) G' ∧
    ∀ τ' ∈ G', ∀ wx : xs → CodimOne Zs,
      (∀ x, ι '' closure {(wx x).1} = closure {x.1.1} ∩ Set.range ι) →
      ∃ d₀ : CodimOne Zs,
        ∃ P : PencilData (ι ≫ f) (resMod ι A m₁) σ' (τ' 0)
          (fun i : Option xs => i.elim d₀ wx), P.badDiv = ∅

end SurfPencil0

section Uniform

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] (A : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
  (xs : Finset (CodimOne X)) {c : ℕ}

/-- A per-surface property `Q` holds uniformly on the general surfaces: there are `a₁ > 0` and `M₀`
such that for each `m'` with all `m' j ≥ M₀` there are `M₂` and a generic set `U` of tuples `s'` with
`Q Zs ι m₁` for every good model `ι : Zs ⟶ X` of `s' ∈ U` and all `m₁ ≥ M₂` divisible by `a₁`.

(The threshold `M₀` on the degrees `m'` of the complete intersection is necessary: for tiny `m'` the
linear systems `|A^{m' j}|` may be pencils whose base curve lies on every `S_{s'}`, e.g. `D_x ∩ S`
and `D_{x'} ∩ S` then coincide.) -/
def SurfUniform (Q : ∀ (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
    [IsClosedImmersion ι] (m₁ : ℕ), Prop) : Prop :=
  ∃ a₁ : ℕ, 0 < a₁ ∧ ∃ M₀ : ℕ, ∀ m' : Fin c → ℕ, (∀ j, M₀ ≤ m' j) → ∃ M₂ : ℕ,
    ∃ U : Set (∀ j, Γ(tpow X A (m' j), ⊤)),
      IsGeneric f (fun j : Fin c => tpow X A (m' j)) U ∧
      ∀ s' ∈ U, ∀ (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
        [IsClosedImmersion ι], CIWit f ι A m' s' xs →
        ∀ m₁ : ℕ, M₂ ≤ m₁ → a₁ ∣ m₁ → Q Zs ι m₁

variable {f A xs}

theorem SurfUniform.and {Q₁ Q₂ : ∀ (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs]
    (ι : Zs ⟶ X) [IsClosedImmersion ι] (m₁ : ℕ), Prop}
    (h₁ : SurfUniform (c := c) f A xs Q₁) (h₂ : SurfUniform (c := c) f A xs Q₂) :
    SurfUniform (c := c) f A xs (fun Zs _ _ ι _ m₁ => Q₁ Zs ι m₁ ∧ Q₂ Zs ι m₁) := by
  obtain ⟨a₁, ha₁, N₁, h₁⟩ := h₁
  obtain ⟨a₂, ha₂, N₂, h₂⟩ := h₂
  refine ⟨a₁ * a₂, Nat.mul_pos ha₁ ha₂, max N₁ N₂, fun m' hm' => ?_⟩
  obtain ⟨M₁, U₁, hU₁, hQ₁⟩ := h₁ m' fun j => (le_max_left _ _).trans (hm' j)
  obtain ⟨M₂, U₂, hU₂, hQ₂⟩ := h₂ m' fun j => (le_max_right _ _).trans (hm' j)
  refine ⟨max M₁ M₂, U₁ ∩ U₂, hU₁.inter hU₂, fun s' hs' Zs _ _ ι _ hw m₁ hm ha => ?_⟩
  exact ⟨hQ₁ s' hs'.1 Zs ι hw m₁ (le_trans (le_max_left _ _) hm) (dvd_trans (dvd_mul_right _ _) ha),
    hQ₂ s' hs'.2 Zs ι hw m₁ (le_trans (le_max_right _ _) hm) (dvd_trans (dvd_mul_left _ _) ha)⟩

end Uniform

end KLOS.Lsim.Dense

end

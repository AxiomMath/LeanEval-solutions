module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceMobile
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrr

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Step (3) of 8.5.12: the pencil on the general surface `S` (Bertini II / smooth, G5, G6)

For a general complete-intersection surface `S ⊂ X` (a normal projective surface over `k`, Lefschetz
good, meeting each `D_x` in an irreducible curve `Dₓ|_S`), and `m₁ ≫ 0` divisible by `a₁`:

* (3a) a section `σ` of `A^{m₁}|_S` cutting out `D₀ + Σ_x D_x` (as Weil divisors on `S`;
  `D₀` an irreducible member of the mobile system `|m₁H - Σ_x D_x|` of the reflexive sheaf
  `𝒪_S(m₁ H - Σ D_x)`; Bertini irreducible II `bertini_16_irreducible`);
* (3b) for general `τ`: the base locus `Z(σ) ∩ Z(τ)` is a finite set of closed points of the regular
  locus (as `τ` is nonzero at the finitely many singular points), each component `D₀, D_x` has a
  private base point (G5: `τ|_{D}` has zeros off the finitely many points of `D ∩ (other components)`
  since `A^{m₁}|_D` is globally generated of positive degree), all but finitely many members are
  smooth integral curves in the regular locus (G6: `bertini_16_smooth` off the base locus + local
  computation at the base points; generic smoothness on the blow-up), and every member except the
  special one is irreducible (reducible members form a subset of codimension `≥ 2` in
  `|A^{m₁}|_S|` and a general line through the point `[σ]` meets it only in `[σ]`).

**Decomposition.**  The four groups of facts making up `PencilData` are the leaves
`surface_mobile_section` (PencilSurfaceMobile; choice of `σ`), `surface_base_locus`
(PencilSurfaceBase; G5), `surface_smooth_members` (PencilSurfaceSmooth; G6) and
`surface_irr_members` (PencilSurfaceIrr; non-composite pencil), each stated as a `SurfUniform`
property (uniform thresholds on a generic set of `s'`); `surface_pencil_uniform` is the wiring
(`SurfUniform.and`, `pencilData_of_facts`, intersection of generic sets).

The thresholds depend on the surface; since `M₁` and the dense set `T` of the final statement are
chosen before the surface, the statement is *uniform* over a Zariski dense subset (the family of
general surfaces `S_{s'}` is a flat family of bounded type; Noetherian induction on its base).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- **Leaf (3a+3b, uniform version).**  There is `a₁ > 0` such that for every `m'` and every
Zariski dense set `T₀` of tuples `s'` having a good model, there are `M₂` and a Zariski dense
subset `T₁ ⊆ T₀` such that for each `s' ∈ T₁`, any good model `ι : Zs ⟶ X` of `s'`, and
all `m₁ ≥ M₂` with `a₁ ∣ m₁`, `SurfacePencil0 f A xs ι m₁` holds (σ' and a generic set of τ'
with `PencilData`).

The dense subset `T₁` is `T₀ ∩ U` for a nonempty Zariski open `U` over which all thresholds in the
per-surface proof are bounded.  `a₁` is such that `A^{a₁}` is very ample on `X` (so its
restrictions to every surface are very ample, in particular base point free).
**Possible problem to check**: that reducible members of `|A^{m₁}|_S|` have codimension `≥ 2`
(needed for "every member `≠ σ` irreducible"); if it failed, `PencilData.irr` would have to be
weakened and `rankOne` (PencilRank) re-derived. -/
theorem surface_pencil_uniform (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X)) :
    ∃ a₁ : ℕ, 0 < a₁ ∧ ∃ M₀ : ℕ, ∀ (m' : Fin c → ℕ), (∀ j, M₀ ≤ m' j) →
      ∀ (T₀ : Set (∀ j, Γ(tpow X A (m' j), ⊤))),
      IsZDense f (fun j : Fin c => tpow X A (m' j)) T₀ → (∀ s' ∈ T₀, GoodCI f A xs m' s') →
      ∃ M₂ : ℕ, ∃ T₁ : Set (∀ j, Γ(tpow X A (m' j), ⊤)), T₁ ⊆ T₀ ∧
        IsZDense f (fun j : Fin c => tpow X A (m' j)) T₁ ∧
        ∀ s' ∈ T₁, ∀ (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
          [IsClosedImmersion ι], CIWit f ι A m' s' xs →
          ∀ m₁ : ℕ, M₂ ≤ m₁ → a₁ ∣ m₁ → SurfacePencil0 f ι A xs m₁ :=
  by
  obtain ⟨a₁, ha₁, N, h⟩ := (((surface_mobile_section hX n hn hn3 A hA c hc xs).and
    (surface_base_locus hX n hn hn3 A hA c hc xs)).and
    (surface_smooth_members hX n hn hn3 A hA c hc xs)).and
    (surface_irr_members hX n hn hn3 A hA c hc xs)
  refine ⟨a₁, ha₁, N, fun m' hm' T₀ hT₀ _ => ?_⟩
  obtain ⟨M₂, U, hU, hQ⟩ := h m' hm'
  refine ⟨M₂, U ∩ T₀, Set.inter_subset_right, Lsim.IsGeneric.inter_zdense hU hT₀,
    fun s' hs' Zs _ _ ι _ hw m₁ hm ha => ?_⟩
  obtain ⟨⟨⟨⟨σ', hσ⟩, hB⟩, hS⟩, hI⟩ := hQ s' hs'.1 Zs ι hw m₁ hm ha
  obtain ⟨G₁, hG₁, h₁⟩ := hB σ'
  obtain ⟨G₂, hG₂, h₂⟩ := hS σ'
  obtain ⟨G₃, hG₃, h₃⟩ := hI σ'
  refine ⟨σ', G₁ ∩ G₂ ∩ G₃, (hG₁.inter hG₂).inter hG₃, fun τ' ⟨⟨t₁, t₂⟩, t₃⟩ wx hwx => ?_⟩
  obtain ⟨d₀, hsh⟩ := hσ wx hwx
  exact ⟨d₀, pencilData_of_facts _ _ _ _ _ hsh (h₁ τ' t₁ _ hsh) (h₂ τ' t₂) (h₃ τ' t₃)⟩

end KLOS.Lsim.Dense

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Hodge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.Resolution.Main

set_option maxSynthPendingDepth 3

/-!
# Hodge index theorem on a normal projective surface: assembly (book 6.4.3.2)

`exists_surfaceResolutionData` (node H1, proved in `HodgeRegular/Resolution/`) and
`hodge_index_surface` (from H1–H4), split out of `Hodge.lean` to avoid an import cycle.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS

section Nodes

variable {k : Type u} [Field k]

/-- **Node H1 (resolution with an ample exceptional twist).** A normal projective surface `X`
(geometrically integral, char 0) with an ample `H` has a resolution of singularities
`π : X̃ → X` (Lipman; by normalized blow-ups, hence `X̃` projective over `k`) and an ample
invertible sheaf `H'` on `X̃` with `(π^*L · H') = m (L · H)` for all invertible `L` on `X`, for
some `m > 0`. (Take `H' = π^*H^{⊗m} ⊗ 𝒪(-E)` with `-E` `π`-ample exceptional: for a blow-up of
an ideal `𝔞`, `𝒪(-E) = 𝔞·𝒪_{X̃}`; then `(π^*L · 𝒪(-E)) = 0` since `E` maps to points.) -/
theorem exists_surfaceResolutionData [CharZero k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) [IsIntegral X] [IsNoetherian X] [IsProper f]
    (hdim : topologicalKrullDim X = 2) (H : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H] (hH : Scheme.Modules.IsAmple X H) :
    ∃ (Xt : Scheme.{u}) (ft : Xt ⟶ Spec (.of k)) (π : Xt ⟶ X) (_ : IsProper ft)
      (_ : IsIntegral Xt) (_ : IsNoetherian Xt) (_ : IsProper π),
      IsResolution π ∧ π ≫ f = ft ∧ ∃ (hdt : topologicalKrullDim Xt = 2) (Ht : Xt.Modules)
        (_ : SheafOfModules.IsInvertible Xt.presheaf Xt.ringCatSheaf.2 Ht),
        Scheme.Modules.IsAmple Xt Ht ∧ ∃ m : ℕ, 0 < m ∧ ∀ (L : X.Modules)
          [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L],
          intersect2 ft hdt.le ((Scheme.Modules.pullback π).obj L) Ht =
            m * intersect2 f hdim.le L H :=
  HodgeRes.exists_surfaceResolutionData_proof hX hdim H hH

/-- **Hodge index theorem on a normal projective surface** (book 6.4.3.2, `n = 2`): if `H` is
ample, `(H·L) = 0` and `L` is not numerically trivial then `(L·L) < 0`. Proved from H1–H4. -/
theorem hodge_index_surface [CharZero k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) [IsIntegral X] [IsNoetherian X] [IsProper f]
    (hdim : topologicalKrullDim X = 2) (H L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hH : Scheme.Modules.IsAmple X H)
    (hHL : intersect2 f hdim.le L H = 0) (hL : ¬ IsNumTrivial f L) :
    intersect2 f hdim.le L L < 0 := by
  obtain ⟨Xt, ft, π, hft, hXt, hNt, hπp, hres, hπf, hdt, Ht, hHt, hHtA, m, hm, hmeq⟩ :=
    exists_surfaceResolutionData hX hdim H hH
  have h1 : intersect2 ft hdt.le ((Scheme.Modules.pullback π).obj L) Ht = 0 := by
    rw [hmeq L, hHL]; simp
  have h1' : intersect2 ft hdt.le Ht ((Scheme.Modules.pullback π).obj L) = 0 := by
    rw [intersect2_comm]; exact h1
  obtain ⟨hle, heq⟩ := hodge_index_regular_surface hres.2 hdt Ht _ hHtA h1'
  have hLL := intersect2_pullback hdim.le hdt.le π hπf hres.1.isBirational L L
  rw [hLL] at hle heq
  refine lt_of_le_of_ne hle fun h0 => hL ?_
  exact isNumTrivial_of_pullback π hπf hres.1.isBirational L (heq h0)

end Nodes

end KLOS

end

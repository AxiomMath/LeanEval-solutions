module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentNTD

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Lefschetz theorem for class groups (book 10.2.5)

The book's 10.2.5 ("`Cl(X) → Cl(Z)` is injective for a general normal complete `H`-intersection
`Z` of dimension `≥ 2`") is used only through the kernel-is-torsion form in 8.5.9/8.5.10. We
state exactly that, for *one* hypersurface section of a possibly incomplete base-point-free linear
system `V ⊆ Γ(X, L)` (this is the generality of Ravindra–Srinivas), so that the complete
intersection statement follows by induction on the number of hypersurfaces
(`Z_{j+1} = Z(s_{j+1}|_{Z_j}) ⊆ Z_j`; the restrictions of `V` to `Z_j` are again base-point-free
systems, and nested genericity gives Zariski-density in the product).

* `lefschetz_cl_hypersurface`: Ji's resolution-free theorem (`Picard/Ji/`, `blueprint/B-ji.md`) + generic Bertini
  (`npvar_zeroScheme_generic`). The Ravindra–Srinivas route (`rs06_algClosed`) was deleted.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- **Lefschetz for class groups, hypersurface form (book 10.2.5; Ji, arXiv 2107.12962).**
`X` a normal projective geometrically integral variety over an infinite field of characteristic `0`
(`NPVar`) of dimension `≥ 3`. Here `L = L₀^d` with `L₀` very ample, `d ≥ 2` and `V ⊆ Γ(X, L)` containing the Veronese system of a closed embedding given by sections of `L₀`.
Then for a Zariski-dense set of `s ∈ V` the zero scheme `Z(s)` is again an `NPVar`
(normal, geometrically integral, projective) of dimension `dim X - 1` and `Cl(X) → Cl(Z(s))` has
torsion kernel (see `LefschetzGoodAux`); in particular `Z(s) ∩ Sing X` has codimension `≥ 2` in
`Z(s)`.  (Dense rather than open: Ji's proof via Néron specialisation yields only a dense set;
the abandoned Ravindra–Srinivas route was deleted.) -/
theorem lefschetz_cl_hypersurface [Infinite k] {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 3 ≤ topologicalKrullDim X)
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]
    (hL₀ : Ji.IsVeryAmpleModule f L₀) {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.Ample.tensorPowModule X L₀ (d : ℤ))]
    (hL : Scheme.Modules.IsAmple X (Stacks.Ample.tensorPowModule X L₀ (d : ℤ)))
    (V : Submodule k (Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L₀ (d : ℤ))))
    (hVt : Ji.ContainsVeronese f L₀ d V) (hV : IsBasepointFree f (Stacks.Ample.tensorPowModule X L₀ (d : ℤ)) V) :
    IsDenseSet (k := k) {s : V | LefschetzGood (Stacks.Divisors.zeroScheme X
        (Stacks.Ample.tensorPowModule X L₀ (d : ℤ)) (s.1 : Γ(Stacks.Ample.tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι ∧
      NPVar (zeroLocus f (Stacks.Ample.tensorPowModule X L₀ (d : ℤ)) s.1) k
        ((Stacks.Divisors.zeroScheme X (Stacks.Ample.tensorPowModule X L₀ (d : ℤ))
          (s.1 : Γ(Stacks.Ample.tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι ≫ f)} := by
  have hB := Lefschetz.npvar_zeroScheme_generic hX ((by norm_num : (2 : WithBot ℕ∞) ≤ 3).trans hdim) _ hL V hV
  exact ((hB.isDenseSet_inter (Ji.lefschetz_cl_hypersurface_dense_of_ntd hX hdim L₀ hL₀ hd V hVt)).mono
    fun s hs => ⟨hs.2, hs.1⟩)

/-- Existence of a good hypersurface section (the dense set is nonempty). -/
theorem exists_lefschetz_section [Infinite k] {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 3 ≤ topologicalKrullDim X)
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]
    (hL₀ : Ji.IsVeryAmpleModule f L₀) {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.Ample.tensorPowModule X L₀ (d : ℤ))]
    (hL : Scheme.Modules.IsAmple X (Stacks.Ample.tensorPowModule X L₀ (d : ℤ)))
    (V : Submodule k (Stacks.Bertini.globalSections k f (Stacks.Ample.tensorPowModule X L₀ (d : ℤ))))
    (hVt : Ji.ContainsVeronese f L₀ d V) (hV : IsBasepointFree f (Stacks.Ample.tensorPowModule X L₀ (d : ℤ)) V) :
    ∃ s ∈ V, LefschetzGood (Stacks.Divisors.zeroScheme X
        (Stacks.Ample.tensorPowModule X L₀ (d : ℤ)) (s : Γ(Stacks.Ample.tensorPowModule X L₀ (d : ℤ), ⊤))).subschemeι := by
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f
      (Stacks.Ample.tensorPowModule X L₀ (d : ℤ))) :=
    Lefschetz.finiteDimensional_globalSections' _
  obtain ⟨s, hs⟩ := (lefschetz_cl_hypersurface hX hdim L₀ hL₀ hd hL V hVt hV).nonempty
  exact ⟨s.1, s.2, hs.1⟩

end KLOS

end

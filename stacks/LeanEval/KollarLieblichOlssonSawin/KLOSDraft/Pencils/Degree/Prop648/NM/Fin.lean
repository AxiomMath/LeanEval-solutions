module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.FinK1

set_option maxSynthPendingDepth 3

/-!
# Nakai–Moishezon, finishing step (Lazarsfeld, *Positivity I*, Thm 1.3.1)

`isAmple_of_section_zeroScheme_aux`: if `s ≠ 0` is a section of `L^m` on an integral proper `Y`,
`L` is ample on the zero scheme of `s` and positive on all integral curves, then `L` is ample.

Proof: `H⁰(Y, L^N) → H⁰(D, L^N|_D)` is onto for `N ≫ 0` divisible by `m`
(`exists_surjective_restrict_zeroScheme`), so a high power of `L` is base point free
(`exists_section_nonvanishing_of_surj`, `KLOS.Lsim.exists_bpf_degree`) and defines
`φ : Y ⟶ ℙʳ_k`; `φ` contracts no curve, so it is finite and `φ^*𝒪(1) = L^n` is ample
(`isAmple_of_bpf_of_curves`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.P648.NM

variable {k : Type u} [Field k]

theorem isAmple_of_section_zeroScheme_aux {Y : Scheme.{u}} [IsIntegral Y] {g : Y ⟶ Spec (.of k)}
    [IsProper g] (hY : ∃ (A : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A),
      Scheme.Modules.IsAmple Y A)
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hcurve : ∀ {C : Scheme.{u}} (j : C ⟶ Y) [IsClosedImmersion j] [IsIntegral C]
      (hC : topologicalKrullDim C = ((1 : ℕ) : WithBot ℕ∞)),
      0 < intersectionNumber k g j 1 hC.le (fun _ => L))
    (m : ℕ) (hm : 1 ≤ m)
    (s : Γ(tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ), ⊤)) (hs : s ≠ 0)
    (hD : Scheme.Modules.IsAmple (Stacks.Chow.zeroSchemeOfSection Y
        (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s).subscheme
        ((Scheme.Modules.pullback (Stacks.Chow.zeroSchemeOfSection Y
          (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) s).subschemeι).obj L)) :
    Scheme.Modules.IsAmple Y L := by
  obtain ⟨N₁, hK⟩ := exists_surjective_restrict_zeroScheme (g := g) hY L m hm s hs hD
  haveI : IsInvertibleModule Y L :=
    inferInstanceAs (SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L)
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace g
  obtain ⟨n, hn, hbpf⟩ := KLOS.Lsim.exists_bpf_degree (X := Y) L (fun p _ =>
    by
      obtain ⟨m', σ, hm', hσ⟩ := exists_section_nonvanishing_of_surj L m hm s hD N₁ hK p
      exact ⟨m', σ, hm', hσ⟩)
  exact isAmple_of_bpf_of_curves L hcurve n hn hbpf

end KLOS.P648.NM

end

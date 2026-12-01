module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmEV2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmEV3

set_option maxSynthPendingDepth 3

/-!
# The evaluation lemma (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Stacks.Ample

namespace KLOS.MordellWeil.Height.Asm

universe u v

variable {L : Type u} [Field L]

open KLOS.MordellWeil.Height.EmbedMult in
/-- **EXTERNAL (evaluation lemma).**  -/
theorem exists_eval_coord {X : Scheme.{u}} (f : X ⟶ Spec (.of L)) (ℒ : X.Modules)
    [IsInvertibleModule X ℒ] (a e : ℕ) (z : SpecL L ⟶ X) (hz : z ≫ f = 𝟙 _)
    (φ₁ : (Scheme.Modules.pullback z).obj (tensorPowModule X ℒ (a : ℤ)) ≅ unitModule (SpecL L))
    (φ₂ : (Scheme.Modules.pullback z).obj (tensorPowModule X ℒ ((e * a : ℕ) : ℤ)) ≅
      unitModule (SpecL L)) :
    ∃ c : L, c ≠ 0 ∧ ∀ {ι : Type v} (σ : ι → Γ(tensorPowModule X ℒ (a : ℤ), ⊤))
      (P : MvPolynomial ι L), P.IsHomogeneous e →
      ∀ F : Γ(tensorPowModule X ℒ ((e * a : ℕ) : ℤ), ⊤),
        DirectSum.of (fun n : ℕ => Sec ℒ n) (e * a) (Phi ℒ (e * a) F) =
          MvPolynomial.eval₂ (alphaHom ℒ (Stacks.Bertini.baseRingHom L f))
            (fun i => DirectSum.of (fun n : ℕ => Sec ℒ n) a (Phi ℒ a (σ i))) P →
        c * coordAt z _ φ₂ F = MvPolynomial.eval (fun i => coordAt z _ φ₁ (σ i)) P := by
  obtain ⟨D⟩ := KLOS.MordellWeil.Height.EV.nonempty_evalData f ℒ z hz
  exact exists_eval_coord_of_evalData f ℒ z D a e φ₁ φ₂

end KLOS.MordellWeil.Height.Asm

end

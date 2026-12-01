module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.Union
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.PowCore

set_option maxSynthPendingDepth 3

/-!
# Powers of sections along a morphism (H4 helper)

For `a > 0` the `a`-th power of a section of `ι^*(L^m)` is a section of `ι^*(L^{ma})`
(via `L^{⊗ ma} ≅ (L^{⊗ m})^{⊗ a}` and `ι^* ` monoidal); it commutes with restriction and with
pullback of global sections, and does not change zero loci.  Stacks:
`Stacks.SectionProduct.nonvanishingLocus_mul`, `AmpleWire.tensorPowModuleAddIso`,
`AmplePullback`-files (pullback of tensor powers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

variable {X : Scheme.{u}}

/-- **Powers of sections** (EXTERNAL; see the module docstring).  There is a family of "`a`-th power"
maps on `SecAlong ι L m` (for all `ι`) and a power map on global sections of `L^m` such that:
(1) powers do not change nonvanishing loci, (2) the power of the pullback of a global section is the
pullback of the power, (3) the power commutes with restriction along `g` (with casts along equalities
of morphisms), (4) zero loci are unchanged. -/
theorem exists_secPow (L : X.Modules) [IsInvertibleModule X L] {a : ℕ} (ha : 0 < a) (m : ℕ) :
    ∃ (Pg : Γ(tensorPowModule X L m, ⊤) → Γ(tensorPowModule X L ((m * a : ℕ) : ℤ), ⊤))
      (P : ∀ {T : Scheme.{u}} (ι : T ⟶ X), SecAlong ι L m → SecAlong ι L (m * a)),
      (∀ t, Stacks.Ample.nonvanishingLocus _ (Pg t) = Stacks.Ample.nonvanishingLocus _ t) ∧
      (∀ {T : Scheme.{u}} (ι : T ⟶ X) (t : Γ(tensorPowModule X L m, ⊤)),
        P ι (pullbackGlobalSections ι _ t) = pullbackGlobalSections ι _ (Pg t)) ∧
      (∀ {S T : Scheme.{u}} (ιS : S ⟶ X) (g : T ⟶ S) (ιT : T ⟶ X) (e : g ≫ ιS = ιT)
        (s : SecAlong ιS L m),
        P ιT ((congrArg (fun ι => SecAlong ι L m) e).mp (resAlong ιS g L m s)) =
          (congrArg (fun ι => SecAlong ι L (m * a)) e).mp (resAlong ιS g L (m * a) (P ιS s))) ∧
      (∀ {T : Scheme.{u}} (ι : T ⟶ X) (s : SecAlong ι L m),
        zeroAlong ι L (m * a) (P ι s) = zeroAlong ι L m s) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  refine ⟨fun t => Stacks.SectionPowerOverOpen.powSectionOn L m t j,
    fun {T} ι s => Pow.Pp L m j ι s, ?_, ?_, ?_, ?_⟩
  · intro t
    exact Stacks.SectionPowerOverOpen.nonvanishingLocus_powSectionOn_top L m t j
  · intro T ι t
    exact Pow.Pp_pGS L m j ι t
  · intro S T ιS g ιT e s
    subst e
    exact Pow.Pp_res L m j ιS g s
  · intro T ι s
    unfold zeroAlong
    rw [Pow.nv_Pp]

end KLOS.Link.Lift

end

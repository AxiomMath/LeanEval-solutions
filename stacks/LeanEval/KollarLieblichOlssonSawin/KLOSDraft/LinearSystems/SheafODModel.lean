module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODTensor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModelSupport
public import StacksFrontier.AlgebraicGeometry.NonvanishingAffineIntersection.Consumers
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.AmplePowers.Basic

set_option maxSynthPendingDepth 3

/-!
# `𝒪(E)` as a `SheafModel` (KLOS 3.2.5(1))

`KLOS.exists_sheafModel`: for an ample divisor `E` on a normal projective `X` with constant field
`κ`, the sections `L κ E` are the global sections of an invertible ample `𝒪_X`-module with the
expected zero loci.  (Work in progress: W-ample-fd, building on `SheafOD*.lean`.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {κ : Type u} [Field κ]
  [Algebra κ X.functionField]

/-- The sections of `OD D` over `⊤` attached to a nonzero `h` with `div h + D ≥ 0`. -/
def odSecOf {D : Div X} [IsNormal X] (h : X.functionField) (hh : Div.IsEffective (divisorOf h + D)) :
    Γ(OD D, ⊤) :=
  (⟨h, Or.inr ⟨⟨genericPoint X, trivial⟩, fun Z _ => by simpa [divisorOf] using hh Z⟩⟩ :
    odGroup D ⊤)

theorem odSecVal_odSecOf {D : Div X} [IsNormal X] (h : X.functionField)
    (hh : Div.IsEffective (divisorOf h + D)) : odSecVal D (odSecOf h hh) = h := rfl

theorem od_isAmple [IsNormal X] [CompactSpace X] {E : Div X} (hE : IsBasisAmple X E) :
    haveI := OD_isInvertibleModule hE.isLocPrincipal
    Scheme.Modules.IsAmple X (OD E) := by
  haveI := OD_isInvertibleModule hE.isLocPrincipal
  rw [← Stacks.AmpleBridge.isAmple_iff_isAmple]
  refine Stacks.AmpleTheory.isAmple_of_isBasisAffineNonvanishing X (OD E) ‹_› ?_
  refine Stacks.NonvanishingAffineIntersection.isBasisAffineNonvanishing_of_isBasisNonvanishing
    X _ ?_
  intro x U hx
  obtain ⟨V, ⟨m, hm, E', rfl⟩, hxV, hVU⟩ := hE.2.2.exists_subset_of_mem_open hx U.isOpen
  obtain ⟨φ⟩ := OD_tensorPow hE.isLocPrincipal m
  obtain ⟨h, hh0, hh⟩ := E'.2.2
  have hheff : Div.IsEffective (divisorOf h + m • E) := by
    intro Z
    have := E'.2.1 Z
    have := hh Z
    simp only [divisorOf, Pi.add_apply, Pi.sub_apply] at *
    omega
  have hdiv : divisorOf h + m • E = E'.1 := by
    funext Z
    have := hh Z
    simp only [divisorOf, Pi.add_apply, Pi.sub_apply] at *
    omega
  refine ⟨m, hm, φ.inv.app ⊤ (odSecOf h hheff), ?_⟩
  have hloc := Stacks.Ample.nonvanishingLocus_congr φ.symm (odSecOf h hheff)
  have hset : (Stacks.AmpleTheory.powNonvanishingOpen X (OD E) m (φ.inv.app ⊤ (odSecOf h hheff)) :
      Set X) = (E'.1.supp)ᶜ := by
    rw [Stacks.AmpleTheory.coe_powNonvanishingOpen]
    refine hloc.trans ?_
    ext z
    haveI := OD_isInvertibleModule (hE.isLocPrincipal.nsmul m)
    have := mem_nonvanishingLocus_od_iff (hE.isLocPrincipal.nsmul m) (odSecOf h hheff) hh0 z
    rw [odSecVal_odSecOf, hdiv] at this
    exact this
  rw [← SetLike.mem_coe, hset]
  exact ⟨hxV, SetLike.coe_subset_coe.1 (hset ▸ hVU)⟩

theorem exists_sheafModel (S : KStr X κ) (hnorm : IsNormalScheme X) (hc : IsConstantField X κ)
    {E : Div X} (hE : IsBasisAmple X E) : Nonempty (SheafModel S E) := by
  haveI := isNormal_of_isNormalScheme hnorm
  have hloc := hE.isLocPrincipal
  haveI := compactSpace_of_isProjectiveHom S.isProjective
  refine ⟨{
    M := OD E
    inv := OD_isInvertible hloc
    inv' := OD_isInvertibleModule hloc
    e := odSectionsEquiv κ E hc
    e_smul := ?_
    support_eq := ?_
    isAmple := od_isAmple hE
    isoOD := fun {_} => Iso.refl _
    isoOD_e := ?_ }⟩
  · intro c f
    haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    apply Subtype.ext
    change ((c • f : L κ E) : X.functionField) = odGerm ⊤ (S.alg κ c) * f.1
    rw [odGerm_of_nonempty, Submodule.coe_smul, Algebra.smul_def]
    exact congrArg (· * f.1) (S.compat c).symm
  · intro f hf
    exact zeroScheme_support_od hloc (odSectionsEquiv κ E hc f) (fun h => hf (Subtype.ext h))
  · intro _ hc' f
    rfl

end KLOS

end

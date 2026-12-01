module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrCodimBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrCodimQ
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBaseGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIAssembly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.BcRedIso

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C(A) via Ji's Bertini theorem

`surface_reducible_codim_ji`: the geometrically reducible locus of `Γ(S, A^{m₁}|_S)` has codimension
`≥ 2` for every good surface `S` and every `m₁ = a d` with `A^a` very ample and `d ≥ 3`.
This replaces the Hodge-index / Riemann–Roch route (`reducible_cover_exists*`): the threshold is
uniform (`3a`) and the divisibility `a ∣ m₁` is allowed by `SurfUniform`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- **Reducible locus on a surface, degree `a d`.**  For a closed integral surface `ι : Zs ⟶ X`
with `NPVar`, `A^a` very ample on `X` and `d ≥ 3`, `ReducibleCodimQ ι A (a d)` holds.

Route: `L₀ := ι^*(A^a)` is very ample on `Zs` (`Ji.CIA.ci_restriction_data … |>.1.veryAmple`, or
directly: restriction of a closed immersion into `ℙᴺ` along the closed immersion `ι`); the
isomorphism `e : resMod ι A (a d) = ι^*(A^{ad}) ≅ (ι^* A^a)^{⊗d}` (`tpow_iso_tensorPow`,
`Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso`, `Ji.CIPowIso`) carries a `k`-basis `b` of
`Γ(resMod)` to a basis `e ∘ b` of `Γ((ι^*A^a)^d)` with the same `bcRed` (zero sets are
iso-invariant: `Ji.CIA.zeroSetOf_congr_iso`, and `bcSec`/`bcComb` commute with `e` by naturality of
the pull-back); conclude by `codimGE2_bcRed_of_veryAmple`. -/
theorem reducibleCodimQ_of_veryAmple {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs]
    (ι : Zs ⟶ X) [IsClosedImmersion ι] (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hZ : NPVar Zs k (ι ≫ f)) (hdim : topologicalKrullDim Zs = 2) (a : ℕ) (ha : 0 < a)
    (hAa : KLOS.Ji.IsVeryAmpleModule f (tpow X A a)) {d : ℕ} (hd : 3 ≤ d) :
    ReducibleCodimQ (f := f) ι A (a * d) := by
  haveI : IsInvertibleModule Zs ((Scheme.Modules.pullback ι).obj (tpow X A a)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι (tpow X A a)
  have hL₀ : KLOS.Ji.IsVeryAmpleModule (ι ≫ f) ((Scheme.Modules.pullback ι).obj (tpow X A a)) := by
    obtain ⟨_, hV, -⟩ := KLOS.Ji.CIA.ci_restriction_data (f := f) A a ha hAa d (by omega) ι
    exact hV.veryAmple
  unfold ReducibleCodimQ
  intro r b
  let e := KLOS.Ji.CIA.restrictPowIso A a d ι
  letI := kModule (ι ≫ f) (resMod ι A (a * d))
  letI := kModule (ι ≫ f) (tensorPowModule Zs ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ))
  have key := codimGE2_bcRed_of_veryAmple hZ hdim _ hL₀ hd r
    (b.map (isoLinearEquiv (ι ≫ f) e))
  have h2 := bcRed_congr_iso (ι ≫ f) (AlgebraicClosure k) e (fun i => b i)
  exact h2 ▸ key

/-- **Leaf C(A), Ji route.**  Same statement as `surface_reducible_codim`, with `a₁ = a` (`A^a` very
ample) and the uniform threshold `M₂ = 3a`. -/
theorem surface_reducible_codim_ji (hX : NPVar X k f)
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) (c : ℕ) (xs : Finset (CodimOne X)) :
    SurfUniform (c := c) f A xs (fun Zs _ _ ι _ m₁ => ReducibleCodimQ (f := f) ι A m₁) := by
  obtain ⟨a, ha, hAa⟩ := KLOS.Ji.CIA.exists_pow_veryAmple hX A hA
  refine ⟨a, ha, 0, fun m' _ => ⟨3 * a, Set.univ,
    isGeneric_univ' f _ (fun j => finiteDimensional_Γ_tpow hX A (m' j)), ?_⟩⟩
  intro s' _ Zs _ _ ι _ hw m₁ hm hdvd
  obtain ⟨d, rfl⟩ := hdvd
  have hd : 3 ≤ d := by
    by_contra h
    push_neg at h
    have : a * d < a * 3 := Nat.mul_lt_mul_of_pos_left h ha
    omega
  exact reducibleCodimQ_of_veryAmple ι A hw.npvar hw.dim2 a ha hAa hd

end KLOS.Lsim.Dense

end

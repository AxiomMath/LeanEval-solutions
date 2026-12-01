module

public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Bertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelBertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGCred
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Connected
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC2Model

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Generic fibre of the graph closure: algebraic closedness of `k(ℙᵐ)` in `k(X)`

Helpers for `GC.exists_generic_genFibreAlgClosed` (`KernelFamilyGC.lean`).

For general `τ ∈ Vᵐ⁺¹` the proof splits into

* **(G) generic input** `general_baseScheme_reduced`: the base scheme `B = Z(τ₀) ∩ ⋯ ∩ Z(τ_m)`
  is reduced (Bertini: generic smoothness, `B` is a zero-dimensional general complete intersection
  of a base point free system; together with finiteness and regularity of `B`, already in
  `BertiniDecomp.lean`, this says `τ₀, …, τ_m` generate `𝔪_β` at every `β ∈ B`).
* **(D) deterministic input** `geometricallyConnected_genericFibre_of_good`: if `B` is finite and
  reduced then the generic fibre of `q` is geometrically connected.  Proof: with `t_i = τ_i/τ₀ ∈ K`, the generic
  fibre `F = X'_η` maps into `Z = Z(τ_i − t_i τ₀ : i = 1..m) ⊆ X_K` and `F ∖ E ≅ Z ∖ B_K`.
  `Z` is geometrically connected by `Bertini.geometricallyConnected_of_ample_sci_gfh`
  (`X_K` geometrically irreducible proper of dimension `m + 1 ≥ m + 1`, `r = m`).  Since `B` is
  reduced, `τ₀..τ_m` generate `𝔪_β`, so `Z` is regular of dimension one at `β ∈ B_K`; thus every
  element of `K' =` algebraic closure of `K` in `k(X)` (integral over `K`) lies in the DVR
  `𝒪_{Z,β}`, hence in `Γ(Z, 𝒪_Z)`.  If `K' ≠ K` then `Γ(Z_{K̄}, 𝒪)` has a nontrivial idempotent
  (`K' ⊗_K K̄ = K̄^e`), contradicting connectedness of `Z_{K̄}`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini

universe u

namespace KLOS.Ji.GC

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L₀ : X.Modules} [IsInvertibleModule X L₀] {d : ℕ}
  {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))} [FiniteDimensional k V]

/-- **(G) Generic input.**  For a general `(m+1)`-tuple `τ` of sections of `L = L₀^d` (`dim X = m+1`,
`L₀` very ample, `d ≥ 2`) the base scheme `Z(τ₀) ∩ ⋯ ∩ Z(τ_m)` is reduced.  EXTERNAL (Bertini):
it is a general complete intersection of `m + 1 = dim X` members of a base point free system on a
normal variety whose base locus misses the (codimension `≥ 2`) singular locus
(`general_baseLocus_regular`); on the smooth locus it is smooth of dimension `0` by generic
smoothness (`bertini_smooth_ci`, char `0`), i.e. étale over `k`. -/
theorem general_baseScheme_reduced {m : ℕ} (h : Setup213 f L₀ (m + 1) d V) :
    IsGeneral (k := k) (V := Fin (m + 1) → V)
      (fun τ => IsReduced (cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
        (fun i => sec (τ i))).subscheme) :=
  GCred.general_baseScheme_reduced' h

/-- **(D1a) The connected model of the generic fibre** (the Bertini content).  Let `τ` be a tuple
with finite and reduced base scheme.  Then for every dominant normalised graph closure
`q : X' ⟶ ℙᵐ` the generic fibre `F = X'_η` (over `K = k(ℙᵐ)`) admits a `ConnectedModel`:

`Z = Z(τ_i − t_i τ₀ : i = 1..m) ⊆ X_K` with `t_i = τ_i/τ₀ ∈ K`, `π : F → Z` induced by
`(p, q) : X' → X ×_k ℙᵐ`, which factors through the incidence scheme, `B` the base locus of `τ`
(`B_K`).  Verification of the fields of `ConnectedModel`:

* `geomConn`: `Z` is geometrically connected by `Bertini.geometricallyConnected_of_ample_sci_gfh`
  applied to `X_K` (geometrically irreducible proper of dimension `m + 1 ≥ r + 1`, `r = m`,
  `L_K` ample; `npvar_bc`, `isAmple_bc`, `topologicalKrullDim_bc` in `KernelExt.lean`).
* `lft`, `qc`, `proper`, `surj`: `Z` is a closed subscheme of `X_K`; `π` is proper since `F` is
  proper over `K` and `Z` separated; surjective since `F ∖ E → Z ∖ B` is an isomorphism with dense
  image and `π` is closed.
* `iso`, `dense`: `p` is an isomorphism over `U = X ∖ B` (`isIso_over`), whence `F ∖ E ≅ Z ∖ B_K`;
  `E` is nowhere dense in the integral `X'` and `F` is the generic fibre.
* `branch`: for `y : Spec L → Spec K`, `Z_L` is regular of dimension one at every point `β'`
  above `B` (the `τ_i` generate `𝔪_β` since `B` is reduced and `B_K` regular; regularity is
  stable under the separable base change `K ⊂ L`, `isRegularLocalRing_stalk_baseChange` in
  `KernelExtBCA.lean`), so `𝒪_{Z_L,β'}` is a domain and any two generizations of `β'` have a
  common generization. -/
theorem exists_connectedModel (hX : NPVar X k f) [IsProper f] {m : ℕ}
    (hm : 2 ≤ m) (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞))
    (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (τ : Fin (m + 1) → V)
    (hfin : (baseLocus (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i))).Finite)
    (hred : IsReduced (cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
        (fun i => sec (τ i))).subscheme)
    (X' : Scheme.{u}) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hG : IsGraphClosure (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i)) f X' p q)
    (hq : IsDominant q) :
    haveI := hG.isIntegral
    Nonempty (ConnectedModel (q.fiberToSpecResidueField (genericPoint _))) := by
  obtain ⟨D⟩ := RatioData.nonempty hX hm hdim hL₀ hd τ hfin hred X' p q hG hq
  exact connectedModel_of_ratioData hX hm hdim hL₀ hd hfin hred hG hq D

/-- **(D1) Geometric connectedness of the generic fibre** (the Bertini content).  Let `τ` be a
tuple with finite and reduced base scheme.  Then for every dominant normalised graph closure
`q : X' ⟶ ℙᵐ` the generic fibre `F = X'_η` is geometrically connected over `K = k(ℙᵐ)`.
From the connected model `exists_connectedModel` by `geometricallyConnected_of_model`. -/
theorem geometricallyConnected_genericFibre_of_good (hX : NPVar X k f) [IsProper f] {m : ℕ}
    (hm : 2 ≤ m) (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞))
    (hL₀ : IsVeryAmpleModule f L₀) (hd : 2 ≤ d) (τ : Fin (m + 1) → V)
    (hfin : (baseLocus (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i))).Finite)
    (hred : IsReduced (cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
        (fun i => sec (τ i))).subscheme)
    (X' : Scheme.{u}) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    (hG : IsGraphClosure (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i)) f X' p q)
    (hq : IsDominant q) :
    haveI := hG.isIntegral
    GeometricallyConnected (q.fiberToSpecResidueField (genericPoint _)) := by
  haveI := hG.isIntegral
  haveI := hG.isProper_q
  haveI : IsLocallyNoetherian (q.fiber (genericPoint (projectiveSpaceOver m (Spec (.of k))))) :=
    Stacks.AlgebraicGeometry.isLocallyNoetherian_fiber q _
  obtain ⟨M⟩ := exists_connectedModel hX hm hdim hL₀ hd τ hfin hred X' p q hG hq
  exact geometricallyConnected_of_model M

end KLOS.Ji.GC

end

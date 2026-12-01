module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelCart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Smooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.R1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Dim

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The base scheme of a general tuple is reduced

`general_baseScheme_reduced'`: for a general `(m+1)`-tuple `τ` of sections of a base point free
system on a normal variety of dimension `m + 1`, `B = Z(τ₀,…,τ_m)` is reduced.  Proof: `(R₁)` is
inherited by general complete intersections (`bertini_R1_ci`, from `X` normal), and `B` is
zero-dimensional for general `τ` (`general_inter_dim`); an `(R₁)` scheme of dimension `0` is reduced.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji.GCred

theorem isReduced_of_isR1_of_dim_le_zero (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    (hR : IsR1 Y) (hd : topologicalKrullDim Y ≤ 0) : IsReduced Y := by
  haveI := IsLocallyArtinian.of_topologicalKrullDim_le_zero hd
  have : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := fun y => by
    have h0 : ringKrullDim (Y.presheaf.stalk y) ≤ 1 := by
      rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight]
      have : Order.coheight y = 0 := by
        rw [Order.coheight_eq_zero]
        intro z hz
        exact (Specializes.eq (show z ⤳ y from hz)) ▸ le_rfl
      rw [this]; norm_num
    have hreg := hR y h0
    haveI := hreg.isDomain
    haveI : NoZeroDivisors (Y.presheaf.stalk y) := IsDomain.to_noZeroDivisors _
    exact isReduced_of_noZeroDivisors
  haveI := this
  exact isReduced_of_isReduced_stalk Y

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L₀ : X.Modules} [IsInvertibleModule X L₀] {d : ℕ}
  {V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))} [FiniteDimensional k V]

theorem general_baseScheme_reduced' {m : ℕ} (h : Setup213 f L₀ (m + 1) d V) :
    IsGeneral (k := k) (V := Fin (m + 1) → V)
      (fun τ => IsReduced (cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
        (fun i => sec (τ i))).subscheme) := by
  haveI := h.npvar.charZero
  haveI := h.isProper
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom h.npvar.proj
  haveI : QuasiCompact f := inferInstance
  haveI : IsNormal X := KLOS.isNormal_of_isNormalScheme h.npvar.normal
  have hbpf : IsBaseFree V := fun x => by
    obtain ⟨t, ht, ht'⟩ := ContainsVeronese.exists_not_vanAt (by have := h.two_le_d; omega) h.veronese x
    exact ⟨t, ht, notMem_zeroLocus_of_notMem_vanAt f _ x t ht'⟩
  have hbot : IsNormal (⊥ : X.IdealSheafData).subscheme :=
    isNormal_of_isIso (⊥ : X.IdealSheafData).subschemeι
  haveI : IsLocallyNoetherian (⊥ : X.IdealSheafData).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((⊥ : X.IdealSheafData).subschemeι ≫ f)
  have hR1 := ((isNormal_iff_isR1_and_isS2 _).1 hbot).1
  have h1 := bertini_R1_ci f (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
    (fun _ => V) (fun _ => hbpf) ⊥ hR1
  have h2 := Ji.general_inter_dim h (Set.univ : Set X) isClosed_univ (e := m + 1)
    (by rw [show topologicalKrullDim (Set.univ : Set X) = topologicalKrullDim X from
      (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq]; exact h.dim_eq.le) (m + 1)
  refine (h1.and h2).mono fun τ ⟨hr1, hdim⟩ => ?_
  haveI : IsLocallyNoetherian (cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
        (fun i => sec (τ i))).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((cut ⊥ (fun _ : Fin (m + 1) =>
      tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i))).subschemeι ≫ f)
  refine isReduced_of_isR1_of_dim_le_zero _ hr1 ?_
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Conn.idealSheafHomeo _).isHomeomorph]
  have e : (((cut ⊥ (fun _ : Fin (m + 1) => tensorPowModule X L₀ (d : ℤ))
      (fun i => sec (τ i))).support : TopologicalSpace.Closeds X) : Set X) = Set.univ ∩ ⋂ i, locus (τ i) := by
    rw [Conn.coe_support_cut]
    congr 1
  have h0 := Ji.dim_le_zero_of_add_le hdim
  rw [← e] at h0
  exact h0

end KLOS.Ji.GCred

end

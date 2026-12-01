module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Stalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Inst
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.Krull
public import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

set_option maxSynthPendingDepth 3

/-!
# A general member of a base point free system meets a nonempty open (Bertini 10.1.16(1), leaf C)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Bertini.S16

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))
  {M : Y.Modules} [IsInvertibleModule Y M]

section
variable [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]

theorem mem_zeroLocus_iff_coord {b : Y} (F : Frame M b) (t : Γ(M, ⊤)) :
    b ∈ zeroLocus M t ↔ F.coord t ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk b) := by
  have h1 := AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support (zeroSchemeOfSection Y M t) b
  rw [F.stalk_zeroScheme t, Ideal.span_singleton_eq_top] at h1
  show b ∈ ((zeroSchemeOfSection Y M t).support : Set Y) ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hb hu
    exact (h1.1 hu) hb
  · intro hu
    by_contra hb
    exact hu (h1.2 hb)

/-- The members of a linear system vanishing at a point form a subspace. -/
def locusSub (VY : LinSys g M) (b : Y) : Submodule k VY :=
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M :=
    ‹IsInvertibleModule Y M›
  letI F : Frame M b := (exists_frame M b).some
  { carrier := {t | b ∈ locus t}
    add_mem' := fun {a c} ha hc => by
      have ha' : F.coord (sec a) ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk b) :=
        (mem_zeroLocus_iff_coord F _).1 ha
      have hc' : F.coord (sec c) ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk b) :=
        (mem_zeroLocus_iff_coord F _).1 hc
      refine (mem_zeroLocus_iff_coord F _).2 ?_
      have : sec (a + c) = sec a + sec c := rfl
      rw [this, F.coord_add]
      exact add_mem ha' hc'
    zero_mem' := by
      refine (mem_zeroLocus_iff_coord F _).2 ?_
      have : sec (0 : VY) = 0 := rfl
      rw [this, F.coord_zero]
      exact zero_mem _
    smul_mem' := fun c a ha => by
      have ha' : F.coord (sec a) ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk b) :=
        (mem_zeroLocus_iff_coord F _).1 ha
      refine (mem_zeroLocus_iff_coord F _).2 ?_
      have : sec (c • a) = (show Γ(Y, ⊤) from Stacks.Bertini.baseRingHom k g c) • sec a := rfl
      rw [this, F.coord_smul]
      exact Ideal.mul_mem_left _ _ ha' }

theorem mem_locusSub_iff (VY : LinSys g M) (b : Y) (t : VY) : t ∈ locusSub g VY b ↔ b ∈ locus t := Iff.rfl

end

/-- **Leaf C**: on an integral proper variety `Y` of dimension `≥ 2` with an ample `M` and a base
point free system, a general member meets any given nonempty open subset. -/
theorem isGeneral_meets_open [CharZero k] [IsIntegral Y] [IsProper g]
    (hM : Scheme.Modules.IsAmple Y M) (VY : LinSys g M) [FiniteDimensional k VY]
    (hV : IsBaseFree VY) (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Y)
    (U : Set Y) (hU : IsOpen U) (hne : U.Nonempty) :
    IsGeneral (k := k) (V := VY) (fun t => (locus t ∩ U).Nonempty) := by
  haveI := isInvertible_of_module M
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  haveI : IsNoetherian Y := {}
  haveI : TopologicalSpace.NoetherianSpace Y := inferInstance
  have himd := imageDimGE_of_ample g hM VY hV 2 hdim
  have h1 := (bertini_irreducible g VY hV.isMobile himd).mono fun t ht => ht.nonempty
  have hBclosed : IsClosed Uᶜ := hU.isClosed_compl
  have hfin := finite_maximal_points Uᶜ hBclosed
  haveI : Finite {b : Y | b ∈ Uᶜ ∧ ∀ b' ∈ Uᶜ, b ∈ closure {b'} → b' = b} := hfin.to_subtype
  have h2 : ∀ b : {b : Y | b ∈ Uᶜ ∧ ∀ b' ∈ Uᶜ, b ∈ closure {b'} → b' = b},
      IsGeneral (k := k) (V := VY) (fun t => b.1 ∉ locus t) := by
    intro b
    refine (isGeneral_notMem_of_ne_top (locusSub g VY b.1) ?_).mono fun t ht hmem => ht hmem
    intro htop
    obtain ⟨t0, ht0, hnot⟩ := hV b.1
    have : (⟨t0, ht0⟩ : VY) ∈ locusSub g VY b.1 := htop ▸ Submodule.mem_top
    exact hnot this
  refine (h1.and (IsGeneral.forall_finite h2)).mono ?_
  rintro t ⟨⟨z, hz⟩, hG⟩
  by_contra hno
  have hz' : z ∈ (zeroSchemeOfSection Y M (sec t)).support := hz
  obtain ⟨y, hy, hyz, hcoh⟩ := exists_specializes_coheight_le_one_of_mem_zeroScheme M (sec t) hz'
  have hyU : y ∉ U := fun hyU => hno ⟨y, hy, hyU⟩
  obtain ⟨b, hbB, hbmax, hyb⟩ := exists_maximal_generization Uᶜ hBclosed hyU
  by_cases hyb' : y = b
  · exact hG ⟨b, hbB, hbmax⟩ (hyb' ▸ hy)
  · -- `y < b < η` in the specialization order, so `coheight y ≥ 2`
    have hηU : genericPoint Y ∈ U := by
      rw [(genericPoint_spec Y).mem_open_set_iff hU]
      simpa using hne
    have hbη : b ≠ genericPoint Y := fun h => hbB (h ▸ hηU)
    letI := specializationOrder Y
    have hyb2 : y < b := lt_of_le_of_ne (specializes_iff_mem_closure.2 hyb) hyb'
    have hb2 : b < (⊤ : Y) := lt_of_le_of_ne le_top hbη
    have h1 := Order.coheight_add_one_le hb2
    have h2 := Order.coheight_add_one_le hyb2
    rw [Order.coheight_top] at h1
    have h3 : (2 : ℕ∞) ≤ Order.coheight y := by
      calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
        _ ≤ Order.coheight b + 1 := by gcongr
        _ ≤ Order.coheight y := h2
    exact absurd hcoh (not_le.2 (lt_of_lt_of_le (by norm_num) h3))

end KLOS.Bertini.S16

end

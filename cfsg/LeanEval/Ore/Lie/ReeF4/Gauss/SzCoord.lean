module

public import LeanEval.Ore.Lie.ReeF4.Gauss.SzRank1
public import LeanEval.Ore.Lie.ReeF4.Coord.Group
public import CFSG.LieType.Ree.LargeReeInvolutionCentralizersRankOne

/-!
# Coordinate form of the Suzuki-type rank-one Gauss step for `²F₄`

Translates the Sz-type orbit group `blockX m 1` into explicit coordinates `ucElt (b·e₁ + c·e₂)`
(`mem_blockX_one_iff_coord`), and states the coordinate form `sz_gauss_coord` of the rank-one Gauss step
consumed by the `S1` step of the Gauss decomposition.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity CFSG.LieType.Ree.ReeTag
  CFSG.LieType.Ree.LargeReeInvolution CFSG.LeanEval.Ore.Ree4

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem sylowVec_single_eq_largeReeCoord (t v : K) :
    sylowVec m K (Pi.single 1 t + Pi.single 2 v) = largeReeCoord m K t v := by
  have h25 : RootOps.orbitCertRoot ReeTag.F4.tag 25 = largeReeRoot 0 := by funext k; fin_cases k <;> decide +kernel
  have h27 : RootOps.orbitCertRoot ReeTag.F4.tag 27 = largeReeRoot 1 := by funext k; fin_cases k <;> decide +kernel
  have h28 : RootOps.orbitCertRoot ReeTag.F4.tag 28 = largeReeRoot 2 := by funext k; fin_cases k <;> decide +kernel
  have h30 : RootOps.orbitCertRoot ReeTag.F4.tag 30 = largeReeRoot 3 := by funext k; fin_cases k <;> decide +kernel
  have hσ0 : largeReeSigma m (0 : K) = 0 := by simp [largeReeSigma, zero_pow]
  simp [sylowVec, sylowV, sylowA, sylowB, sylowD, sylowF, sylowH, sylowJ, sylowK, sylowL, sylowX,
    pinnedX_zero, hσ0, Pi.single_apply, h25, h27, h28, h30, largeReeCoord, largeReeP, largeReeX]
  rfl

/-- The Sz-type orbit group `blockX m 1` is exactly `{ucElt (b·e₁ + c·e₂)}`: coordinates `1, 2` of
`ucElt` (certificate roots 25, 27, 28, 30 = `α₃, α₂, α₂+α₃, α₂+2α₃` with the σ-twisted
coordinates) carry the orbit group, all other coordinates are `0`. -/
theorem mem_blockX_one_iff_coord (hK : Nat.card K = 2 ^ (2 * m + 1))
    (g : reeFixed ReeTag.F4 K m) :
    g ∈ CFSG.SectionRank.LargeRee.blockX (K := K) m 1 ↔
      ∃ t v : K, g = ucElt hK (Pi.single 1 t + Pi.single 2 v) := by
  have hemb : ∀ g : reeFixed ReeTag.F4 K m,
      g ∈ CFSG.SectionRank.LargeRee.blockX (K := K) m 1 ↔
        reeFixedEmb K m g ∈ ReeTag.F4.reeFixedOrbitUnipotent K m ⟨1, by decide⟩ := by
    intro g
    rw [← map_blockX_one (K := K) (a := m)]
    exact (Subgroup.mem_map_iff_mem reeFixedEmb_injective).symm
  have hval : ∀ t v : K, reeFixedEmb K m (ucElt hK (Pi.single 1 t + Pi.single 2 v)) =
      largeReeCoord m K t v := fun t v => by
    rw [← sylowVec_single_eq_largeReeCoord]
    exact ucElt_val hK _
  rw [hemb]
  constructor
  · intro h
    obtain ⟨t, v, e⟩ := ReeTag.exists_largeReeCoord_eq hK h
    refine ⟨t, v, reeFixedEmb_injective ?_⟩
    rw [hval, e]
  · rintro ⟨t, v, rfl⟩
    rw [hval]
    exact ReeTag.largeReeCoord_mem hK t v

/-- **Coordinate form of the Sz-type rank-one Gauss step** (consumed by S1).  There is a subgroup
`Y ≤ V` such that for every `x = ucElt(b,c) ≠ 1` all but exactly one `y ∈ Y` satisfy
`x * y = y' * h * ucElt(b',c')` with `y' ∈ Y`, `h` in the torus. -/
theorem sz_gauss_coord (hm : 1 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    ∃ Y : Subgroup (reeFixed ReeTag.F4 K m), Y ≤ reeF4V m K ∧
      ∀ b c : K, ucElt hK (Pi.single 1 b + Pi.single 2 c) ≠ 1 →
        ∃ y0 ∈ Y, ∀ y ∈ Y, y ≠ y0 → ∃ y' ∈ Y, ∃ h ∈ reeTorusPart ReeTag.F4 K m, ∃ b' c' : K,
          ucElt hK (Pi.single 1 b + Pi.single 2 c) * y =
            y' * h * ucElt hK (Pi.single 1 b' + Pi.single 2 c') := by
  obtain ⟨Y, hY, H⟩ := sz_gauss_reeF4_blockX hm hK
  refine ⟨Y, hY, fun b c hne => ?_⟩
  obtain ⟨y0, hy0, hrest⟩ := H _ ((mem_blockX_one_iff_coord hK _).2 ⟨b, c, rfl⟩) hne
  refine ⟨y0, hy0, fun y hy hyne => ?_⟩
  obtain ⟨y', hy', h, hh, x', hx', e⟩ := hrest y hy hyne
  obtain ⟨b', c', rfl⟩ := (mem_blockX_one_iff_coord hK _).1 hx'
  exact ⟨y', hy', h, hh, b', c', e⟩

end CFSG.LeanEval.Ore

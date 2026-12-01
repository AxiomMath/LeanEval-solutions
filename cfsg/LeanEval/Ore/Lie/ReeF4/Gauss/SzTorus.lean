module

public import LeanEval.Ore.Lie.ReeF4.Gauss.SzTorusCore
public import LeanEval.Ore.Lie.ReeF4.Gauss.SzRank1
public import CFSG.LocalAnalysis.SectionRank.LargeRee.SuzukiRelations

/-!
# Transport of the Sz torus Gauss step to `²F₄`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.SectionRank.LargeRee CFSG.Blueprint

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

section Transport

variable (hm : 1 ≤ m) (hK : Nat.card K = ReeTag.F4.prime ^ (2 * m + 1))

/-- `e` sends `blockX` into the Suzuki unipotent group. -/
theorem e_blockX (x : reeFixed ReeTag.F4 K m) (hx : x ∈ blockX (K := K) m 1) :
    ∃ u v : K, r2EquivSuzuki K m hK hm ⟨x, blockX_le_r2 hK hx⟩ = suzukiSElt m K u v := by
  obtain ⟨u, v, h⟩ := exists_vMat_eq_suzukiS (a := m) hx ((mem_reeFixed ReeTag.F4 K m).1 x.2)
  refine ⟨u, v, Subtype.ext (Units.ext ?_)⟩
  simp only [coe_r2EquivSuzuki, coe_r2Rep, coe_suzukiSElt, Subgroup.coe_subtype,
    Function.comp_apply]
  exact h

theorem blockX_of_e (u v : K) : ∃ x : reeFixed ReeTag.F4 K m, ∃ hx : x ∈ blockX (K := K) m 1,
    r2EquivSuzuki K m hK hm ⟨x, blockX_le_r2 hK hx⟩ = suzukiSElt m K u v := by
  obtain ⟨x₀, hx₀, hx₀F, hx₀v⟩ := exists_reeFixed_vMat_eq_suzukiS (a := m) hK u v
  refine ⟨⟨x₀, hx₀F⟩, hx₀, Subtype.ext (Units.ext ?_)⟩
  simp only [coe_r2EquivSuzuki, coe_r2Rep, coe_suzukiSElt, Subgroup.coe_subtype,
    Function.comp_apply]
  exact hx₀v

theorem e_n : r2EquivSuzuki K m hK hm ⟨relNrepHom K m (blockGen 1), relNrepHom_mem_r2 hK⟩ =
    suzukiWElt m K := by
  have : CharP K 2 := ‹CharP K ReeTag.F4.prime›
  refine Subtype.ext (Units.ext ?_)
  simp only [coe_r2EquivSuzuki, coe_r2Rep, coe_suzukiWElt, Subgroup.coe_subtype,
    Function.comp_apply]
  exact vMat_nrep_blockElt_one

theorem e_torus (b : Kˣ) :
    r2EquivSuzuki K m hK hm ⟨reeTorusHom m hK fi_one_mem_longSet b, blockT_le_r2 hK ⟨b, rfl⟩⟩ =
      suzukiDElt m K (b ^ (1 - 2 * (2 ^ m : ℤ))) := by
  rw [r2EquivSuzuki_reeTorusHom]
  exact Subtype.ext (Units.ext rfl)


include hm hK in
/-- Preimage in `r2` of an element of `suzukiU`. -/
theorem exists_blockX_of_mem_U {z : suzukiGroup m K} (hz : z ∈ suzukiU m K) :
    ∃ x : reeFixed ReeTag.F4 K m, ∃ hx : x ∈ blockX (K := K) m 1,
      r2EquivSuzuki K m hK hm ⟨x, blockX_le_r2 hK hx⟩ = z := by
  have hK2 : Nat.card K = 2 ^ (2 * m + 1) := hK
  obtain ⟨u, v, rfl⟩ := (mem_suzukiU_iff hK2).1 hz
  exact blockX_of_e hm hK u v

end Transport

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000 in
/-- The Suzuki-orbit rank-one Gauss step with torus part: `y·T·x` with `x ∈ X₁`, `y ∈ Y₁ = n X₁ n⁻¹`,
`T ∈ T₁` is conjugate by an element of `⟨X₁, Y₁⟩` into `Y₁ · X₁`. -/
theorem sz_torus_gauss_core (hm : 1 ≤ m) (hK : Nat.card K = ReeTag.F4.prime ^ (2 * m + 1))
    {x : reeFixed ReeTag.F4 K m} (hx : x ∈ blockX (K := K) m 1)
    {y : reeFixed ReeTag.F4 K m}
    (hy : y ∈ (blockX (K := K) m 1).map (MulAut.conj (relNrepHom K m (blockGen 1))).toMonoidHom)
    {T : reeFixed ReeTag.F4 K m} (hT : T ∈ reeTorusSub m hK fi_one_mem_longSet) :
    ∃ g ∈ blockX (K := K) m 1 ⊔
        (blockX (K := K) m 1).map (MulAut.conj (relNrepHom K m (blockGen 1))).toMonoidHom,
      ∃ y'' ∈ (blockX (K := K) m 1).map (MulAut.conj (relNrepHom K m (blockGen 1))).toMonoidHom,
        ∃ x'' ∈ blockX (K := K) m 1, g * (y * T * x) * g⁻¹ = y'' * x'' := by
  have hK2 : Nat.card K = 2 ^ (2 * m + 1) := hK
  set e := r2EquivSuzuki K m hK hm with he
  set n : reeFixed ReeTag.F4 K m := relNrepHom K m (blockGen 1) with hn
  obtain ⟨x', hx', rfl⟩ := hy
  obtain ⟨b, rfl⟩ := hT
  obtain ⟨t, v, hxe⟩ := e_blockX hm hK x hx
  obtain ⟨s, w, hx'e⟩ := e_blockX hm hK x' hx'
  set l₀ : Kˣ := b ^ (1 - 2 * (2 ^ m : ℤ)) with hl₀
  obtain ⟨z₀, hz₀, P, Q, z₂, hz₂, A, B, z₃, hz₃, hsz⟩ := CFSG.LeanEval.Ore.SzTorus.sz_final hK2 s w l₀ t v
  obtain ⟨g₀, hg₀, hg₀e⟩ := exists_blockX_of_mem_U hm hK hz₀
  obtain ⟨g₂, hg₂, hg₂e⟩ := exists_blockX_of_mem_U hm hK hz₂
  obtain ⟨g₃, hg₃, hg₃e⟩ := exists_blockX_of_mem_U hm hK hz₃
  obtain ⟨gP, hgP, hgPe⟩ := exists_blockX_of_mem_U hm hK (suzukiSElt_mem_suzukiU m K P Q)
  obtain ⟨gA, hgA, hgAe⟩ := exists_blockX_of_mem_U hm hK (suzukiSElt_mem_suzukiU m K A B)
  have hnr : n ∈ r2 K m hK := relNrepHom_mem_r2 hK
  refine ⟨g₀ * (n * gP * n⁻¹) * g₂, ?_, n * gA * n⁻¹, ⟨gA, hgA, rfl⟩, g₃, hg₃, ?_⟩
  · exact mul_mem (mul_mem (Subgroup.mem_sup_left hg₀)
      (Subgroup.mem_sup_right ⟨gP, hgP, rfl⟩)) (Subgroup.mem_sup_left hg₂)
  · set N : r2 K m hK := ⟨n, hnr⟩ with hN
    have key : (⟨g₀, blockX_le_r2 hK hg₀⟩ * (N * ⟨gP, blockX_le_r2 hK hgP⟩ * N⁻¹) *
          ⟨g₂, blockX_le_r2 hK hg₂⟩ : r2 K m hK) *
        ((N * ⟨x', blockX_le_r2 hK hx'⟩ * N⁻¹) *
          ⟨reeTorusHom m hK fi_one_mem_longSet b, blockT_le_r2 hK ⟨b, rfl⟩⟩ *
          ⟨x, blockX_le_r2 hK hx⟩) *
        (⟨g₀, blockX_le_r2 hK hg₀⟩ * (N * ⟨gP, blockX_le_r2 hK hgP⟩ * N⁻¹) *
          ⟨g₂, blockX_le_r2 hK hg₂⟩ : r2 K m hK)⁻¹ =
        (N * ⟨gA, blockX_le_r2 hK hgA⟩ * N⁻¹) * ⟨g₃, blockX_le_r2 hK hg₃⟩ := by
      apply e.injective
      have eN : e N = suzukiWElt m K := e_n hm hK
      have eT := e_torus hm hK b
      simp only [map_mul, map_inv]
      rw [eN, hg₀e, hg₂e, hg₃e, hgPe, hgAe, hxe, hx'e, eT, suzukiWElt_inv]
      exact hsz
    have := congrArg (r2 K m hK).subtype key
    simpa [hn] using this

end CFSG.LeanEval.Ore

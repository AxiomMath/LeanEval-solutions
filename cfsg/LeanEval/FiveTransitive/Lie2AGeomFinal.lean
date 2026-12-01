module

public import LeanEval.FiveTransitive.Lie2AGeomAssemble
public import LeanEval.FiveTransitive.Lie2AIndex
public import CFSG.ClassicalGroups.Unitary.Simple
public import CFSG.ClassicalGroups.Unitary.Finite

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary CFSG.Open CFSG.LieType.BorelTits

/-- A scalar element of `SU` acts on vectors as a scalar. -/
theorem smul_eq_of_mem_scalars' {K : Type} [Field K] {σ : K ≃+* K} {n : ℕ} {g : SUid σ n}
    (hg : g ∈ (StatedScalars (Fin n) K).subgroupOf (SUid σ n)) :
    ∃ u : Kˣ, ∀ v : Fin n → K, g • v = (u : K) • v := by
  rw [Subgroup.mem_subgroupOf, StatedScalars, MonoidHom.mem_range] at hg
  obtain ⟨u, hu⟩ := hg
  refine ⟨u, fun v => ?_⟩
  rw [smul_def, ← hu, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext k
  simp [Matrix.mulVec_diagonal]

/-- **`psu_index_lower`, sharpened**: every proper subgroup of `PSU(r+1,Q)` has index at least
`Q^r`. -/
theorem psu_index_ge_pow (r p f : ℕ) (hr : 2 ≤ r) {G : Type} [Group G]
    (hmodel : StatedClassicalModel G .PSU (r + 1) p f) (H : Subgroup G) (hH : H ≠ ⊤) :
    (p ^ f) ^ r ≤ H.index := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hsimple := psu_model_simple hmodel
  haveI := psu_model_finite hmodel
  obtain ⟨⟨hp, -, hn, hne⟩, K0, _, hKfin, hK, ⟨eqv⟩⟩ := hmodel
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K0 p := charP_of_card_sq hK
  haveI : Finite K0 := hKfin
  have hσ := isUnitaryInvolution_unitaryInvolution hK
  set σ := unitaryInvolution K0 p f with hσdef
  have hSU : SUid σ (m + 1 + 1) = StatedSU (m + 1 + 1) (p ^ f) K0 := SUid_eq_statedSU hK _
  -- an isotropic vector
  obtain ⟨W⟩ := hσ.nonempty_wittData
  have he : herm σ (W.hypA m) (W.hypA m) = 0 := W.herm_hypA_hypA
  have he0 : W.hypA m ≠ 0 := W.hypA_ne_zero
  -- the projection `SU → PSU` and the action on cosets
  let c1 : ↥(SUid σ (m + 2)) →* ↥(StatedSU (m + 2) (p ^ f) K0) :=
    (MulEquiv.subgroupCongr hSU).toMonoidHom
  let π : ↥(SUid σ (m + 2)) →* G :=
    eqv.symm.toMonoidHom.comp ((QuotientGroup.mk' ((StatedScalars (Fin (m + 2)) K0).subgroupOf
      (StatedSU (m + 2) (p ^ f) K0))).comp c1)
  letI : MulAction ↥(SUid σ (m + 2)) (G ⧸ H) := MulAction.compHom (G ⧸ H) π
  have hcore : H.normalCore = ⊥ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal H.normalCore with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ H.normalCore_le)) hH
  have hfaith : ∀ z ∈ Zg σ (W.hypA m) he, (∀ y : G ⧸ H, z • y = y) → z = 1 := by
    intro z hz hy
    have h1 : π z ∈ H.normalCore := by
      rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
      ext y
      exact hy y
    rw [hcore, Subgroup.mem_bot] at h1
    have h2 : QuotientGroup.mk' ((StatedScalars (Fin (m + 2)) K0).subgroupOf
        (StatedSU (m + 2) (p ^ f) K0)) (c1 z) = 1 := by
      have := congrArg eqv h1
      simpa [π] using this
    have h3 : z ∈ (StatedScalars (Fin (m + 2)) K0).subgroupOf (SUid σ (m + 2)) := by
      have := (QuotientGroup.eq_one_iff _).mp h2
      exact this
    obtain ⟨u, hu⟩ := smul_eq_of_mem_scalars' h3
    obtain ⟨c, hc, hzc⟩ := mem_Zg.mp hz
    have h4 : z • W.hypA m = W.hypA m := Zpar_fix he hzc
    rw [hu] at h4
    have hu1 : (u : K0) = 1 := by
      have : ((u : K0) - 1) • W.hypA m = 0 := by rw [sub_smul, h4, one_smul, sub_self]
      rcases smul_eq_zero.mp this with h5 | h5
      · exact sub_eq_zero.mp h5
      · exact absurd h5 he0
    apply ext_smul
    intro v
    rw [hu, hu1, one_smul, one_smul]
  have key := su_card_ge (p := p) hσ (by omega : 3 ≤ m + 2) he he0 (Ω := G ⧸ H) hfaith
  have hQ : fixCard σ = p ^ f := by
    have := card_eq_fixCard_sq hσ
    rw [hK, sq] at this
    exact (Nat.mul_self_inj.mp this).symm
  rw [hQ] at key
  exact key

end CFSG.Applications.LeanEval.FiveTransitive

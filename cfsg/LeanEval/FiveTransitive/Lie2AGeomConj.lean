module

public import LeanEval.FiveTransitive.Lie2AGeomFunc
public import LeanEval.FiveTransitive.Lie2AGeomConjField

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary
open scoped Pointwise

variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

theorem Zpar_conj (hσ : ∀ c, σ (σ c) = c) {g z : SUid σ n} {c μ : K} (hz : Zpar σ e z c)
    (hg : g • e = μ • e) : Zpar σ e (g * z * g⁻¹) (c * (σ μ * μ)) := fun v => by
  rw [conj_smul_of_tv g z hz v, hg, herm_smul_left, smul_smul]
  module

/-- The parameters of a conjugate of a subgroup of the root group are the original parameters
scaled by the norm of the multiplier. -/
theorem paramGroup_conj (hσ : ∀ c, σ (σ c) = c) (he : herm σ e e = 0) (he0 : e ≠ 0)
    {v0 : Fin n → K} (hv0 : herm σ e v0 = 1) {Z0 : Subgroup (SUid σ n)} (hZ0 : Z0 ≤ Zg σ e he)
    {g : SUid σ n} {μ : K} (hg : g • e = μ • e) (ν : Kˣ) (hν : (ν : K) = σ μ * μ) :
    paramGroup hσ he (Z0.map (MulAut.conj g).toMonoidHom) = ν • paramGroup hσ he Z0 := by
  ext c
  refine Iff.trans ?_ (AddSubgroup.mem_smul_pointwise_iff_exists c ν _).symm
  constructor
  · rintro ⟨-, w, hw, hwc⟩
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hw
    obtain ⟨c', hc', hzc'⟩ := mem_Zg.mp (hZ0 hz)
    have h1 : Zpar σ e ((MulAut.conj g).toMonoidHom z) (c' * (σ μ * μ)) := Zpar_conj hσ hzc' hg
    have h2 : c = c' * (σ μ * μ) := Zpar_unique he0 hwc h1 hv0
    refine ⟨c', ⟨hc', z, hz, hzc'⟩, ?_⟩
    rw [Units.smul_def, smul_eq_mul, hν, h2]; ring
  · rintro ⟨c', ⟨hc', z, hz, hzc'⟩, rfl⟩
    have h1 : Zpar σ e ((MulAut.conj g).toMonoidHom z) (c' * (σ μ * μ)) := Zpar_conj hσ hzc' hg
    refine ⟨?_, _, Subgroup.mem_map_of_mem _ hz, ?_⟩
    · rw [Units.smul_def, smul_eq_mul, hν, map_mul, map_mul, hσ]
      linear_combination (σ μ * μ) * hc'
    · rw [Units.smul_def, smul_eq_mul, hν, mul_comm]; exact h1

theorem exists_pg_of_Fu [Finite K] (hσ : IsUnitaryInvolution σ) (hn : 3 ≤ n) (he : herm σ e e = 0)
    (he0 : e ≠ 0) (ν : Fu σ) :
    ∃ (g : Pg σ e he0) (μ : K), (g : SUid σ n) • e = μ • e ∧ ((ν : Kˣ) : K) = σ μ * μ := by
  obtain ⟨μ, hμ⟩ := hσ.exists_norm (d := ((ν : Kˣ) : K)) ν.2
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hμ
    exact Units.ne_zero _ hμ.symm
  obtain ⟨t, -, ht⟩ := exists_mem_T_smul_eq_smul hσ hn he0 he hμ0
  exact ⟨⟨t, mem_Pg.mpr ⟨μ, ht⟩⟩, μ, ht, hμ.symm⟩

theorem hconj_geom [Finite K] (hσ : IsUnitaryInvolution σ) (hn : 3 ≤ n) (he : herm σ e e = 0)
    (he0 : e ≠ 0) {v0 : Fin n → K} (hv0 : herm σ e v0 = 1) {Z0 : Subgroup (SUid σ n)}
    (hZ0 : Z0 ≤ Zg σ e he) (hne : Z0 ≠ Zg σ e he) :
    Nat.card Z0 ≤ Nat.card (Set.range fun g : Pg σ e he0 =>
      Z0.map (MulAut.conj (g : SUid σ n)).toMonoidHom) := by
  classical
  set C0 := paramGroup hσ.invol he Z0 with hC0
  -- `|Z0| ≤ |C0|`
  have h1 : Nat.card Z0 ≤ Nat.card C0 := by
    refine Nat.card_le_card_of_injective
      (fun z : Z0 => (⟨Classical.choose (mem_Zg.mp (hZ0 z.2)),
        (Classical.choose_spec (mem_Zg.mp (hZ0 z.2))).1, z.1, z.2,
        (Classical.choose_spec (mem_Zg.mp (hZ0 z.2))).2⟩ : C0)) ?_
    intro z z' h
    have hc : Classical.choose (mem_Zg.mp (hZ0 z.2)) = Classical.choose (mem_Zg.mp (hZ0 z'.2)) :=
      congrArg Subtype.val h
    exact Subtype.ext (Zpar_ext (Classical.choose_spec (mem_Zg.mp (hZ0 z.2))).2
      (hc ▸ (Classical.choose_spec (mem_Zg.mp (hZ0 z'.2))).2))
  -- `C0` is a proper subgroup of the trace-zero elements
  have h2 : C0 ≤ (trAdd σ).ker := fun c hc => hc.1
  have h3 : C0 ≠ (trAdd σ).ker := by
    intro heq
    obtain ⟨t, ht, htn⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hZ0 hne)
    obtain ⟨c, hc, hct⟩ := mem_Zg.mp ht
    have hcK : c ∈ (trAdd σ).ker := hc
    rw [← heq] at hcK
    obtain ⟨-, z, hz, hzc⟩ := hcK
    exact htn (Zpar_ext hzc hct ▸ hz)
  have h4 := card_le_ncard_orbit hσ C0 h2 h3
  -- the orbit injects into the conjugates
  choose g μ hg hμ using exists_pg_of_Fu hσ hn he he0
  have hν : ∀ D : MulAction.orbit (Fu σ) C0, ∃ ν : Fu σ, ν • C0 = D.1 := fun D =>
    MulAction.mem_orbit_iff.mp D.2
  choose ν hνD using hν
  have key : ∀ D : MulAction.orbit (Fu σ) C0,
      paramGroup hσ.invol he (Z0.map (MulAut.conj (g (ν D) : SUid σ n)).toMonoidHom) = D.1 := by
    intro D
    rw [paramGroup_conj hσ.invol he he0 hv0 hZ0 (hg (ν D)) ((ν D : Fu σ) : Kˣ) (hμ (ν D))]
    exact hνD D
  have h5 : (MulAction.orbit (Fu σ) C0).ncard ≤ Nat.card (Set.range fun g : Pg σ e he0 =>
      Z0.map (MulAut.conj (g : SUid σ n)).toMonoidHom) := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective
      (fun D => (⟨Z0.map (MulAut.conj (g (ν D) : SUid σ n)).toMonoidHom, ⟨g (ν D), rfl⟩⟩ :
        Set.range fun g : Pg σ e he0 => Z0.map (MulAut.conj (g : SUid σ n)).toMonoidHom)) ?_
    intro D D' h
    have := congrArg (fun W : Set.range fun g : Pg σ e he0 =>
      Z0.map (MulAut.conj (g : SUid σ n)).toMonoidHom => paramGroup hσ.invol he W.1) h
    simp only [key] at this
    exact Subtype.ext this
  exact h1.trans (h4.trans h5)

end CFSG.Applications.LeanEval.FiveTransitive

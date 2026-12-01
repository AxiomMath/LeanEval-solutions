module

public import LeanEval.Ore.Sporadic.Local.BA.Theta

/-!
# B-A4: `θ : KB → Co2` is onto with kernel `E`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Monster.B CFSG.Monster.B.CTIB MulOpposite CFSG.Blueprint CFSG.Monster.B.Short CFSG.Monster
  CFSG.Monster.Code CFSG.Monster.Griess CFSG.Monster.Spin CFSG.Monster.SpinLattice
  CFSG.Sporadic.Co2Cert CFSG.Blueprint.NativeSporadic

theorem quotient_exact :
    (∀ k : Kstab (phi0 (coordOf rStar)), ∃ g : Jbar, (g : Cbar) ∈ (LB ιB).unop ∧ jbarToKv g = k) ∧
    ∃ b : Module.Basis (Fin 22) (ZMod 2) (Wv (phi0 (coordOf rStar))),
      (∀ i, b i = Multiplicative.toAdd (psiBar (eE i))) ∧ Function.Injective (kvGL b) ∧
      (kvGL b).range = Subgroup.closure ({Max2.R1u, Max2.R2u} : Set (GL (Fin 22) (ZMod 2))) ∧
      Nat.card (Subgroup.closure ({Max2.R1u, Max2.R2u} : Set (GL (Fin 22) (ZMod 2)))) =
        42305421312000 :=
  pinned_B_max2_quotient_exact_order CTIB.betaS_explicit ιB ιB_beta

theorem psi_surjective : Function.Surjective (jbarToKv.comp kappa) := by
  intro k
  obtain ⟨g, hgL, hgk⟩ := quotient_exact.1 k
  have h1 : op (g : Cbar) ∈ KB.map (etaS gSeq ιB) := hgL
  obtain ⟨x, hx, hxg⟩ := h1
  refine ⟨⟨x⁻¹, KB.inv_mem hx⟩, ?_⟩
  rw [← hgk]
  show jbarToKv (kappa ⟨x⁻¹, _⟩) = jbarToKv g
  congr 1
  apply Subtype.ext
  show ((ηB x⁻¹).unop)⁻¹ = (g : Cbar)
  have : ηB x = op (g : Cbar) := hxg
  rw [map_inv, this]
  simp

theorem phi_range : phi.range = (kvGL preB.b).range := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨x, hx⟩ := psi_surjective k
    exact ⟨x, by simp [phi, ← hx]⟩

theorem theta0_range_closure : theta0.range = Subgroup.map (MulAut.conj Tu).toMonoidHom
    (Subgroup.closure ({Max2.R1u, Max2.R2u} : Set (GL (Fin 22) (ZMod 2)))) := by
  obtain ⟨b, hb, -, hrange, -⟩ := quotient_exact.2
  have hbeq : b = preB.b := Module.Basis.eq_of_apply_eq fun i => by
    rw [hb, show preB.b i = _ from psiBasis_apply _ _ _ i]; rfl
  subst hbeq
  rw [theta0, MonoidHom.range_comp, phi_range, hrange]

theorem theta0_range_le : theta0.range ≤ eps.range := by
  rw [theta0_range_closure, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with rfl | hy
  · exact ⟨evalWord w1, by rw [← conj_R1]; rfl⟩
  · rw [Set.mem_singleton_iff.1 hy]
    exact ⟨evalWord w2, by rw [← conj_R2]; rfl⟩

theorem natCard_eps_range : Nat.card eps.range = 42305421312000 := by
  rw [← natCard_Co2]
  exact Nat.card_congr (MonoidHom.ofInjective eps_injective).toEquiv.symm

theorem natCard_theta0_range : Nat.card theta0.range = 42305421312000 := by
  obtain ⟨b, -, -, -, hcard⟩ := quotient_exact.2
  rw [theta0_range_closure, Subgroup.card_map_of_injective (MulEquiv.injective _)]
  exact hcard

theorem theta0_range : theta0.range = eps.range := by
  haveI : Finite eps.range := Nat.finite_of_card_ne_zero (by rw [natCard_eps_range]; norm_num)
  exact Subgroup.eq_of_le_of_card_ge theta0_range_le
    (by rw [natCard_eps_range, natCard_theta0_range])

theorem theta0_mem (x : KB) : theta0 x ∈ eps.range := theta0_range ▸ ⟨x, rfl⟩

@[expose] noncomputable def thetaIso : Co2 ≃* eps.range := MonoidHom.ofInjective eps_injective

@[expose] noncomputable def theta1 : KB →* eps.range := MonoidHom.codRestrict theta0 eps.range theta0_mem

/-- the quotient map `KB → Co2` -/
@[expose] noncomputable def theta : KB →* Co2 where
  toFun x := thetaIso.symm (theta1 x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]

theorem eps_theta (x : KB) : eps (theta x) = theta0 x := by
  exact MonoidHom.apply_ofInjective_symm eps_injective ⟨theta0 x, theta0_mem x⟩

theorem theta_eq_one (x : KB) : theta x = 1 ↔ (x : NativeSporadic.B) ∈ E := by
  rw [← theta0_eq_one, ← eps_theta]
  exact (map_eq_one_iff eps eps_injective).symm

theorem theta_surjective : Function.Surjective theta := by
  intro c
  have : eps c ∈ theta0.range := theta0_range ▸ ⟨c, rfl⟩
  obtain ⟨x, hx⟩ := this
  exact ⟨x, eps_injective (by rw [eps_theta, hx])⟩

theorem theta_cB : theta ⟨cB, cB_mem⟩ = evalWord w1 :=
  eps_injective (by rw [eps_theta, theta0_cB])

theorem theta_dB : theta ⟨dB, dB_mem⟩ = evalWord w2 :=
  eps_injective (by rw [eps_theta, theta0_dB])

end CFSG.LeanEval.Ore.Sporadic.Local.BA

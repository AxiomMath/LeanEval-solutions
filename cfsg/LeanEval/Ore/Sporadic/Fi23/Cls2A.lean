module

public import LeanEval.Ore.Sporadic.Fi23.AData
public import LeanEval.Ore.Sporadic.Fi23.CentEquiv
public import CFSG.Sporadic.Fi23.Transposition
public import LeanEval.Ore.Sporadic.Fi23.ClassData
public import LeanEval.Ore.Sporadic.Fi23.BigLabD

/-!
# Fi23 class `r15` = 2A: the centraliser bound by orbit–stabiliser

`tauK 15 = S · ρ d · S⁻¹` with `S = τ_{0,26019}`; the centraliser of `d` in `J` has order
`|J| / 31671 = 129123503308800` (`card_centralizer_d`), so the direct disjunct of `HclsOr` holds for class 15.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables CFSG.Sporadic.Fi23 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.Sporadic.Fi23.Native Wit

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The path code of the transposition-like element `τ_{0,26019}` conjugating `d` to the class representative `tauK 15`. -/
@[expose] def sL : List PA := [(false, 0, 26019)]

/-- The code `sL` is a valid path code. -/
theorem sL_valid : Fi23Tab.fast.path.Valid sL := by
  intro a ha
  simp only [sL, List.mem_singleton] at ha
  subst ha
  refine ⟨by norm_num, ?_⟩
  show 26019 < CNT 0
  decide +kernel

/-- On the base points, the code `sL · d · sL⁻¹` agrees with the class representative `cs 15`. -/
theorem base15 : ∀ j < 6, Fi23Tab.fast.path.ev sL (dEv (Fi23Tab.fast.path.ev (invPath sL) j)) =
    Fi23Tab.fast.path.ev (cs ⟨15, by decide⟩) j := by
  decide +kernel


/-- The permutation `ρ d` acts on points below `31671` as the computed map `dEv`. -/
theorem app_rho_d {r : ℕ} (hr : r < 31671) : app (ρ d) r = dEv r := by
  rw [dEv_eq r hr]
  unfold app
  rw [dif_pos hr]
  exact ρ_val d r hr

/-- the class representative `r15` is a conjugate of `ρ d` by a path element -/
theorem tau15_conj : tauK ⟨15, by decide⟩ =
    Fi23Tab.fast.path.perm sL * ρ d * (Fi23Tab.fast.path.perm sL)⁻¹ := by
  have hS := Fi23Tab.fast.path.perm_mem _ sL_valid
  have hv := Fi23Tab.fast.path.valid_inv sL_valid
  have hmem : (tauK ⟨15, by decide⟩)⁻¹ * (Fi23Tab.fast.path.perm sL * ρ d * (Fi23Tab.fast.path.perm sL)⁻¹) ∈ Gp :=
    Gp.mul_mem (Gp.inv_mem (tauK_mem _)) (Gp.mul_mem (Gp.mul_mem hS (ρ_mem_Gp d)) (Gp.inv_mem hS))
  refine (inv_mul_eq_one.1 (fi23_base _ hmem (fun j hj => ?_)))
  have h1 : app (Fi23Tab.fast.path.perm sL)⁻¹ j = Fi23Tab.fast.path.ev (invPath sL) j := by
    rw [← Fi23Tab.fast.path.perm_inv, ← Fi23Tab.fast.path.ev_eq _ hv j (by omega)]
  have h2 : app (ρ d) (app (Fi23Tab.fast.path.perm sL)⁻¹ j) = dEv (Fi23Tab.fast.path.ev (invPath sL) j) := by
    rw [h1]
    refine app_rho_d ?_
    rw [← h1]; exact app_lt _ (by omega)
  have hr : app (Fi23Tab.fast.path.perm sL)⁻¹ j < 31671 := app_lt _ (by omega)
  have hlt : dEv (Fi23Tab.fast.path.ev (invPath sL) j) < 31671 := by rw [← h2]; exact app_lt _ hr
  have h4 : app (Fi23Tab.fast.path.perm sL) (dEv (Fi23Tab.fast.path.ev (invPath sL) j)) =
      Fi23Tab.fast.path.ev sL (dEv (Fi23Tab.fast.path.ev (invPath sL) j)) :=
    (Fi23Tab.fast.path.ev_eq _ sL_valid _ hlt).symm
  have h3 : app (Fi23Tab.fast.path.perm sL * ρ d * (Fi23Tab.fast.path.perm sL)⁻¹) j =
      app (tauK ⟨15, by decide⟩) j := by
    rw [app_mul, app_mul, h2, h4, base15 j hj]
    exact Fi23Tab.fast.path.ev_eq _ (hvc _) j (by omega)
  rw [app_mul, h3, app_inv_app]

/-- The range of the permutation representation `ρ` is `Gp`. -/
theorem hGp_eq : ρ.range = Gp := Subgroup.ext fun x => by rw [mem_Gp_iff, MonoidHom.mem_range]

/-- `J ≃* Gp`, `g ↦ ρ g` -/
@[expose] noncomputable def rhoE : J ≃* Gp :=
  (MonoidHom.ofInjective ρ_injective).trans (MulEquiv.subgroupCongr hGp_eq)

/-- The isomorphism `rhoE` onto `Gp` has underlying value `ρ g`. -/
theorem rhoE_val (g : J) : (rhoE g).1 = ρ g := by
  simp [rhoE, MonoidHom.ofInjective_apply]

/-- conjugation by `S` -/
@[expose] noncomputable def psiE : J ≃* Gp :=
  rhoE.trans (MulAut.conj (⟨Fi23Tab.fast.path.perm sL, Fi23Tab.fast.path.perm_mem _ sL_valid⟩ : Gp))

/-- The isomorphism `psiE` sends `d` to the class representative `tauK 15`. -/
theorem psiE_d : psiE d = ⟨tauK ⟨15, by decide⟩, tauK_mem _⟩ := by
  apply Subtype.ext
  have h1 : (psiE d).1 = Fi23Tab.fast.path.perm sL * ρ d * (Fi23Tab.fast.path.perm sL)⁻¹ := by
    rw [← rhoE_val d]
    simp [psiE, MulAut.conj_apply]
  rw [h1]
  exact tau15_conj.symm

/-- The centraliser of the involution `d` in `J` has order `129123503308800`. -/
theorem t1 : Nat.card (Subgroup.centralizer ({d} : Set J)) = 129123503308800 := card_centralizer_d

/-- the order of the centraliser of the class-15 representative -/
theorem cent15 : Nat.card (Subgroup.centralizer
    ({(⟨tauK ⟨15, by decide⟩, tauK_mem _⟩ : Gp)} : Set Gp)) = 129123503308800 := by
  exact @cent_transfer J Gp inferInstance inferInstance psiE d _ psiE_d _ t1

/-- The centraliser-order product of the class data for class 15 is `129123503308800`, the centraliser order of `d`. -/
theorem nprod15 : Nprod (A ⟨15, by decide⟩) 0 6 = 129123503308800 := by decide +kernel

/-- **Class 15 (= 2A): the direct centraliser bound.** -/
theorem cent15_le : Nat.card (Subgroup.centralizer
    ({(⟨Fi23Tab.fast.path.perm (cs ⟨15, by decide⟩), Fi23Tab.fast.path.perm_mem _ (hvc _)⟩ : Gp)} : Set Gp))
      ≤ Nprod (A ⟨15, by decide⟩) 0 6 :=
  (cent15.trans nprod15.symm).le

end CFSG.LeanEval.Ore.Fi23S.Asm

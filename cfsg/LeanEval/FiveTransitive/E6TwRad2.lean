module

public import LeanEval.FiveTransitive.E6TwRad1
public import CFSG.LieType.Chevalley.E6GraphInvertedRootRotation

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace E6Tw

section Big

variable (K : Type) [Field K]

/-- The Heisenberg radical of the highest root of `E6` over `K`, as an `HRV` datum over `K`
(one-dimensional root groups); it computes all commutators of the twisted data. -/
@[expose] noncomputable def big : HRV (ModGL TwistTag.E6.tag K) K (Fin 20) (fun _ => K) where
  par := par
  hpar := par_par
  x i := pinnedHom TwistTag.E6.tag K (rad i)
  z := pinnedHom TwistTag.E6.tag K theta
  hz := pinnedHom_injective _ _ _
  b i := (cstE i : K) • LinearMap.mul K K
  hcomm i a c := by
    change ⁅pinnedX TwistTag.E6.tag K (rad i) a, pinnedX TwistTag.E6.tag K (rad (par i)) c⁆ =
      pinnedX TwistTag.E6.tag K theta _
    rw [comm_pinnedX_rad_par_E6]
    congr 1
    simp [mul_assoc]
  hcomm' i j h a c :=
    commutatorElement_eq_one_iff_commute.2 (commute_pinnedX_rad_E6 h a c)
  hzc i a c := commute_pinnedX_rad_theta_E6 i _ _

theorem big_nd (i : Fin 20) (v : K) (hv : v ≠ 0) : ∃ w : K, (big K).b i v w ≠ 0 := by
  refine ⟨1, ?_⟩
  change (cstE i : K) • (v * 1) ≠ 0
  rcases cstE_unit i with h | h <;> rw [h] <;> simpa using hv

end Big

section Twist

variable {K : Type} [Field K] (σ : K →+* K)

/-- the twist `g ↦ φ σ(g) φ⁻¹` on `GL(RootModule)`. -/
noncomputable abbrev tw : ModGL TwistTag.E6.tag K →* ModGL TwistTag.E6.tag K :=
  twistHom TwistTag.E6 K σ

theorem tw_two (hσ2 : ∀ c, σ (σ c) = c) (g : ModGL TwistTag.E6.tag K) :
    tw σ (tw σ g) = g := by
  set d := diagramMap TwistTag.E6 K with hdd
  have hd : d ^ 2 = 1 := diagramMap_pow_order TwistTag.E6 K
  have h2d : d * d = 1 := by rw [← pow_two]; exact hd
  have h2 : σ.comp σ = RingHom.id K := RingHom.ext hσ2
  have hid : Units.map (entrywiseHom (RingHom.id K)) g = g := by
    ext1
    simp only [Units.coe_map]
    exact entrywise_id _
  set E := Units.map (entrywiseHom σ) with hE
  have e2 : E (E g) = g := by
    rw [hE, units_map_entrywiseHom_comp, h2]
    exact hid
  have hc : ∀ x, E (d * x * d⁻¹) = d * E x * d⁻¹ := by
    intro x
    rw [map_mul, map_mul, map_inv, hE, units_map_entrywiseHom_diagramMap]
  have t : ∀ x, tw σ x = d * E x * d⁻¹ := fun x => rfl
  rw [t, t, hc, e2]
  calc d * (d * g * d⁻¹) * d⁻¹ = (d * d) * g * (d * d)⁻¹ := by group
    _ = g := by rw [h2d]; simp

/-- the graph automorphism on root vectors. -/
@[expose] def rhoV (γ : Vec) : Vec := permLattice TwistTag.E6.perm γ

theorem rad_rho : ∀ i, rhoV (rad i) = rad (rho i) := by
  intro i
  revert i
  decide +kernel

theorem rhoV_theta : rhoV theta = theta := by decide +kernel

open Classical in
/-- the sign with which the graph automorphism conjugates `pinnedX γ`. -/
@[expose] noncomputable def eps (K : Type) [Field K] (γ : Vec) : K :=
  if h : IsRoot TwistTag.E6.tag γ then
    (diagramMap_conj_pinnedX (K := K) TwistTag.E6 h).choose else 1

theorem eps_spec (K : Type) [Field K] {γ : Vec} (h : IsRoot TwistTag.E6.tag γ) :
    eps K γ * eps K γ = 1 ∧ ∀ c : K, diagramMap TwistTag.E6 K * pinnedX TwistTag.E6.tag K γ c *
      (diagramMap TwistTag.E6 K)⁻¹ = pinnedX TwistTag.E6.tag K (rhoV γ) (eps K γ * c) := by
  classical
  have := (diagramMap_conj_pinnedX (K := K) TwistTag.E6 h).choose_spec
  unfold eps
  rw [dif_pos h]
  exact this

theorem eps_sq {γ : Vec} (h : IsRoot TwistTag.E6.tag γ) : eps K γ = 1 ∨ eps K γ = -1 :=
  mul_self_eq_one_iff.1 (eps_spec K h).1

theorem sigma_eps {γ : Vec} (h : IsRoot TwistTag.E6.tag γ) : σ (eps K γ) = eps K γ := by
  rcases eps_sq (K := K) h with e | e <;> rw [e] <;> simp

theorem tw_X {γ : Vec} (h : IsRoot TwistTag.E6.tag γ) (c : K) :
    tw σ (pinnedX TwistTag.E6.tag K γ c) =
      pinnedX TwistTag.E6.tag K (rhoV γ) (eps K γ * σ c) := by
  have e : Units.map (entrywiseHom σ) (pinnedX TwistTag.E6.tag K γ c) =
      pinnedX TwistTag.E6.tag K γ (σ c) := Units.ext (entrywise_pinnedX σ γ c)
  rw [twistHom_apply, e]
  exact (eps_spec K h).2 (σ c)

end Twist

end E6Tw

end CFSG.Applications.LeanEval.FiveTransitive

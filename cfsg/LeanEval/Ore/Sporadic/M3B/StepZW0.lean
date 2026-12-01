module

public import LeanEval.Ore.Sporadic.M3B.PGroup
public import LeanEval.Ore.Sporadic.M3B.PCent
public import LeanEval.Ore.Sporadic.M3B.PQ3
public import LeanEval.Ore.Sporadic.M3B.PCo3
public import LeanEval.Ore.Sporadic.M3B.H0

/-!
# M3B P13 (generic part): `|C(z) ∩ C(tbw)| ≤ B · 2^(d+1)`

`z0 ∈ Gmat` conjugate to `xGmat` by `hz` (`hz z0 = x hz`), `hz tbw = tp hz`, with `tp ∈ Hmat` acting on
`Qmat/⟨x⟩` as the matrix `M` with fixed space of dimension `d`, and `B` a bound for the Co1 centralizers of
the elements of order 3 with fixed space of dimension `d`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open Module CFSG.Blueprint CFSG.Monster.Existence.Co1Bridge CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.LeanEval.Ore.M

theorem mem_HmatG_of_comm (g : Gmat) (h : g * xGmat = xGmat * g) : g ∈ HmatG := by
  refine Subgroup.mem_subgroupOf.2 ?_
  rw [← Gmat_inf_centralizer_xmat]
  refine Subgroup.mem_inf.2 ⟨g.2, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
  exact congrArg Subtype.val h

theorem card_cent_le_generic (z0 hz : Gmat) (tp : HmatG) (M : List (List Bool)) (eps : List Bool)
    (d B : ℕ)
    (hxz : hz * z0 = xGmat * hz) (htp : hz * tbw = (tp : Gmat) * hz)
    (h3 : (tp : Gmat) ^ 3 = 1)
    (hk : ∀ j < 24, (tp : Gmat) * gw (rLet j) = gw (actWord M eps j) * (tp : Gmat))
    (hd : finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (Mmat M - 1))) = d)
    (hd24 : d ≠ 24)
    (hco : ∀ c : NativeSporadic.Co1, c ^ 3 = 1 →
      finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (Xm c - 1))) = d →
      Nat.card ↥(Subgroup.centralizer ({c} : Set NativeSporadic.Co1)) ≤ B) :
    Nat.card ↥(Subgroup.centralizer ({z0} : Set Gmat) ⊓ Subgroup.centralizer ({tbw} : Set Gmat)) ≤
      B * (2 * 2 ^ d) := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Finite NativeSporadic.Co1 := Finite.of_equiv _ co1EquivJ24.symm.toEquiv
  set S := Subgroup.centralizer ({z0} : Set Gmat) ⊓ Subgroup.centralizer ({tbw} : Set Gmat)
  -- the conjugation map into `C_{Hmat}(tp)`
  have hxe : xGmat = hz * z0 * hz⁻¹ := by rw [hxz, mul_inv_cancel_right]
  have hte : (tp : Gmat) = hz * tbw * hz⁻¹ := by rw [htp, mul_inv_cancel_right]
  have hcomm_x : ∀ g : S, hz * (g : Gmat) * hz⁻¹ * xGmat = xGmat * (hz * (g : Gmat) * hz⁻¹) := by
    intro g
    have hg := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 g.2).1 z0 rfl
    rw [hxe]
    calc hz * (g : Gmat) * hz⁻¹ * (hz * z0 * hz⁻¹) = hz * ((g : Gmat) * z0) * hz⁻¹ := by group
      _ = hz * (z0 * (g : Gmat)) * hz⁻¹ := by rw [hg]
      _ = hz * z0 * hz⁻¹ * (hz * (g : Gmat) * hz⁻¹) := by group
  have hmemH : ∀ g : S, hz * (g : Gmat) * hz⁻¹ ∈ HmatG := fun g => mem_HmatG_of_comm _ (hcomm_x g)
  have hcomm_t : ∀ g : S, (⟨hz * (g : Gmat) * hz⁻¹, hmemH g⟩ : HmatG) * tp =
      tp * ⟨hz * (g : Gmat) * hz⁻¹, hmemH g⟩ := by
    intro g
    apply Subtype.ext
    have hg := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 g.2).2 tbw rfl
    show hz * (g : Gmat) * hz⁻¹ * (tp : Gmat) = (tp : Gmat) * (hz * (g : Gmat) * hz⁻¹)
    rw [hte]
    calc hz * (g : Gmat) * hz⁻¹ * (hz * tbw * hz⁻¹) = hz * ((g : Gmat) * tbw) * hz⁻¹ := by group
      _ = hz * (tbw * (g : Gmat)) * hz⁻¹ := by rw [hg]
      _ = hz * tbw * hz⁻¹ * (hz * (g : Gmat) * hz⁻¹) := by group
  have hinj : Nat.card S ≤ Nat.card (Subgroup.centralizer ({tp} : Set HmatG)) := by
    refine Nat.card_le_card_of_injective
      (fun g : S => (⟨⟨hz * (g : Gmat) * hz⁻¹, hmemH g⟩, ?_⟩ :
        Subgroup.centralizer ({tp} : Set HmatG))) ?_
    · rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact (hcomm_t g).symm
    · intro a b hab
      have := congrArg (fun y => ((y.1 : HmatG) : Gmat)) hab
      apply Subtype.ext; apply Subtype.ext
      simpa using this
  -- the extension bound
  have hker : ∀ h : HmatG, thetaM h = 1 ↔ (h : Gmat) ∈ QmatG := thetaM_eq_one
  have hext := card_cent_le_of_hom HmatG QmatG thetaM hker tp
  -- fixed space of `U_tp`
  have hU : finrank (ZMod 2) (LinearMap.ker (Uh tp - 1)) = d := by
    rw [finrank_ker_Uh_eq tp M eps hk, hd]
  have hXm : finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (Xm (thetaM tp) - 1))) = d := by
    rw [← finrank_ker_Uh, hU]
  have hc3 : (thetaM tp) ^ 3 = 1 := by
    rw [← map_pow]
    have : tp ^ 3 = 1 := Subtype.ext h3
    rw [this, map_one]
  have hcent := hco (thetaM tp) hc3 hXm
  have hQ := card_cQ_le tp d hU.le
  calc Nat.card S ≤ Nat.card (Subgroup.centralizer ({tp} : Set HmatG)) := hinj
    _ ≤ _ := hext
    _ ≤ B * (2 * 2 ^ d) := Nat.mul_le_mul hcent hQ

end CFSG.LeanEval.Ore.M3B

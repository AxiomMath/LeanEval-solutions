module

public import LeanEval.Ore.Sporadic.M3B.PTheta
public import LeanEval.Ore.Sporadic.M3B.PQ0
public import LeanEval.Ore.Sporadic.M3B.PBasis

/-!
# M3B P13: the centralizer of `h ∈ Hmat` in `Qmat` has at most `2 · 2^d` elements,
`d` the dimension of the fixed space of `U_h` on `L2`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Visible CFSG.Blueprint CFSG.Monster.Existence
  CFSG.Monster.Spin CFSG.Monster.SpinLattice CFSG.Monster.Existence.Co1Bridge CFSG.LeanEval.Ore.M
  CFSG.Monster.VisQuot CFSG.Monster.VisCert CFSG.Monster.ScalarKernel Module

theorem card_L2_ker (U : L2 →ₗ[ZMod 2] L2) (d : ℕ) (hd : finrank (ZMod 2) (LinearMap.ker (U - 1)) ≤ d) :
    Nat.card (LinearMap.ker (U - 1)) ≤ 2 ^ d := by
  haveI : Module.Finite (ZMod 2) L2 := Module.finite_of_finrank_pos (by rw [finrank_L2]; norm_num)
  haveI : Finite L2 := Module.finite_of_finite (ZMod 2)
  letI : Fintype (LinearMap.ker (U - 1)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (U - 1))]
  rw [ZMod.card]
  exact Nat.pow_le_pow_right (by norm_num) hd

theorem psiM_fixed (h : HmatG) (e : QmatG) (hc : (h : Gmat) * (e : Gmat) = (e : Gmat) * (h : Gmat)) :
    Uh h (Multiplicative.toAdd (psiM e)) = Multiplicative.toAdd (psiM e) := by
  have he : (h : Gmat) * (e : Gmat) * (h : Gmat)⁻¹ ∈ QmatG := by
    rw [hc, mul_inv_cancel_right]; exact e.2
  have := Uh_action h e he
  have e' : (⟨(h : Gmat) * (e : Gmat) * (h : Gmat)⁻¹, he⟩ : QmatG) = e := by
    apply Subtype.ext
    show (h : Gmat) * (e : Gmat) * (h : Gmat)⁻¹ = e
    rw [hc, mul_inv_cancel_right]
  rw [e'] at this
  exact this.symm

theorem card_ker_psiM_le : Nat.card (psiM.ker) ≤ 2 := by
  classical
  have : Nat.card (psiM.ker) ≤ Nat.card Bool := by
    refine Nat.card_le_card_of_injective (fun e => decide ((e : QmatG).1 = 1)) ?_
    intro a b hab
    have ha := (psiM_eq_one a.1).1 a.2
    have hb := (psiM_eq_one b.1).1 b.2
    apply Subtype.ext; apply Subtype.ext
    by_cases h1 : (a.1 : Gmat) = 1
    · have : decide ((a : QmatG).1 = 1) = true := by simpa using h1
      have h2 : (b.1 : Gmat) = 1 := by
        by_contra hne
        have : decide ((b : QmatG).1 = 1) = false := by simpa using hne
        simp_all
      rw [h1, h2]
    · have : decide ((a : QmatG).1 = 1) = false := by simpa using h1
      have h2 : (b.1 : Gmat) ≠ 1 := by
        intro hb1
        have : decide ((b : QmatG).1 = 1) = true := by simpa using hb1
        simp_all
      have hx1 : (a.1 : Gmat) = xGmat := ha.resolve_left h1
      have hx2 : (b.1 : Gmat) = xGmat := hb.resolve_left h2
      rw [hx1, hx2]
  simpa using this

theorem card_cQ_le (h : HmatG) (d : ℕ)
    (hd : finrank (ZMod 2) (LinearMap.ker (Uh h - 1)) ≤ d) :
    Nat.card ↥(QmatG ⊓ Subgroup.centralizer ({(h : Gmat)} : Set Gmat)) ≤ 2 * 2 ^ d := by
  set S := QmatG ⊓ Subgroup.centralizer ({(h : Gmat)} : Set Gmat) with hS
  have hmemQ : ∀ e : S, (e : Gmat) ∈ QmatG := fun e => (Subgroup.mem_inf.1 e.2).1
  have hcomm : ∀ e : S, (h : Gmat) * (e : Gmat) = (e : Gmat) * (h : Gmat) := fun e =>
    Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 e.2).2 (h : Gmat) rfl
  let incl : S →* QmatG :=
    { toFun := fun e => ⟨e, hmemQ e⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let φ : S →* Multiplicative L2 := psiM.comp incl
  have h1 : Nat.card S = Nat.card φ.range * Nat.card φ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, mul_comm]
  have h2 : Nat.card φ.range ≤ 2 ^ d := by
    haveI : Module.Finite (ZMod 2) L2 := Module.finite_of_finrank_pos (by rw [finrank_L2]; norm_num)
    haveI : Finite L2 := Module.finite_of_finite (ZMod 2)
    refine le_trans (Nat.card_le_card_of_injective
      (fun x : φ.range => (⟨Multiplicative.toAdd x.1, ?_⟩ : LinearMap.ker (Uh h - 1))) ?_)
      (card_L2_ker (Uh h) d hd)
    · obtain ⟨e, he⟩ := x.2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      rw [← he]
      exact psiM_fixed h (incl e) (hcomm e)
    · intro a b hab
      have := congrArg Subtype.val hab
      exact Subtype.ext (Multiplicative.toAdd.injective this)
  have h3 : Nat.card φ.ker ≤ 2 := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun e : φ.ker => (⟨incl e.1, ?_⟩ : psiM.ker)) ?_) card_ker_psiM_le
    · exact e.2
    · intro a b hab
      apply Subtype.ext
      have := congrArg (fun y => ((y.1 : QmatG) : Gmat)) hab
      exact Subtype.ext this
  rw [h1]
  calc Nat.card φ.range * Nat.card φ.ker ≤ 2 ^ d * 2 := Nat.mul_le_mul h2 h3
    _ = 2 * 2 ^ d := mul_comm _ _

end CFSG.LeanEval.Ore.M3B

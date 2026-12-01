module

public import LeanEval.Ore.Sporadic.LyR3.Five.ReduceA
public import LeanEval.Ore.Sporadic.Criteria

/-!
# Ly 5A, part (b): the generic Sylow-5 covering argument

If a subgroup `S = ⟨g_0, …, g_5⟩` has exactly `5^6 = |G|_5` elements `Φ k` (`k < 15625`), is closed under right
multiplication by the `g_j`, and every `Φ k` is a commutator, then every element of `5`-power order of `G` is a
commutator.
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.LeanEval.Ore

theorem five_pow_comm_generic {G : Type*} [Group G] [Finite G] (Phi g tau : ℕ → G) (nx : ℕ → ℕ → ℕ)
    (ci cw : ℕ → ℕ) (m : ℕ)
    (hstep : ∀ j < 6, ∀ k < 15625, nx j k < 15625 ∧ Phi k * g j = Phi (nx j k))
    (hpow : ∀ j < 6, g j ^ 5 = 1)
    (hmem : ∀ k, Phi k ∈ Subgroup.closure (Set.range fun j : Fin 6 => g j.val))
    (hzero : Phi 0 = 1)
    (hinj : ∀ k < 15625, ∀ k' < 15625, Phi k = Phi k' → k = k')
    (hcov : ∀ k < 15625, Phi k = tau (ci k) * Phi (cw k) * (tau (ci k))⁻¹ * (Phi (cw k))⁻¹ ∧
      cw k < 15625)
    (hcard : Nat.card G = 5 ^ 6 * m) (hm : ¬ 5 ∣ m) :
    ∀ x : G, (∃ e : ℕ, orderOf x = 5 ^ e) → x ∈ commutatorSet G := by
  classical
  set S : Subgroup G := Subgroup.closure (Set.range fun j : Fin 6 => g j.val) with hS
  have hform : ∀ s ∈ S, ∃ k < 15625, s = Phi k := by
    intro s hs
    induction hs using Subgroup.closure_induction_right with
    | one => exact ⟨0, by norm_num, hzero.symm⟩
    | mul_right x hx y hy ih =>
      obtain ⟨k, hk, rfl⟩ := ih
      obtain ⟨j, rfl⟩ := hy
      obtain ⟨h1, h2⟩ := hstep j j.2 k hk
      exact ⟨nx j k, h1, h2⟩
    | mul_inv_cancel x hx y hy ih =>
      obtain ⟨k, hk, rfl⟩ := ih
      obtain ⟨j, rfl⟩ := hy
      have hinv : (g j.val)⁻¹ = g j.val * g j.val * g j.val * g j.val := by
        rw [inv_eq_iff_mul_eq_one]
        calc g j.val * (g j.val * g j.val * g j.val * g j.val) = g j.val ^ 5 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = 1 := hpow j j.2
      obtain ⟨a1, e1⟩ := hstep j j.2 k hk
      obtain ⟨a2, e2⟩ := hstep j j.2 _ a1
      obtain ⟨a3, e3⟩ := hstep j j.2 _ a2
      obtain ⟨a4, e4⟩ := hstep j j.2 _ a3
      refine ⟨_, a4, ?_⟩
      rw [hinv, ← mul_assoc, ← mul_assoc, ← mul_assoc, e1, e2, e3, e4]
  have hcardS : Nat.card S = 5 ^ 6 := by
    let T0 : Finset G := (Finset.range 15625).image Phi
    have hinj' : Set.InjOn Phi (Finset.range 15625 : Set ℕ) := by
      intro a ha b hb hab
      exact hinj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) hab
    have hT : T0.card = 15625 := by
      rw [Finset.card_image_of_injOn hinj']; exact Finset.card_range _
    have hSe : ((S : Subgroup G) : Set G) = (T0 : Set G) := by
      ext z
      constructor
      · intro hz
        obtain ⟨k, hk, rfl⟩ := hform z (SetLike.mem_coe.1 hz)
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩)
      · intro hz
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        exact hmem k
    have : Nat.card S = Nat.card (T0 : Set G) := by rw [← SetLike.coe_sort_coe, hSe]
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, hT]; norm_num
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro x ⟨e, hx⟩
  obtain ⟨c, -, hc⟩ := sylow_conj_mem (p := 5) (k := 6) (m := m) (⊤ : Subgroup G) S le_top
    (by rw [Nat.card_congr (Subgroup.topEquiv).toEquiv, hcard]) hcardS hm x (Subgroup.mem_top x) hx
  obtain ⟨k, hk, hkx⟩ := hform _ hc
  obtain ⟨hcov1, -⟩ := hcov k hk
  have hcomm : c * x * c⁻¹ ∈ commutatorSet G := by
    rw [hkx, hcov1]
    exact ⟨tau (ci k), Phi (cw k), by rw [commutatorElement_def]⟩
  have := conj_mem_commutatorSet hcomm c⁻¹
  simpa [mul_assoc] using this

end CFSG.LeanEval.Ore.LyR3

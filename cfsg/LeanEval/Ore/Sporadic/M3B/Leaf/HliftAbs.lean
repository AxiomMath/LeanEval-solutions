module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Abstract lifting lemma for `leaf_hlift`

If `z` is an involution of `H = ⟨S⟩`, `Q` is a subgroup of odd-order elements normalised by... (only used via
`s z s⁻¹ z ∈ Q`), `ρ` kills `Q`, and `s z s⁻¹ z ∈ Q` for all `s ∈ S`, then every `ρ y` equals `ρ c`
for some `c` commuting with `z`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

section
variable {G : Type*} [Group G]

/-- square root `w` of `q = s z s⁻¹ z` inverted by the involution `z`. -/
theorem exists_sqrt_inverted {z : G} (hz : z * z = 1) {Q : Subgroup G} {m : ℕ}
    (hodd : ∀ q ∈ Q, q ^ (2 * m + 1) = 1) {s q : G} (hq : s * z * s⁻¹ * z = q) (hqQ : q ∈ Q) :
    ∃ w ∈ Q, w * w = q ∧ z * w * z = w⁻¹ := by
  have hz' : z⁻¹ = z := inv_eq_of_mul_eq_one_left hz
  have hzqz : z * q * z = q⁻¹ := by
    rw [← hq]
    simp only [mul_inv_rev, hz', inv_inv]
    calc z * (s * z * s⁻¹ * z) * z = z * (s * z * s⁻¹) * (z * z) := by simp only [mul_assoc]
      _ = z * s * z * s⁻¹ := by rw [hz]; simp only [mul_assoc, mul_one]
      _ = _ := by simp only [mul_assoc]
  have key : ∀ k : ℕ, z * q ^ k * z = (q ^ k)⁻¹ := by
    intro k
    have h := map_pow (MulAut.conj z).toMonoidHom q k
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, hz'] at h
    rw [h, hzqz, inv_pow]
  refine ⟨q ^ (m + 1), Q.pow_mem hqQ _, ?_, ?_⟩
  · rw [← pow_add]
    have := hodd q hqQ
    calc q ^ (m + 1 + (m + 1)) = q ^ (2 * m + 1) * q := by rw [← pow_succ]; congr 1; omega
      _ = q := by rw [this, one_mul]
  · exact key (m + 1)

end

section
variable {G K : Type*} [Group G] [Group K]

/-- **Abstract lift lemma.** -/
theorem lift_to_centralizer {H : Subgroup G} {S : Set G} (hH : H = Subgroup.closure S)
    {z : G} (hzH : z ∈ H) (hz : z * z = 1) {Q : Subgroup G} (hQH : Q ≤ H) {m : ℕ}
    (hodd : ∀ q ∈ Q, q ^ (2 * m + 1) = 1) (ρ : H →* K)
    (hρ : ∀ q (hq : q ∈ H), q ∈ Q → ρ ⟨q, hq⟩ = 1)
    (hS : ∀ s ∈ S, s * z * s⁻¹ * z ∈ Q) (y : H) :
    ∃ c : H, c * (⟨z, hzH⟩ : H) = (⟨z, hzH⟩ : H) * c ∧ ρ c = ρ y := by
  set zH : H := ⟨z, hzH⟩
  let T : Subgroup K := (Subgroup.centralizer {zH}).map ρ
  have hS' : S ⊆ H := hH ▸ Subgroup.subset_closure
  have hgen : ∀ s ∈ S, ∃ hs : s ∈ H, ρ ⟨s, hs⟩ ∈ T := by
    intro s hs
    obtain ⟨w, hwQ, hw, hzw⟩ := exists_sqrt_inverted hz hodd (s := s) rfl (hS s hs)
    have hwH : w ∈ H := hQH hwQ
    have hwi : w⁻¹ ∈ H := H.inv_mem hwH
    refine ⟨hS' hs, ⟨w⁻¹ * s, H.mul_mem hwi (hS' hs)⟩, ?_, ?_⟩
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      apply Subtype.ext
      show w⁻¹ * s * z = z * (w⁻¹ * s)
      have hz' : z⁻¹ = z := inv_eq_of_mul_eq_one_left hz
      have h1 : s * z = (w * w) * z * s := by
        rw [hw]
        calc s * z = s * z * s⁻¹ * z * z * s := by
              simp only [mul_assoc, hz, mul_one, inv_mul_cancel_left, inv_mul_cancel]
          _ = _ := by simp only [mul_assoc]
      have h2 : z * w⁻¹ = w * z := by
        have : z * w⁻¹ * z = w := by
          rw [show z * w⁻¹ * z = (z * w * z)⁻¹ by simp [mul_assoc, hz'], hzw, inv_inv]
        calc z * w⁻¹ = z * w⁻¹ * z * z := by simp only [mul_assoc, hz, mul_one]
          _ = w * z := by rw [this]
      calc w⁻¹ * s * z = w⁻¹ * (w * w * z * s) := by rw [mul_assoc, h1]
        _ = w * z * s := by simp only [mul_assoc, inv_mul_cancel_left]
        _ = z * (w⁻¹ * s) := by rw [← mul_assoc, ← h2, mul_assoc]
    · rw [show (⟨w⁻¹ * s, _⟩ : H) = ⟨w⁻¹, hwi⟩ * ⟨s, hS' hs⟩ from rfl, map_mul]
      have := hρ w⁻¹ hwi (Q.inv_mem hwQ)
      rw [this, one_mul]
  have hcl : ∀ x ∈ Subgroup.closure S, ∃ hx : x ∈ H, ρ ⟨x, hx⟩ ∈ T := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hgen x hx
    | one => exact ⟨H.one_mem, by rw [show (⟨1, H.one_mem⟩ : H) = 1 from rfl, map_one]; exact T.one_mem⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨hx, hx'⟩ := ihx
      obtain ⟨hy, hy'⟩ := ihy
      exact ⟨H.mul_mem hx hy, by
        rw [show (⟨x * y, H.mul_mem hx hy⟩ : H) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
        exact T.mul_mem hx' hy'⟩
    | inv x _ ihx =>
      obtain ⟨hx, hx'⟩ := ihx
      exact ⟨H.inv_mem hx, by
        rw [show (⟨x⁻¹, H.inv_mem hx⟩ : H) = ⟨x, hx⟩⁻¹ from rfl, map_inv]
        exact T.inv_mem hx'⟩
  have hy : ρ y ∈ T := by
    obtain ⟨hx, h⟩ := hcl y.1 (hH ▸ y.2)
    exact h
  obtain ⟨c, hc, hcy⟩ := hy
  exact ⟨c, by simpa [Subgroup.mem_centralizer_singleton_iff, eq_comm] using hc, hcy⟩

end

end CFSG.LeanEval.Ore.M3B

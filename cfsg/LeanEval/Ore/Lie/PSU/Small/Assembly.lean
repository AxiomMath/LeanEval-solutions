module

public import LeanEval.Ore.Lie.PSU.RankGauss.LeviEG

/-!
# Abstract assembly for the small-`q` case of `PSU_n(q)`

Group-theoretic: if every element of `H` is `H`-conjugate to `x · lev l · z` (cell + block LDU) and
each `lev l` admits a regular `h` with `h⁻¹ · lev l` conjugate to `h⁻¹` (unitary GLFactor, S-P3),
then every element of `H` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.SU3

variable {G : Type*} [Group G]

/-- Regularity data for one Levi element `λ = lev l` (S-P3 + S-P2 in the concrete model). -/
structure LeviFactor (H R R' : Subgroup G) (lam : G) : Prop where
  exists_hk : ∃ h ∈ H, ∃ k ∈ H,
    (∀ x ∈ R, h⁻¹ * x * h ∈ R) ∧ (∀ z ∈ R, z * h = h * z → z = 1) ∧
    k * h⁻¹ * k⁻¹ = h⁻¹ * lam ∧
    (∀ x ∈ R', (h⁻¹ * lam)⁻¹ * x * (h⁻¹ * lam) ∈ R') ∧
    (∀ z ∈ R', z * (h⁻¹ * lam) = (h⁻¹ * lam) * z → z = 1)

theorem isCommIn_of_cell {L : Type*} (H R R' : Subgroup G) [Finite R] [Finite R']
    (hR : R ≤ H) (hR' : R' ≤ H) (lev : L → G)
    (hcell : ∀ g ∈ H, ∃ c ∈ H, ∃ x ∈ R, ∃ z ∈ R', ∃ l : L, c * g * c⁻¹ = x * lev l * z)
    (hlev : ∀ l, LeviFactor H R R' (lev l)) (g : G) (hg : g ∈ H) : IsCommIn H g := by
  obtain ⟨c, hc, x, hx, z, hz, l, hcg⟩ := hcell g hg
  obtain ⟨h, hh, k, hk, hN, hC, hkl, hN', hC'⟩ := (hlev l).exists_hk
  have c1 := conj_surj_abstract R h hN hC
  have c2 := conj_surj_abstract R' (h⁻¹ * lev l) hN' hC'
  have key := levi_eg H R R' hR hR' h (lev l) k hh hk hN hkl
    (fun y hy => by
      obtain ⟨A, hA, e⟩ := c1 y hy; exact ⟨A, hA, e⟩)
    (fun y hy => by
      obtain ⟨A, hA, e⟩ := c2 y hy; exact ⟨A, hA, e⟩) x hx z hz
  have : g = c⁻¹ * (x * lev l * z) * c := by rw [← hcg]; group
  rw [this]
  simpa using key.conj (H.inv_mem hc)

end CFSG.LeanEval.Ore.SU3

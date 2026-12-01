module

public import LeanEval.Ore.Sporadic.B3B.H5Core

/-!
# H5a: L3 — the `E1` transfer (a covered model element lifts to an element commuting with a `2B` involution)
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {G : Type*} [Group G] [Finite G]

/-- the `E1` data -/
structure E1Data (D : ConjData G) where
  zB : G
  zB_sq : zB ^ 2 = 1
  hE1 : ∀ g j : G, IsConj j zB → Commute g j → g ∈ commutatorSet G
  j0w : G
  j0_acts : D.Acts j0w j0
  j0_conj : IsConj j0w zB

namespace Setup

variable {D : ConjData G} (hD : Setup D)

include hD

theorem t_central {c : G} (hc : c ∈ D.Act) : c * D.t = D.t * c := by
  have := (hD.mem_C.1 hc)
  rw [Subgroup.mem_centralizer_iff] at this
  exact (this D.t (Set.mem_singleton _)).symm

theorem pow_of_ker {g : G} (hg : g ∈ D.Act) (h1 : D.psi g = 1) : ∃ k : ℤ, g = D.t ^ k := by
  have := (hD.ker g hg).1 h1
  obtain ⟨k, hk⟩ := this
  exact ⟨k, hk.symm⟩

theorem L3 (E : E1Data D) {g : G} (hg : g ∈ D.Act) (hcov : Covered (D.psi g)) : g ∈ commutatorSet G := by
  obtain ⟨m, hm⟩ := hcov
  obtain ⟨c, hc, hcm⟩ := hD.psi_surj m
  have hj0 : E.j0w ∈ D.Act := ⟨_, E.j0_acts⟩
  set j : G := c * E.j0w * c⁻¹ with hjdef
  have hj : j ∈ D.Act := D.Act.mul_mem (D.Act.mul_mem hc hj0) (D.Act.inv_mem hc)
  have hpj : D.psi j = m * j0 * m⁻¹ := by
    rw [hjdef, D.psi_conj hj0 hc, D.psi_eq E.j0_acts, hcm]
  obtain ⟨d, hd⟩ := isConj_iff.1 E.j0_conj
  have hjconj : IsConj j E.zB := isConj_iff.2 ⟨d * c⁻¹, by rw [hjdef, ← hd]; group⟩
  have hj0sq : E.j0w ^ 2 = 1 := by
    have h1 : E.zB ^ 2 = d * E.j0w ^ 2 * d⁻¹ := by
      rw [← hd, sq, sq]; group
    have h2 : d * E.j0w ^ 2 * d⁻¹ = 1 := by rw [← h1, E.zB_sq]
    have h3 : E.j0w ^ 2 = d⁻¹ * (d * E.j0w ^ 2 * d⁻¹) * d := by group
    rw [h3, h2]; group
  have hjsq : j ^ 2 = 1 := by
    have : j ^ 2 = c * E.j0w ^ 2 * c⁻¹ := by rw [hjdef, sq, sq]; group
    rw [this, hj0sq]; group
  have hcomm : D.psi (g * j * g⁻¹ * j⁻¹) = 1 := by
    rw [D.psi_mul (D.Act.mul_mem (D.Act.mul_mem hg hj) (D.Act.inv_mem hg)) (D.Act.inv_mem hj),
      D.psi_mul (D.Act.mul_mem hg hj) (D.Act.inv_mem hg), D.psi_mul hg hj, D.psi_inv hg, D.psi_inv hj,
      hpj]
    have e := hm.eq
    calc D.psi g * (m * j0 * m⁻¹) * (D.psi g)⁻¹ * (m * j0 * m⁻¹)⁻¹
        = ((m * j0 * m⁻¹) * D.psi g) * (D.psi g)⁻¹ * (m * j0 * m⁻¹)⁻¹ := by rw [e]
      _ = 1 := by group
  have hcommAct : g * j * g⁻¹ * j⁻¹ ∈ D.Act :=
    D.Act.mul_mem (D.Act.mul_mem (D.Act.mul_mem hg hj) (D.Act.inv_mem hg)) (D.Act.inv_mem hj)
  obtain ⟨k, hk⟩ := hD.pow_of_ker hcommAct hcomm
  -- `g j g⁻¹ = t^k j`
  have hgj : g * j * g⁻¹ = D.t ^ k * j := by
    have : g * j * g⁻¹ = (g * j * g⁻¹ * j⁻¹) * j := by group
    rw [this, hk]
  have htj : j * D.t = D.t * j := hD.t_central hj
  have hc' : D.t ^ k * j = j * D.t ^ k := (Commute.zpow_left (Commute.symm (htj : Commute j D.t)) k).eq
  have hsq : (D.t ^ k * j) ^ 2 = D.t ^ (2 * k) := by
    calc (D.t ^ k * j) ^ 2 = D.t ^ k * (j * D.t ^ k) * j := by rw [sq]; group
      _ = D.t ^ k * (D.t ^ k * j) * j := by rw [← hc']
      _ = D.t ^ (2 * k) * j ^ 2 := by rw [two_mul, zpow_add, sq]; group
      _ = D.t ^ (2 * k) := by rw [hjsq, mul_one]
  have h1 : D.t ^ (2 * k) = 1 := by
    rw [← hsq, ← hgj]
    have : (g * j * g⁻¹) ^ 2 = g * j ^ 2 * g⁻¹ := by rw [sq, sq]; group
    rw [this, hjsq]; group
  have h3 : (3 : ℤ) ∣ 2 * k := by
    have := orderOf_dvd_of_pow_eq_one (x := D.t) (n := 0)
    rw [← orderOf_dvd_iff_zpow_eq_one, D.orderOf_t] at h1
    exact_mod_cast h1
  have hk0 : D.t ^ k = 1 := by
    have : (3 : ℤ) ∣ k := by omega
    rw [← orderOf_dvd_iff_zpow_eq_one, D.orderOf_t]
    exact_mod_cast this
  have hcg : Commute g j := by
    show g * j = j * g
    have : g * j * g⁻¹ = j := by rw [hgj, hk0, one_mul]
    rw [mul_inv_eq_iff_eq_mul] at this
    exact this
  exact E.hE1 g j hjconj hcg

end Setup

end CFSG.LeanEval.Ore.B3B

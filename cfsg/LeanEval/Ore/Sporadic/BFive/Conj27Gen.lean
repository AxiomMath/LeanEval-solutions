module

public import LeanEval.Ore.Sporadic.BFive.Conj27Mod

/-!
# Order-27 elements, generic over the `3B` centraliser data

For `D : ConjData G` with `Setup D`, `S9Data D` and the facts `SFacts` about `S`:
all `s ∈ C_G(t)` with `s ^ 9 = t⁻¹` are conjugate (`conj_of_pow9_inv`).
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {G : Type*} [Group G] [Finite G] {D : ConjData G}

theorem pow_form {s : G} {X : Mod} (hs : D.Acts s X) (y : Heis frmA) (n : ℕ) :
    (s * D.φ y) ^ n = s ^ n * D.φ (Yn X n y) := by
  induction n with
  | zero => simp [Yn]
  | succ n ih =>
    have e := hs.inv (Yn X n y)
    rw [inv_inv] at e
    have h : D.φ (Yn X n y) * s = s * D.φ (iota X⁻¹ (Yn X n y)) := by
      calc D.φ (Yn X n y) * s = s * (s⁻¹ * D.φ (Yn X n y) * s) := by group
        _ = _ := by rw [e]
    calc (s * D.φ y) ^ (n + 1) = (s * D.φ y) ^ n * (s * D.φ y) := pow_succ _ _
      _ = s ^ n * (D.φ (Yn X n y) * s) * D.φ y := by rw [ih]; group
      _ = s ^ n * (s * D.φ (iota X⁻¹ (Yn X n y))) * D.φ y := by rw [h]
      _ = s ^ (n + 1) * D.φ (Yn X (n + 1) y) := by
        rw [Yn, map_mul, pow_succ]; group

/-- the canonical lift of `⟨u, A9⟩` -/
@[expose] def lift9 (S9 : S9Data D) (u : V) : G := S9.s9 * D.φ ⟨act A9⁻¹ u, 0⟩

theorem lam_cases (a : ZMod 3) (h : a ≠ 0) : a = 1 ∨ a = 2 := by revert a; decide

namespace Setup

variable (hD : Setup D)

include hD

theorem lift9_psi (S9 : S9Data D) (u : V) : lift9 S9 u ∈ D.Act ∧ D.psi (lift9 S9 u) = ⟨u, A9⟩ := by
  have hs9 : S9.s9 ∈ D.Act := ⟨_, S9.acts⟩
  refine ⟨D.Act.mul_mem hs9 (hD.phi_mem_Act _), ?_⟩
  rw [lift9, D.psi_mul hs9 (hD.phi_mem_Act _), D.psi_eq S9.acts, D.psi_phi, Mod.mul_def]
  apply Mod.ext'
  · simp only [zero_add]
    rw [← act_mul, mul_inv_cancel, act_one]
  · simp

theorem t_mem_Act : D.t ∈ D.Act := ⟨1, D.t_acts⟩

theorem pow_t_cube_nine (j : ℤ) : (D.t ^ j) ^ 9 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    show (9 : ℕ) = 3 * 3 by norm_num, pow_mul, D.t_cube, one_pow, one_zpow]

/-- `g ^ 9` for a lift of `⟨u, A9⟩` -/
theorem pow9_of_psi (S9 : S9Data D) {g : G} (hg : g ∈ D.Act) {u : V} (h : D.psi g = ⟨u, A9⟩) :
    g ^ 9 = D.t ^ ((2 * lam u ^ 2 : ZMod 3).val) := by
  obtain ⟨hm, hp⟩ := hD.lift9_psi S9 u
  obtain ⟨j, hj⟩ := hD.lift_unique hm hg (by rw [hp, h])
  have htj : Commute (lift9 S9 u) (D.t ^ j) := Commute.zpow_right (hD.t_central hm) j
  have h1 : (lift9 S9 u) ^ 9 = D.t ^ ((2 * lam u ^ 2 : ZMod 3).val) := by
    rw [lift9, pow_form S9.acts, S9.pow9, one_mul, Yn_A9, ConjData.phi_cen]
    have : toMat A9D *ᵥ act A9⁻¹ u = u := by
      rw [← act_A9, ← act_mul, mul_inv_cancel, act_one]
    rw [this]
  rw [hj, htj.mul_pow, h1, hD.pow_t_cube_nine, mul_one]

/-- conjugating the model image into the `A9` form -/
theorem exists_conj_psi {g : G} (hg : g ∈ D.Act) (d : S) :
    ∃ c ∈ D.Act, D.psi (c * g * c⁻¹) = ⟨act d (D.psi g).u, d * (D.psi g).A * d⁻¹⟩ := by
  obtain ⟨c, hc, hpc⟩ := hD.psi_surj (Mod.emb d)
  refine ⟨c, hc, ?_⟩
  rw [D.psi_conj hg hc, hpc]
  exact Mod.conj_emb d (D.psi g).u (D.psi g).A

/-- `lift9 u0` is moved to `lift9 u0 * t` by an element of `Q` -/
theorem cK_conj (S9 : S9Data D) :
    D.φ ⟨zK, 0⟩ * lift9 S9 u0 * (D.φ ⟨zK, 0⟩)⁻¹ = lift9 S9 u0 * D.t := by
  have e := S9.acts.inv (⟨zK, 0⟩ : Heis frmA)
  rw [inv_inv] at e
  have h : D.φ ⟨zK, 0⟩ * S9.s9 = S9.s9 * D.φ ⟨zK, 0⟩ := by
    have h1 : iota (⟨0, A9⟩ : Mod)⁻¹ (⟨zK, 0⟩ : Heis frmA) = ⟨zK, 0⟩ := by
      rw [iota_inv_A9]
      have : toMat A9iD *ᵥ zK = zK := by decide +kernel
      simp [this]
    rw [h1] at e
    calc D.φ ⟨zK, 0⟩ * S9.s9 = S9.s9 * (S9.s9⁻¹ * D.φ ⟨zK, 0⟩ * S9.s9) := by group
      _ = _ := by rw [e]
  have hc : (⟨act A9⁻¹ u0, 0⟩ : Heis frmA)⁻¹ * ⟨zK, 0⟩ * ⟨act A9⁻¹ u0, 0⟩ * (⟨zK, 0⟩ : Heis frmA)⁻¹ =
      Heis.cen 1 := by
    rw [act_A9inv]
    refine Heis.ext ?_ ?_
    · simp [Heis.mul_def, Heis.inv_def, Heis.cen]
    · simp only [Heis.mul_def, Heis.inv_def, Heis.cen, frmA_B]
      decide +kernel
  calc D.φ ⟨zK, 0⟩ * lift9 S9 u0 * (D.φ ⟨zK, 0⟩)⁻¹
      = (D.φ ⟨zK, 0⟩ * S9.s9) * D.φ ⟨act A9⁻¹ u0, 0⟩ * (D.φ ⟨zK, 0⟩)⁻¹ := by rw [lift9]; group
    _ = S9.s9 * D.φ ⟨act A9⁻¹ u0, 0⟩ * D.φ ((⟨act A9⁻¹ u0, 0⟩ : Heis frmA)⁻¹ * ⟨zK, 0⟩ *
          ⟨act A9⁻¹ u0, 0⟩ * (⟨zK, 0⟩ : Heis frmA)⁻¹) := by
        rw [h]; simp only [map_mul, map_inv]; group
    _ = lift9 S9 u0 * D.t := by
        have h1 : (1 : ZMod 3).val = 1 := rfl
        rw [hc, ConjData.phi_cen, h1, pow_one]; rfl

theorem isConj_lift9_mul (S9 : S9Data D) (m : ℕ) :
    IsConj (lift9 S9 u0) (lift9 S9 u0 * D.t ^ m) := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := isConj_iff.1 ih
    have hz : D.φ ⟨zK, 0⟩ ∈ D.Act := hD.phi_mem_Act _
    refine isConj_iff.2 ⟨D.φ ⟨zK, 0⟩ * c, ?_⟩
    have ht : D.φ ⟨zK, 0⟩ * D.t = D.t * D.φ ⟨zK, 0⟩ := hD.t_central hz
    calc D.φ ⟨zK, 0⟩ * c * lift9 S9 u0 * (D.φ ⟨zK, 0⟩ * c)⁻¹
        = D.φ ⟨zK, 0⟩ * (c * lift9 S9 u0 * c⁻¹) * (D.φ ⟨zK, 0⟩)⁻¹ := by group
      _ = D.φ ⟨zK, 0⟩ * (lift9 S9 u0 * D.t ^ m) * (D.φ ⟨zK, 0⟩)⁻¹ := by rw [hc]
      _ = (D.φ ⟨zK, 0⟩ * lift9 S9 u0 * (D.φ ⟨zK, 0⟩)⁻¹) *
            (D.φ ⟨zK, 0⟩ * D.t ^ m * (D.φ ⟨zK, 0⟩)⁻¹) := by group
      _ = lift9 S9 u0 * D.t ^ (m + 1) := by
        have h2 : D.φ ⟨zK, 0⟩ * D.t ^ m * (D.φ ⟨zK, 0⟩)⁻¹ = D.t ^ m :=
          mul_inv_eq_iff_eq_mul.2 (Commute.pow_right (show Commute (D.φ ⟨zK, 0⟩) D.t from ht) m).eq
        rw [cK_conj hD S9, h2, pow_succ', mul_assoc]

theorem isConj_lift9_of_psi (S9 : S9Data D) {g : G} (hg : g ∈ D.Act)
    (h : D.psi g = ⟨u0, A9⟩) : IsConj g (lift9 S9 u0) := by
  obtain ⟨hm, hp⟩ := hD.lift9_psi S9 u0
  obtain ⟨j, hj⟩ := hD.lift_unique hm hg (by rw [hp, h])
  rw [hj, D.t_zpow_eq j]
  exact (hD.isConj_lift9_mul S9 _).symm

/-- **all elements `s` of `C(t)` with `s ^ 9 = t⁻¹` are conjugate to `lift9 u0`** -/
theorem conj_to_lift9 (S9 : S9Data D) (SF : SFacts) {s : G} (hs : s ∈ D.Act)
    (h9 : s ^ 9 = D.t⁻¹) : IsConj s (lift9 S9 u0) := by
  have hX9 : (D.psi s) ^ 9 = 1 := by
    rw [← D.psi_pow hs, h9, D.psi_inv hD.t_mem_Act, D.psi_eq D.t_acts, inv_one]
  have hA9 : (D.psi s).A ^ 9 = 1 := by
    have := congrArg Mod.A hX9
    rwa [Mod_pow_A] at this
  have hA3 : (D.psi s).A ^ 3 ≠ 1 := by
    intro h3
    have hv : D.psi (s ^ 3) = ⟨((D.psi s) ^ 3).u, 1⟩ := by
      rw [D.psi_pow hs]
      exact Mod.ext' rfl ((Mod_pow_A _ 3).trans h3)
    have := hD.pow9_of_tr hs _ hv
    rw [h9] at this
    exact D.t_ne_one (inv_eq_one.1 this)
  obtain ⟨d, hd⟩ := SF.s1 (D.psi s).A hA9 hA3
  have hcen : ∀ c ∈ D.Act, c * D.t * c⁻¹ = D.t := fun c hc => by
    rw [hD.t_central hc]; group
  have hval : ∀ a : ZMod 3, (2 * a ^ 2).val = 0 ∨ (2 * a ^ 2).val = 2 := by decide
  rcases hd with hd | hd
  · obtain ⟨c, hc, hpc⟩ := hD.exists_conj_psi hs d
    rw [hd] at hpc
    have hcs : c * s * c⁻¹ ∈ D.Act := D.Act.mul_mem (D.Act.mul_mem hc hs) (D.Act.inv_mem hc)
    have hp9 := hD.pow9_of_psi S9 hcs hpc
    rw [conj_pow, h9, show c * D.t⁻¹ * c⁻¹ = (c * D.t * c⁻¹)⁻¹ by group, hcen c hc] at hp9
    have hl : lam (act d (D.psi s).u) ≠ 0 := by
      intro h0
      rw [h0] at hp9
      simp at hp9
      exact D.t_ne_one hp9
    obtain ⟨m, hm⟩ := exists_conj_u0 _ (lam_cases _ hl)
    obtain ⟨c2, hc2, hpc2⟩ := hD.psi_surj m
    have hg2 : c2 * (c * s * c⁻¹) * c2⁻¹ ∈ D.Act :=
      D.Act.mul_mem (D.Act.mul_mem hc2 hcs) (D.Act.inv_mem hc2)
    have hp2 : D.psi (c2 * (c * s * c⁻¹) * c2⁻¹) = ⟨u0, A9⟩ := by
      rw [D.psi_conj hcs hc2, hpc, hpc2, hm]
    have h1 := hD.isConj_lift9_of_psi S9 hg2 hp2
    have h2 : IsConj s (c2 * (c * s * c⁻¹) * c2⁻¹) :=
      isConj_iff.2 ⟨c2 * c, by group⟩
    exact h2.trans h1
  · exfalso
    have hsi : s⁻¹ ∈ D.Act := D.Act.inv_mem hs
    obtain ⟨c, hc, hpc⟩ := hD.exists_conj_psi hsi d
    have hA : d * (D.psi s⁻¹).A * d⁻¹ = A9 := by
      rw [D.psi_inv hs]
      show d * (D.psi s).A⁻¹ * d⁻¹ = A9
      rw [show d * (D.psi s).A⁻¹ * d⁻¹ = (d * (D.psi s).A * d⁻¹)⁻¹ by group, hd, inv_inv]
    rw [hA] at hpc
    have hcs : c * s⁻¹ * c⁻¹ ∈ D.Act := D.Act.mul_mem (D.Act.mul_mem hc hsi) (D.Act.inv_mem hc)
    have hp9 := hD.pow9_of_psi S9 hcs hpc
    rw [conj_pow, inv_pow, h9, inv_inv, hcen c hc] at hp9
    rcases hval (lam (act d (D.psi s⁻¹).u)) with h0 | h0
    · rw [h0] at hp9
      simp at hp9
      exact D.t_ne_one hp9
    · rw [h0] at hp9
      have : D.t * D.t = D.t * 1 := by rw [mul_one, ← pow_two]; exact hp9.symm
      exact D.t_ne_one (mul_left_cancel this)

end Setup

end CFSG.LeanEval.Ore.B3B

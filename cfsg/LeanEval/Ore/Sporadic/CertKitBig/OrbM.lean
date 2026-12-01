module

public import LeanEval.Ore.Sporadic.CertKitBig.Orb

/-!
# CertKitBig: orbit-reduced `hcls`, bitmask version

As `Orb.lean`, but the set of orbit-certified dead vertices of level `i` is a bitmask `MV i` (membership
`testBit`), and the forest property is the hypothesis `hV` (proved from a rank table by `hV_rank`), so that
no list membership is needed: for large point sets (`n = 306936`) lists are quadratic.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {X : Type}

/-- from a rank table: every certified vertex is either a representative (rank 0) or moved by a
generator to a certified vertex of smaller rank -/
theorem hV_rank {Gp : Subgroup (P n)} {g : P n} {i nY : ℕ} {act : ℕ → ℕ → ℕ}
    (hact : ∀ j < nY, ∃ σ ∈ Cset Gp g i, ∀ v < n, act j v = app σ v) (R : List ℕ) (MV : ℕ)
    (rk ptr jj : ℕ → ℕ) (hMV : ∀ v, MV.testBit v = true → v < n)
    (hstep : ∀ v < n, MV.testBit v = true → (rk v = 0 ∧ v ∈ R) ∨
      (0 < rk v ∧ jj v < nY ∧ MV.testBit (ptr v) = true ∧ rk (ptr v) < rk v ∧
        act (jj v) v = ptr v)) :
    ∀ v, MV.testBit v = true → Live Gp g i v → ∃ r0 ∈ R, Live Gp g i r0 := by
  have key : ∀ N v, rk v = N → MV.testBit v = true → Live Gp g i v → ∃ r0 ∈ R, Live Gp g i r0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro v hN hv hlive
      rcases hstep v (hMV v hv) hv with ⟨h0, hR⟩ | ⟨hpos, hj, hu, hlt, hact'⟩
      · exact ⟨v, hR, hlive⟩
      · obtain ⟨σ, hσ, hσv⟩ := hact (jj v) hj
        have hu' : Live Gp g i (ptr v) := by
          obtain ⟨z, hz, hzi⟩ := hlive
          refine ⟨σ * z, ?_, ?_⟩
          · rw [mem_Cset] at hz hσ ⊢
            obtain ⟨hzG, hzc, hzfix⟩ := hz
            obtain ⟨hσG, hσc, hσfix⟩ := hσ
            refine ⟨Gp.mul_mem hσG hzG, ?_, fun k hk => ?_⟩
            · rw [mul_assoc, hzc, ← mul_assoc, hσc, mul_assoc]
            · rw [app_mul, hzfix k hk, hσfix k hk]
          · rw [app_mul, hzi, ← hσv v (hMV v hv), hact']
        exact ih (rk (ptr v)) (by omega) (ptr v) rfl hu hu'
  exact fun v => key (rk v) v rfl

/-- one level of the bound with orbit-reduced dead candidates -/
theorem Cset_step_orbM {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m X} (S : Setup Gp g g c)
    (A : ℕ → List ℕ) (R : ℕ → List ℕ) (MV : ℕ → ℕ)
    (hV : ∀ i < m, ∀ v, (MV i).testBit v = true → Live Gp g i v → ∃ r0 ∈ R i, Live Gp g i r0)
    (hR : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ R i →
      c.condK i c.E.idC t = false ∨ c.sub (m - 1 - i) (i + 1) t = 0)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0 ∨ (MV i).testBit (c.E.dg t i) = true)
    {i : ℕ} (hi : i < m) :
    (Cset Gp g i).card ≤ (A i).length * (Cset Gp g (i + 1)).card := by
  classical
  have hmn := S.hmn
  have himg : (Cset Gp g i).image (fun y => app y i) ⊆ (A i).toFinset := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    have hlive : Live Gp g i (app y i) := ⟨y, hy, rfl⟩
    obtain ⟨t, htT, htd, hc, hs⟩ := cover_live S hi hlive
    rw [List.mem_toFinset]
    rcases hA i hi t htT with h | h | h | h
    · rw [htd] at h; exact h
    · rw [h] at hc; exact absurd hc (by simp)
    · exact absurd h hs
    · rw [htd] at h
      obtain ⟨r0, hr0, hl0⟩ := hV i hi _ h hlive
      obtain ⟨t', ht'T, ht'd, hc', hs'⟩ := cover_live S hi hl0
      rcases hR i hi t' ht'T (by rw [ht'd]; exact hr0) with h' | h'
      · rw [h'] at hc'; exact absurd hc' (by simp)
      · exact absurd h' hs'
  have hfib : ∀ a ∈ (Cset Gp g i).image (fun y => app y i),
      ((Cset Gp g i).filter fun y => app y i = a).card ≤ (Cset Gp g (i + 1)).card := by
    intro a ha
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 ha
    rw [mem_Cset] at hy0
    obtain ⟨hy0G, hy0c, hy0fix⟩ := hy0
    refine Finset.card_le_card_of_injOn (fun y => y0⁻¹ * y) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy
      obtain ⟨hy, hya⟩ := hy
      rw [mem_Cset] at hy
      obtain ⟨hyG, hyc, hyfix⟩ := hy
      simp only [Finset.mem_coe]
      rw [mem_Cset]
      refine ⟨Gp.mul_mem (Gp.inv_mem hy0G) hyG, ?_, ?_⟩
      · calc y0⁻¹ * y * g = y0⁻¹ * (y * g) := by rw [mul_assoc]
          _ = y0⁻¹ * (g * y) := by rw [hyc]
          _ = (y0⁻¹ * g) * y := by rw [mul_assoc]
          _ = (g * y0⁻¹) * y := by
              congr 1
              calc y0⁻¹ * g = y0⁻¹ * g * y0 * y0⁻¹ := by group
                _ = y0⁻¹ * (g * y0) * y0⁻¹ := by group
                _ = y0⁻¹ * (y0 * g) * y0⁻¹ := by rw [← hy0c]
                _ = g * y0⁻¹ := by group
          _ = g * (y0⁻¹ * y) := by rw [mul_assoc]
      · intro j hj
        rw [app_mul]
        rcases Nat.lt_or_ge j i with hlt | hge
        · rw [hyfix j hlt]
          have := app_inv_app y0 j
          rwa [hy0fix j hlt] at this
        · obtain rfl : j = i := by omega
          rw [hya]
          exact app_inv_app y0 j
    · intro y1 hy1 y2 hy2 h
      simpa using h
  calc (Cset Gp g i).card ≤ (Cset Gp g (i + 1)).card * ((Cset Gp g i).image (fun y => app y i)).card :=
        Finset.card_le_mul_card_image _ _ hfib
    _ ≤ (Cset Gp g (i + 1)).card * (A i).length := by
        apply Nat.mul_le_mul_left
        calc _ ≤ (A i).toFinset.card := Finset.card_le_card himg
          _ ≤ (A i).length := List.toFinset_card_le _
    _ = _ := mul_comm _ _

/-- Orbit-reduced centraliser bound with bitmask-encoded dead vertices. -/
theorem Cset_bound_orbM_aux {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m X} (S : Setup Gp g g c)
    (A : ℕ → List ℕ) (R : ℕ → List ℕ) (MV : ℕ → ℕ)
    (hV : ∀ i < m, ∀ v, (MV i).testBit v = true → Live Gp g i v → ∃ r0 ∈ R i, Live Gp g i r0)
    (hR : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ R i →
      c.condK i c.E.idC t = false ∨ c.sub (m - 1 - i) (i + 1) t = 0)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0 ∨ (MV i).testBit (c.E.dg t i) = true) :
    ∀ d i : ℕ, i + d = m → (Cset Gp g i).card ≤ Nprod A i d := by
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = m := by omega
    exact Cset_six S
  | succ d ih =>
    intro i hi
    have h1 := Cset_step_orbM S A R MV hV hR hA (i := i) (by omega)
    have h2 := ih (i + 1) (by omega)
    calc (Cset Gp g i).card ≤ (A i).length * (Cset Gp g (i + 1)).card := h1
      _ ≤ (A i).length * Nprod A (i + 1) d := Nat.mul_le_mul_left _ h2

/-- **Orbit-reduced centraliser bound.** -/
theorem cent_card_le_orbM {Gp : Subgroup (P n)} {τ : P n} (hτG : τ ∈ Gp) {c : Cfg n m X}
    (S : Setup Gp τ τ c) (A : ℕ → List ℕ) (R : ℕ → List ℕ) (MV : ℕ → ℕ)
    (hV : ∀ i < m, ∀ v, (MV i).testBit v = true → Live Gp τ i v → ∃ r0 ∈ R i, Live Gp τ i r0)
    (hR : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ R i →
      c.condK i c.E.idC t = false ∨ c.sub (m - 1 - i) (i + 1) t = 0)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0 ∨ (MV i).testBit (c.E.dg t i) = true) :
    Nat.card (Subgroup.centralizer ({(⟨τ, hτG⟩ : Gp)} : Set Gp)) ≤ Nprod A 0 m := by
  classical
  have hb : (Cset Gp τ 0).card ≤ Nprod A 0 m :=
    Cset_bound_orbM_aux S A R MV hV hR hA m 0 (by omega)
  refine le_trans ?_ hb
  let f : Subgroup.centralizer ({(⟨τ, hτG⟩ : Gp)} : Set Gp) → (Cset Gp τ 0 : Set (P n)) :=
    fun c => ⟨c.1.1, by
      rw [Finset.mem_coe, mem_Cset]
      refine ⟨c.1.2, ?_, fun j hj => absurd hj (by omega)⟩
      have := Subgroup.mem_centralizer_iff.1 c.2 ⟨τ, hτG⟩ (Set.mem_singleton _)
      exact (congrArg Subtype.val this).symm⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : a.1.1 = b.1.1 := congrArg (fun z : (Cset Gp τ 0 : Set (P n)) => z.1) hab
    exact Subtype.ext (Subtype.ext h1)
  have := Nat.card_le_card_of_injective f hinj
  simpa using this



end CFSG.LeanEval.Ore.CertKitBig

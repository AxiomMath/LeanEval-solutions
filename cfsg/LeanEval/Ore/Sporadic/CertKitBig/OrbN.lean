module

public import LeanEval.Ore.Sporadic.CertKitBig.Orb

/-!
# CertKitBig: two-level orbit bound with `¬ Live` dead representatives

`cent_card_le_orbN` is `cent_card_le_orb` for a chain whose levels `≥ 2` are trivial
(`|Cset Gp τ 2| ≤ 1`) and whose dead representatives are only required to be **not live**
(`hRn`), however that is proved (count invariants, determination, or the exhaustive search via
`not_live_of_search`).  The candidate cover `hA` only concerns candidates with `condK` true.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {X : Type}

/-- the old search condition on a representative implies it is not live -/
theorem not_live_of_search {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m X} (S : Setup Gp g g c)
    {i : ℕ} (hi : i < m) {r : ℕ}
    (h : ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i = r →
      c.condK i c.E.idC t = false ∨ c.sub (m - 1 - i) (i + 1) t = 0) :
    ¬ Live Gp g i r := by
  intro hl
  obtain ⟨t, ht, htd, hc, hs⟩ := cover_live S hi hl
  rcases h t ht htd with h' | h'
  · rw [h'] at hc; exact absurd hc (by simp)
  · exact absurd h' hs

/-- every fibre of `y ↦ y i` on `Cset i` injects into `Cset (i+1)` -/
theorem fiber_le {Gp : Subgroup (P n)} {g : P n} (i : ℕ) :
    ∀ a ∈ (Cset Gp g i).image (fun y => app y i),
      ((Cset Gp g i).filter fun y => app y i = a).card ≤ (Cset Gp g (i + 1)).card := by
  classical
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

/-- one level with a `Dead` predicate (a set of points known not to be live) -/
theorem Cset_step_orbN {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m X} (S : Setup Gp g g c)
    {i : ℕ} (hi : i < m) (A : List ℕ) (Dead : ℕ → Prop)
    (hdead : ∀ q, Dead q → ¬ Live Gp g i q)
    (hA : ∀ t ∈ c.Ts i c.E.idC, c.condK i c.E.idC t = true →
      c.E.dg t i ∈ A ∨ Dead (c.E.dg t i)) :
    (Cset Gp g i).card ≤ A.length * (Cset Gp g (i + 1)).card := by
  classical
  have himg : (Cset Gp g i).image (fun y => app y i) ⊆ A.toFinset := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    have hlive : Live Gp g i (app y i) := ⟨y, hy, rfl⟩
    obtain ⟨t, htT, htd, hc, -⟩ := cover_live S hi hlive
    rw [List.mem_toFinset]
    rcases hA t htT hc with h | h
    · rw [htd] at h; exact h
    · rw [htd] at h
      exact absurd hlive (hdead _ h)
  have hfib : ∀ a ∈ (Cset Gp g i).image (fun y => app y i),
      ((Cset Gp g i).filter fun y => app y i = a).card ≤ (Cset Gp g (i + 1)).card :=
    fiber_le i
  calc (Cset Gp g i).card ≤ (Cset Gp g (i + 1)).card * ((Cset Gp g i).image (fun y => app y i)).card :=
        Finset.card_le_mul_card_image _ _ hfib
    _ ≤ (Cset Gp g (i + 1)).card * A.length := by
        apply Nat.mul_le_mul_left
        calc _ ≤ A.toFinset.card := Finset.card_le_card himg
          _ ≤ A.length := List.toFinset_card_le _
    _ = _ := mul_comm _ _

/-- the orbit-forest closure: a forest whose vertices all reach a non-live representative -/
theorem dead_of_forest {Gp : Subgroup (P n)} {g : P n} {i nY : ℕ} {act : ℕ → ℕ → ℕ}
    (hact : ∀ j < nY, ∃ σ ∈ Cset Gp g i, ∀ v < n, act j v = app σ v) (R : List ℕ)
    (F : List (ℕ × ℕ × ℕ)) (hF : forestGo n nY act R F = true)
    (hRn : ∀ r ∈ R, ¬ Live Gp g i r) :
    ∀ q, q ∈ R ++ F.map (fun e => e.1) → ¬ Live Gp g i q := by
  intro q hq hl
  rcases List.mem_append.1 hq with h | h
  · exact hRn q h hl
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    obtain ⟨r0, hr0, hl0⟩ := forest_live hact R F R hF (fun r hr hl => ⟨r, hr, hl⟩) e he hl
    exact hRn r0 hr0 hl0

/-- **Two-level orbit bound.** -/
theorem cent_card_le_orbN {Gp : Subgroup (P n)} {τ : P n} (hτG : τ ∈ Gp) {c : Cfg n m X}
    (S : Setup Gp τ τ c) (hm : 2 ≤ m) (hC2 : (Cset Gp τ 2).card ≤ 1)
    (A : ℕ → List ℕ) (Dead : ℕ → ℕ → Prop)
    (hdead : ∀ i < 2, ∀ q, Dead i q → ¬ Live Gp τ i q)
    (hA : ∀ i < 2, ∀ t ∈ c.Ts i c.E.idC, c.condK i c.E.idC t = true →
      c.E.dg t i ∈ A i ∨ Dead i (c.E.dg t i)) :
    Nat.card (Subgroup.centralizer ({(⟨τ, hτG⟩ : Gp)} : Set Gp)) ≤ (A 0).length * (A 1).length := by
  classical
  have h0 := Cset_step_orbN S (i := 0) (by omega) (A 0) (Dead 0) (hdead 0 (by omega))
    (hA 0 (by omega))
  have h1 := Cset_step_orbN S (i := 1) (by omega) (A 1) (Dead 1) (hdead 1 (by omega))
    (hA 1 (by omega))
  have hb : (Cset Gp τ 0).card ≤ (A 0).length * (A 1).length := by
    calc (Cset Gp τ 0).card ≤ (A 0).length * (Cset Gp τ 1).card := h0
      _ ≤ (A 0).length * ((A 1).length * (Cset Gp τ 2).card) := Nat.mul_le_mul_left _ h1
      _ ≤ (A 0).length * ((A 1).length * 1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hC2)
      _ = _ := by rw [mul_one]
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

module

public import LeanEval.Ore.Sporadic.CertKitBig.Assembly
public import LeanEval.Ore.Sporadic.CertKitBig.SplitW

/-!
# CertKitBig: orbit-reduced `hcls`

`hcls` asks, for every level-`i` candidate `t` of the root, that `dg t i ∈ A i`, or `condK` fails, or
`sub = 0`.  If `y ∈ Cset Gp g i` (commuting with `g`, fixing the first `i` base points) then it maps
dead candidates to dead candidates, so only one representative per `⟨Cset⟩`-orbit of dead points needs
the (expensive) search.  The orbits are certified by a forest `F`: entries `(v, u, j)` with
`act j v = u`, where `act j` is a known element of `Cset Gp g i` and `u` is a representative or the
vertex of an earlier entry.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {X : Type}

/-- `q` is the image of the `i`-th base point under an element of `Cset Gp g i`. -/
@[expose] def Live (Gp : Subgroup (P n)) (g : P n) (i q : ℕ) : Prop :=
  ∃ y ∈ Cset Gp g i, app y i = q

/-- A live candidate has a candidate `t` with `condK` true and `sub ≠ 0`. -/
theorem cover_live {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m X} (S : Setup Gp g g c)
    {i : ℕ} (hi : i < m) {q : ℕ} (hq : Live Gp g i q) :
    ∃ t ∈ c.Ts i c.E.idC, c.E.dg t i = q ∧ c.condK i c.E.idC t = true ∧
      c.sub (m - 1 - i) (i + 1) t ≠ 0 := by
  classical
  have hmn := S.hmn
  obtain ⟨y, hy, rfl⟩ := hq
  rw [mem_Cset] at hy
  obtain ⟨hyG, hyc, hyfix⟩ := hy
  obtain ⟨τ, hτG, t, hτT, hτpr, hτfix, hτi'⟩ := S.cover i hi 1 Gp.one_mem c.E.idC c.E.idC_pr y hyG
    (by simpa using hyc) (fun j hj => by rw [hyfix j hj, app_one])
  have hτi : app τ i = app y i := by simpa using hτi'
  have hgood := good_of_comm S hyG hyc
  have hdig : ∀ j ≤ i, c.E.dg t j = app y j := by
    intro j hj
    rw [c.E.dg_pr hτpr (by omega)]
    rcases Nat.lt_or_ge j i with hlt | hge
    · rw [hτfix j hlt, hyfix j hlt]
    · obtain rfl : j = i := by omega
      exact hτi
  refine ⟨t, hτT, hdig i le_rfl, ?_, ?_⟩
  · exact condK_of_good S hi (hgood.1 i hi).1 (hgood.1 i hi).2 (x := c.E.idC) (t := t)
      (fun j hj => by
        rw [hdig j hj, c.E.dg_pr c.E.idC_pr (app_lt y (by omega)), app_one])
  · intro h
    have h1 := sub_sound S (m - 1 - i) (i + 1) (by omega) τ t hτpr hτG
    rw [h] at h1
    have : y ∈ Yc c.E m c.FXs c.lab Gp g g (i + 1) t := by
      rw [mem_Yc]
      exact ⟨hyG, hyc, fun j hj => hdig j (by omega)⟩
    have h2 := Finset.card_pos.2 ⟨y, this⟩
    omega

/-- The forest check: entry `(v, u, j)` needs `v < n`, `j < nY`, `u` among the earlier vertices or
representatives, and `act j v = u`. -/
@[expose] def forestGo (n nY : ℕ) (act : ℕ → ℕ → ℕ) : List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | rch, (v, u, j) :: F =>
    decide (v < n) && decide (j < nY) && decide (u ∈ rch) && (act j v == u) &&
      forestGo n nY act (v :: rch) F

/-- Soundness of the forest check: live vertices of the orbit forest are reached from the live roots `R`. -/
theorem forest_live {Gp : Subgroup (P n)} {g : P n} {i nY : ℕ} {act : ℕ → ℕ → ℕ}
    (hact : ∀ j < nY, ∃ σ ∈ Cset Gp g i, ∀ v < n, act j v = app σ v) (R : List ℕ) :
    ∀ (F : List (ℕ × ℕ × ℕ)) (rch : List ℕ), forestGo n nY act rch F = true →
      (∀ r ∈ rch, Live Gp g i r → ∃ r0 ∈ R, Live Gp g i r0) →
      ∀ e ∈ F, Live Gp g i e.1 → ∃ r0 ∈ R, Live Gp g i r0 := by
  intro F
  induction F with
  | nil => intro rch _ _ e he; simp at he
  | cons a F ih =>
    obtain ⟨v, u, j⟩ := a
    intro rch hgo hinv e he hlive
    simp only [forestGo, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hgo
    obtain ⟨⟨⟨⟨hv, hj⟩, hu⟩, hact'⟩, hrest⟩ := hgo
    obtain ⟨σ, hσ, hσv⟩ := hact j hj
    have hstep : Live Gp g i v → ∃ r0 ∈ R, Live Gp g i r0 := by
      intro hvl
      obtain ⟨z, hz, hzi⟩ := hvl
      have hu' : Live Gp g i u := by
        refine ⟨σ * z, ?_, ?_⟩
        · rw [mem_Cset] at hz hσ ⊢
          obtain ⟨hzG, hzc, hzfix⟩ := hz
          obtain ⟨hσG, hσc, hσfix⟩ := hσ
          refine ⟨Gp.mul_mem hσG hzG, ?_, fun k hk => ?_⟩
          · rw [mul_assoc, hzc, ← mul_assoc, hσc, mul_assoc]
          · rw [app_mul, hzfix k hk, hσfix k hk]
        · rw [app_mul, hzi, ← hσv v hv, hact']
      exact hinv u hu hu'
    rw [List.mem_cons] at he
    have hinv' : ∀ r ∈ v :: rch, Live Gp g i r → ∃ r0 ∈ R, Live Gp g i r0 := by
      intro r hr hl
      rw [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hstep hl
      · exact hinv r hr hl
    rcases he with rfl | he
    · exact hstep hlive
    · exact ih (v :: rch) hrest hinv' e he hlive

/-- one level of the bound with orbit-reduced dead candidates -/
theorem Cset_step_orb {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m X} (S : Setup Gp g g c)
    (A : ℕ → List ℕ) (R : ℕ → List ℕ) (F : ℕ → List (ℕ × ℕ × ℕ)) (nY : ℕ → ℕ)
    (act : ℕ → ℕ → ℕ → ℕ)
    (hact : ∀ i < m, ∀ j < nY i, ∃ σ ∈ Cset Gp g i, ∀ v < n, act i j v = app σ v)
    (hF : ∀ i < m, forestGo n (nY i) (act i) (R i) (F i) = true)
    (hR : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ R i →
      c.condK i c.E.idC t = false ∨ c.sub (m - 1 - i) (i + 1) t = 0)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0 ∨ c.E.dg t i ∈ R i ++ (F i).map (fun e => e.1))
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
      rcases List.mem_append.1 h with hR' | h
      · rcases hR i hi t htT (by rw [htd]; exact hR') with h' | h'
        · rw [h'] at hc; exact absurd hc (by simp)
        · exact absurd h' hs
      obtain ⟨e, he, hev⟩ := List.mem_map.1 h
      have hfo := forest_live (hact i hi) (R i) (F i) (R i) (hF i hi)
        (fun r hr hl => ⟨r, hr, hl⟩) e he (by rw [hev]; exact hlive)
      obtain ⟨r0, hr0, hl0⟩ := hfo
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

/-- Centraliser bound with orbit-reduced branch pruning (forest-certified dead orbits). -/
theorem Cset_bound_orb_aux {Gp : Subgroup (P n)} {g : P n} {c : Cfg n m X} (S : Setup Gp g g c)
    (A : ℕ → List ℕ) (R : ℕ → List ℕ) (F : ℕ → List (ℕ × ℕ × ℕ)) (nY : ℕ → ℕ)
    (act : ℕ → ℕ → ℕ → ℕ)
    (hact : ∀ i < m, ∀ j < nY i, ∃ σ ∈ Cset Gp g i, ∀ v < n, act i j v = app σ v)
    (hF : ∀ i < m, forestGo n (nY i) (act i) (R i) (F i) = true)
    (hR : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ R i →
      c.condK i c.E.idC t = false ∨ c.sub (m - 1 - i) (i + 1) t = 0)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0 ∨ c.E.dg t i ∈ R i ++ (F i).map (fun e => e.1)) :
    ∀ d i : ℕ, i + d = m → (Cset Gp g i).card ≤ Nprod A i d := by
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = m := by omega
    exact Cset_six S
  | succ d ih =>
    intro i hi
    have h1 := Cset_step_orb S A R F nY act hact hF hR hA (i := i) (by omega)
    have h2 := ih (i + 1) (by omega)
    calc (Cset Gp g i).card ≤ (A i).length * (Cset Gp g (i + 1)).card := h1
      _ ≤ (A i).length * Nprod A (i + 1) d := Nat.mul_le_mul_left _ h2

/-- **Orbit-reduced centraliser bound.** -/
theorem cent_card_le_orb {Gp : Subgroup (P n)} {τ : P n} (hτG : τ ∈ Gp) {c : Cfg n m X}
    (S : Setup Gp τ τ c) (A : ℕ → List ℕ) (R : ℕ → List ℕ) (F : ℕ → List (ℕ × ℕ × ℕ))
    (nY : ℕ → ℕ) (act : ℕ → ℕ → ℕ → ℕ)
    (hact : ∀ i < m, ∀ j < nY i, ∃ σ ∈ Cset Gp τ i, ∀ v < n, act i j v = app σ v)
    (hF : ∀ i < m, forestGo n (nY i) (act i) (R i) (F i) = true)
    (hR : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ R i →
      c.condK i c.E.idC t = false ∨ c.sub (m - 1 - i) (i + 1) t = 0)
    (hA : ∀ i < m, ∀ t ∈ c.Ts i c.E.idC, c.E.dg t i ∈ A i ∨ c.condK i c.E.idC t = false ∨
      c.sub (m - 1 - i) (i + 1) t = 0 ∨ c.E.dg t i ∈ R i ++ (F i).map (fun e => e.1)) :
    Nat.card (Subgroup.centralizer ({(⟨τ, hτG⟩ : Gp)} : Set Gp)) ≤ Nprod A 0 m := by
  classical
  have hb : (Cset Gp τ 0).card ≤ Nprod A 0 m :=
    Cset_bound_orb_aux S A R F nY act hact hF hR hA m 0 (by omega)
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


/-- `sub (r+1) i x = 0` from a weighted window cover of the candidates of `x`. -/
theorem Cfg.sub_zero_of_cover (c : Cfg n m X) (r i : ℕ) (x : X) (cs : List (ℕ × ℕ))
    (hcov : coverOK cs (c.Ts i x).length = true)
    (h : ∀ p ∈ cs, (((c.Ts i x).drop p.1).take p.2).all (fun t => c.subT r i x t == 0) = true) :
    c.sub (r + 1) i x = 0 := by
  have h0 := List.all_eq_true.1 (all_of_cover _ _ cs hcov h)
  show ((c.Ts i x).map fun t => if c.condK i x t then c.sub r (i + 1) (c.E.mc x t) else 0).sum = 0
  rw [List.sum_eq_zero_iff]
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  simpa [Cfg.subT] using h0 t ht


/-- `subT (r+1) i x t = 0` from a weighted window cover of the candidates below `t`. -/
theorem Cfg.subT_zero_of_cover (c : Cfg n m X) (r i : ℕ) (x t : X) (cs : List (ℕ × ℕ))
    (hcov : coverOK cs (c.Ts (i + 1) (c.E.mc x t)).length = true)
    (h : ∀ p ∈ cs, (((c.Ts (i + 1) (c.E.mc x t)).drop p.1).take p.2).all
      (fun t' => c.subT r (i + 1) (c.E.mc x t) t' == 0) = true) :
    c.subT (r + 1) i x t = 0 := by
  unfold Cfg.subT
  split_ifs
  · exact Cfg.sub_zero_of_cover c r (i + 1) (c.E.mc x t) cs hcov h
  · rfl

/-- a single forced candidate below `t` -/
theorem Cfg.subT_zero_single (c : Cfg n m X) (r i : ℕ) (x t t' : X)
    (hTs : c.Ts (i + 1) (c.E.mc x t) = [t']) (h : c.subT r (i + 1) (c.E.mc x t) t' = 0) :
    c.subT (r + 1) i x t = 0 := by
  unfold Cfg.subT
  split_ifs
  · show ((c.Ts (i + 1) (c.E.mc x t)).map fun t'' =>
      if c.condK (i + 1) (c.E.mc x t) t'' then c.sub r (i + 1 + 1) (c.E.mc (c.E.mc x t) t'') else 0).sum = 0
    rw [hTs]
    simpa [Cfg.subT] using h
  · rfl


/-- no candidate below `t` -/
theorem Cfg.subT_zero_nil (c : Cfg n m X) (r i : ℕ) (x t : X)
    (hTs : c.Ts (i + 1) (c.E.mc x t) = []) : c.subT (r + 1) i x t = 0 := by
  unfold Cfg.subT
  split_ifs
  · show ((c.Ts (i + 1) (c.E.mc x t)).map fun t'' =>
      if c.condK (i + 1) (c.E.mc x t) t'' then c.sub r (i + 1 + 1) (c.E.mc (c.E.mc x t) t'') else 0).sum = 0
    rw [hTs]
    rfl
  · rfl

end CFSG.LeanEval.Ore.CertKitBig

module

public import LeanEval.Ore.Sporadic.Co3.Setup
public import LeanEval.Ore.Sporadic.Co3.ClassWords

/-!
# Co3: per-class glue

For a class given by two words `WA WB` (the representative is `⁅ev WA, ev WB⁆`), the closed Boolean
`classOK` certifies a bound on the centraliser order, and `noconjOK` certifies that two
representatives are not conjugate.
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open CFSG.Certificates CFSG.Sporadic.Schreier.Co3 CFSG.LeanEval.Ore.Sporadic

/-- Fixed point sets of powers: entries `(e, points of g^e, points of g'^e)`. -/
@[expose] noncomputable def fxOK (cg cg2 : ℕ) (FXl : List (ℕ × List ℕ × List ℕ)) : Bool :=
  FXl.all fun t =>
    decide t.2.1.Nodup && t.2.1.all (· < 276) && decide t.2.2.Nodup && t.2.2.all (· < 276) &&
    (List.range 276).all fun y =>
      (decide (y ∈ t.2.1) == (dg (pwN cg t.1) y == y)) &&
      (decide (y ∈ t.2.2) == (dg (pwN cg2 t.1) y == y))

@[expose] def FXof (FXl : List (ℕ × List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  FXl.map fun t => (t.2.1, t.2.2)

theorem fx_spec {g g2 : P} {cg cg2 : ℕ} (h : PR cg g) (h2 : PR cg2 g2)
    {FXl : List (ℕ × List ℕ × List ℕ)} (hok : fxOK cg cg2 FXl = true) :
    ∀ fp ∈ FXof FXl, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 276) ∧
      (∀ y ∈ fp.2, y < 276) ∧ (∀ y < 276, (y ∈ fp.1 ↔ app (g ^ e) y = y)) ∧
      (∀ y < 276, (y ∈ fp.2 ↔ app (g2 ^ e) y = y)) := by
  intro fp hfp
  simp only [FXof, List.mem_map] at hfp
  obtain ⟨t, ht, rfl⟩ := hfp
  unfold fxOK at hok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hn1, hl1⟩, hn2⟩, hl2⟩, hy⟩ := hok t ht
  refine ⟨t.1, hn1, hn2, fun y hy => by simpa using hl1 y hy, fun y hy => by simpa using hl2 y hy,
    fun y hy' => ?_, fun y hy' => ?_⟩
  · have := (hy y hy').1
    rw [dg_pr (pwN_pr h t.1) hy'] at this
    have h3 : (decide (y ∈ t.2.1) = true) ↔ ((app (g ^ t.1) y == y) = true) := by rw [this]
    simpa [decide_eq_true_eq, beq_iff_eq] using h3
  · have := (hy y hy').2
    rw [dg_pr (pwN_pr h2 t.1) hy'] at this
    have h3 : (decide (y ∈ t.2.2) = true) ↔ ((app (g2 ^ t.1) y == y) = true) := by rw [this]
    simpa [decide_eq_true_eq, beq_iff_eq] using h3

/-- The configuration for a pair of representatives. -/
@[expose] noncomputable def cfgOf (cg cg2 ord : ℕ) (FXl : List (ℕ × List ℕ × List ℕ)) : Cfg :=
  cfg (pwl2 cg cg2 (ord - 1)) (FXof FXl) cg cg2

theorem setup_of {g g2 : P} {cg cg2 : ℕ} (h : PR cg g) (h2 : PR cg2 g2) (ord : ℕ)
    {FXl : List (ℕ × List ℕ × List ℕ)} (hok : fxOK cg cg2 FXl = true) :
    Setup co3P g g2 (cfgOf cg cg2 ord FXl) :=
  setup_co3 g g2 _ _ cg cg2 (fun pr hpr => (pwl2_pr h h2 (ord - 1)).2 pr hpr) (fx_spec h h2 hok)
    h h2

/-! ### Centralisers -/

@[expose] noncomputable def classOK (WA WB : List ℕ) (ord : ℕ)
    (FXl : List (ℕ × List ℕ × List ℕ)) (A : List (List ℕ)) (bound : ℕ) : Bool :=
  let cg := repC WA WB
  let c := cfgOf cg cg ord FXl
  fxOK cg cg FXl &&
  ((List.range 7).all fun i => (c.Ts i).all fun p =>
      (A.getD i []).contains (dg p.1 i) || !(c.condK i p.1 p.2) ||
        (c.sub (6 - i) (i + 1) p.1 p.2 == 0)) &&
  decide ((A.getD 0 []).length * ((A.getD 1 []).length * ((A.getD 2 []).length *
    ((A.getD 3 []).length * ((A.getD 4 []).length * ((A.getD 5 []).length *
      (A.getD 6 []).length))))) ≤ bound)

theorem card_cent_le_Cset (g : P) (hg : g ∈ co3P) :
    Nat.card (Subgroup.centralizer ({(⟨g, hg⟩ : co3P)} : Set co3P)) ≤ (Cset co3P g 0).card := by
  classical
  have hmem : ∀ h : Subgroup.centralizer ({(⟨g, hg⟩ : co3P)} : Set co3P),
      (h.1.1 : P) ∈ Cset co3P g 0 := by
    intro h
    rw [mem_Cset]
    refine ⟨h.1.2, ?_, fun j hj => absurd hj (by omega)⟩
    have := Subgroup.mem_centralizer_iff.1 h.2 ⟨g, hg⟩ rfl
    have h2 := congrArg Subtype.val this
    exact h2.symm
  let f : Subgroup.centralizer ({(⟨g, hg⟩ : co3P)} : Set co3P) → ↥(Cset co3P g 0) :=
    fun h => ⟨h.1.1, hmem h⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext this)
  calc Nat.card (Subgroup.centralizer ({(⟨g, hg⟩ : co3P)} : Set co3P))
      ≤ Nat.card ↥(Cset co3P g 0) := Nat.card_le_card_of_injective f hinj
    _ = (Cset co3P g 0).card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem cent_le_of_classOK {WA WB : List ℕ} {ord : ℕ} {FXl : List (ℕ × List ℕ × List ℕ)}
    {A : List (List ℕ)} {bound : ℕ} (h : classOK WA WB ord FXl A bound = true) :
    Nat.card (Subgroup.centralizer ({(⟨repP WA WB, repP_mem WA WB⟩ : co3P)} : Set co3P)) ≤
      bound := by
  unfold classOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hfx, hA⟩, hb⟩ := h
  have S := setup_of (repC_pr WA WB) (repC_pr WA WB) ord hfx
  have hcb := Cset_bound S (fun i => A.getD i []) (by
    intro i hi p hp
    have := hA i hi p hp
    rcases this with (h1 | h1) | h1
    · left; simpa using h1
    · right; left; simpa using h1
    · right; right; exact h1)
  exact (card_cent_le_Cset _ (repP_mem WA WB)).trans (hcb.trans hb)

/-! ### Non-conjugacy -/

@[expose] noncomputable def noconjOK (WA WB WA2 WB2 : List ℕ) (ord : ℕ)
    (FXl : List (ℕ × List ℕ × List ℕ)) : Bool :=
  fxOK (repC WA WB) (repC WA2 WB2) FXl &&
  ((cfgOf (repC WA WB) (repC WA2 WB2) ord FXl).sub 7 0 idC idC == 0)

theorem not_conj_of_noconjOK {WA WB WA2 WB2 : List ℕ} {ord : ℕ}
    {FXl : List (ℕ × List ℕ × List ℕ)} (h : noconjOK WA WB WA2 WB2 ord FXl = true) :
    ¬ IsConj (⟨repP WA WB, repP_mem WA WB⟩ : co3P) ⟨repP WA2 WB2, repP_mem WA2 WB2⟩ := by
  unfold noconjOK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hfx, h0⟩ := h
  have S := setup_of (repC_pr WA WB) (repC_pr WA2 WB2) ord hfx
  have := no_transporter S h0
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  apply this
  refine ⟨(c : P), c.2, ?_⟩
  have h2 := congrArg Subtype.val hc
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h2
  rw [← h2]
  group

end CFSG.LeanEval.Ore.Co3S

module

public import LeanEval.Ore.Lie.G2.Three.Search
public import Mathlib.Tactic.IntervalCases

/-!
# Base-image decomposition of a permutation group from transversal lists

If `T i ⊆ Gp` (`i < 3`) are finsets of group elements fixing the first `i` base points, with
pairwise distinct images of the point `i`, containing `1`, and `∏ |T i| ≥ |Gp|`, then every element
of `Gp` is a product `a * b * c` with `a ∈ T 0`, `b ∈ T 1`, `c ∈ T 2`.
-/

public section

namespace CFSG.LeanEval.Ore.G2S

open Equiv

variable {Gp : Subgroup P702} {T : ℕ → Finset P702}

/-- Transversal data for the permutation group `Gp ≤ Sym(702)`: the sets `T i` (`i < 3`) lie in `Gp`, fix the earlier points, act injectively on point `i`, and contain `1`. -/
structure TData (Gp : Subgroup P702) (T : ℕ → Finset P702) : Prop where
  mem : ∀ i < 3, ∀ t ∈ T i, t ∈ Gp
  fix : ∀ i < 3, ∀ t ∈ T i, ∀ j < i, app t j = j
  inj : ∀ i < 3, ∀ t ∈ T i, ∀ s ∈ T i, app t i = app s i → t = s
  one : ∀ i < 3, (1 : P702) ∈ T i
  card : Nat.card Gp ≤ (T 0).card * ((T 1).card * (T 2).card)

set_option maxRecDepth 100000 in
theorem TData.decomp [Finite Gp] (D : TData Gp T) :
    ∀ x ∈ Gp, ∃ a ∈ T 0, ∃ b ∈ T 1, ∃ c ∈ T 2, x = a * (b * c) := by
  classical
  intro x hx
  let f : P702 × P702 × P702 → P702 := fun p => p.1 * (p.2.1 * p.2.2)
  let S : Finset (P702 × P702 × P702) := T 0 ×ˢ (T 1 ×ˢ T 2)
  have hinj : ∀ p ∈ S, ∀ q ∈ S, f p = f q → p = q := by
    rintro ⟨a, b, c⟩ h1 ⟨a', b', c'⟩ h2 h
    simp only [S, Finset.mem_product] at h1 h2
    obtain ⟨ha, hb, hc⟩ := h1
    obtain ⟨ha', hb', hc'⟩ := h2
    simp only [f] at h
    have e0 := congrArg (fun z => app z 0) h
    simp only [app_mul] at e0
    rw [D.fix 2 (by omega) c hc 0 (by omega), D.fix 1 (by omega) b hb 0 (by omega),
      D.fix 2 (by omega) c' hc' 0 (by omega), D.fix 1 (by omega) b' hb' 0 (by omega)] at e0
    have hab : a = a' := D.inj 0 (by omega) a ha a' ha' e0
    subst hab
    have h' : b * c = b' * c' := mul_left_cancel h
    have e1 := congrArg (fun z => app z 1) h'
    simp only [app_mul] at e1
    rw [D.fix 2 (by omega) c hc 1 (by omega), D.fix 2 (by omega) c' hc' 1 (by omega)] at e1
    have hbb : b = b' := D.inj 1 (by omega) b hb b' hb' e1
    subst hbb
    have : c = c' := mul_left_cancel h'
    subst this
    rfl
  have hcardS : S.card = (T 0).card * ((T 1).card * (T 2).card) := by
    simp [S, Finset.card_product]
  let GF : Finset P702 := (Gp : Set P702).toFinset
  have hGF : GF.card = Nat.card Gp := by
    simp only [GF]
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
    rfl
  have hmem : ∀ p ∈ S, f p ∈ GF := by
    rintro ⟨a, b, c⟩ hs
    simp only [S, Finset.mem_product] at hs
    simp only [GF, Set.mem_toFinset, SetLike.mem_coe, f]
    exact Gp.mul_mem (D.mem 0 (by omega) a hs.1)
      (Gp.mul_mem (D.mem 1 (by omega) b hs.2.1) (D.mem 2 (by omega) c hs.2.2))
  have hx' : x ∈ GF := by simpa [GF] using hx
  have hle : GF.card ≤ S.card := by rw [hGF, hcardS]; exact D.card
  have key := Finset.surj_on_of_inj_on_of_card_le (s := S) (t := GF) (fun p _ => f p)
    (fun p hp => hmem p hp) (fun p q hp hq h => hinj p hp q hq h) hle
  obtain ⟨⟨a, b, c⟩, hs, hxe⟩ := key x hx'
  simp only [S, Finset.mem_product] at hs
  exact ⟨a, hs.1, b, hs.2.1, c, hs.2.2, hxe⟩

/-- Cover: elements fixing the first `i` base points are matched by a transversal element. -/
theorem TData.cover [Finite Gp] (D : TData Gp T) :
    ∀ i < 3, ∀ x ∈ Gp, (∀ j < i, app x j = j) →
      ∃ τ ∈ T i, (∀ j < i, app τ j = j) ∧ app τ i = app x i := by
  intro i hi x hx hfix
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := D.decomp x hx
  have e0 : app (a * (b * c)) 0 = app a 0 := by
    simp only [app_mul]
    rw [D.fix 2 (by omega) c hc 0 (by omega), D.fix 1 (by omega) b hb 0 (by omega)]
  have e1 : app (a * (b * c)) 1 = app a (app b 1) := by
    simp only [app_mul]
    rw [D.fix 2 (by omega) c hc 1 (by omega)]
  have e2 : app (a * (b * c)) 2 = app a (app b (app c 2)) := by simp only [app_mul]
  interval_cases i
  · exact ⟨a, ha, fun j hj => absurd hj (by omega), by rw [e0]⟩
  · have h0 : a = 1 := by
      apply D.inj 0 (by omega) a ha 1 (D.one 0 (by omega))
      rw [← e0, hfix 0 (by omega), app_one]
    subst h0
    refine ⟨b, hb, fun j hj => D.fix 1 (by omega) b hb j hj, ?_⟩
    rw [e1, app_one]
  · have h0 : a = 1 := by
      apply D.inj 0 (by omega) a ha 1 (D.one 0 (by omega))
      rw [← e0, hfix 0 (by omega), app_one]
    subst h0
    have h1 : b = 1 := by
      apply D.inj 1 (by omega) b hb 1 (D.one 1 (by omega))
      have := hfix 1 (by omega)
      rw [e1, app_one] at this
      rw [this, app_one]
    subst h1
    refine ⟨c, hc, fun j hj => D.fix 2 (by omega) c hc j hj, ?_⟩
    rw [e2]; simp [app_one]

theorem TData.base [Finite Gp] (D : TData Gp T) :
    ∀ x ∈ Gp, (∀ j < 3, app x j = j) → x = 1 := by
  intro x hx hfix
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := D.decomp x hx
  have e0 : app (a * (b * c)) 0 = app a 0 := by
    simp only [app_mul]
    rw [D.fix 2 (by omega) c hc 0 (by omega), D.fix 1 (by omega) b hb 0 (by omega)]
  have e1 : app (a * (b * c)) 1 = app a (app b 1) := by
    simp only [app_mul]
    rw [D.fix 2 (by omega) c hc 1 (by omega)]
  have h0 : a = 1 := by
    apply D.inj 0 (by omega) a ha 1 (D.one 0 (by omega))
    rw [← e0, hfix 0 (by omega), app_one]
  subst h0
  have h1 : b = 1 := by
    apply D.inj 1 (by omega) b hb 1 (D.one 1 (by omega))
    have := hfix 1 (by omega)
    rw [e1, app_one] at this
    rw [this, app_one]
  subst h1
  have h2 : c = 1 := by
    apply D.inj 2 (by omega) c hc 1 (D.one 2 (by omega))
    have := hfix 2 (by omega)
    simp only [app_mul, app_one] at this
    rw [this, app_one]
  subst h2
  simp

end CFSG.LeanEval.Ore.G2S

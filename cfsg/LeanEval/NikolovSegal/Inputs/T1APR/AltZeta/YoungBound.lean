module

public import TauCeti.Combinatorics.Young.StandardTableau.Corner
public import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# The bound `f^λ ≥ 2^⌊m(λ)/2⌋`

Helper lemmas for `two_pow_le_standardCount`, where `m(λ) = |λ| - max(λ₁, λ'₁)`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), leaf `AltZeta`.

Reference: Liebeck–Shalev, J. Algebra 276 (2004) §2.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open TauCeti YoungDiagram

/-- Every cell of a Young diagram lies weakly above-left of some corner. -/
theorem exists_isCorner_ge {μ : YoungDiagram} {d : ℕ × ℕ} (hd : d ∈ μ) :
    ∃ c, IsCorner μ c ∧ d ≤ c := by
  classical
  obtain ⟨c, hc, hmax⟩ := (μ.cells.filter (fun x => d ≤ x)).exists_max_image
    (fun x => x.1 + x.2) ⟨d, by simpa using hd⟩
  simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hc hmax
  refine ⟨c, (isCorner_def _ _).mpr ⟨hc.1, fun hmem => ?_, fun hmem => ?_⟩, hc.2⟩
  · have := hmax (c.1, c.2 + 1) ⟨hmem, le_trans hc.2 (by simp [Prod.le_def])⟩
    simp at this
  · have := hmax (c.1 + 1, c.2) ⟨hmem, le_trans hc.2 (by simp [Prod.le_def])⟩
    simp at this

/-- Erasing a corner does not increase `max (λ₁, λ'₁)`. -/
theorem max_erase_le {μ : YoungDiagram} {c : ℕ × ℕ} (h : IsCorner μ c) :
    max ((erase μ c).rowLen 0) ((erase μ c).colLen 0) ≤ max (μ.rowLen 0) (μ.colLen 0) := by
  rw [h.rowLen_erase, h.colLen_erase]
  split_ifs <;> omega

/-- The inductive step when there are two distinct corners. -/
theorem two_mul_pow_le_standardCount {μ : YoungDiagram} {c d : ℕ × ℕ}
    (hc : IsCorner μ c) (hd : IsCorner μ d) (hcd : c ≠ d)
    (IH : ∀ ν : YoungDiagram, ν.card < μ.card →
      2 ^ ((ν.card - max (ν.rowLen 0) (ν.colLen 0)) / 2) ≤ standardCount ν) :
    2 * 2 ^ ((μ.card - max (μ.rowLen 0) (μ.colLen 0) - 1) / 2) ≤ standardCount μ := by
  classical
  have hpos : 0 < μ.card := hc.card_pos
  have key : ∀ e, IsCorner μ e →
      2 ^ ((μ.card - max (μ.rowLen 0) (μ.colLen 0) - 1) / 2) ≤ standardCount (erase μ e) := by
    intro e he
    have h1 := he.card_erase
    have h2 := max_erase_le he
    refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_) (IH _ (by omega))
    apply Nat.div_le_div_right
    omega
  rw [standardCount_eq_sum_corners hpos]
  have hsub : ({c, d} : Finset (ℕ × ℕ)) ⊆ corners μ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa using ‹_›
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_pair hcd, Nat.two_mul]
  exact add_le_add (key c hc) (key d hd)

/-- **Exponential lower bound** `f^λ ≥ 2^⌊(|λ| - max(λ₁, λ'₁))/2⌋`. -/
theorem two_pow_le_standardCount_aux :
    ∀ (n : ℕ) (μ : YoungDiagram), μ.card = n →
      2 ^ ((μ.card - max (μ.rowLen 0) (μ.colLen 0)) / 2) ≤ standardCount μ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro μ hn
  have IH : ∀ ν : YoungDiagram, ν.card < μ.card →
      2 ^ ((ν.card - max (ν.rowLen 0) (ν.colLen 0)) / 2) ≤ standardCount ν :=
    fun ν hν => ih _ (hn ▸ hν) ν rfl
  set m := μ.card - max (μ.rowLen 0) (μ.colLen 0) with hm
  by_cases hm2 : m / 2 = 0
  · rw [hm2, pow_zero]; exact standardCount_pos μ
  have hpos : 0 < μ.card := by omega
  obtain ⟨c, hc⟩ := exists_isCorner hpos
  by_cases hex : ∃ d, IsCorner μ d ∧ d ≠ c
  · obtain ⟨d, hd, hdc⟩ := hex
    refine le_trans ?_ (two_mul_pow_le_standardCount hc hd hdc.symm IH)
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  push_neg at hex
  have hall : ∀ x ∈ μ, x ≤ c := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := exists_isCorner_ge hx
    rwa [hex e he] at hxe
  have hcorn : corners μ = {c} := by
    ext x; simp only [mem_corners, Finset.mem_singleton]
    exact ⟨fun h => hex x h, fun h => h ▸ hc⟩
  have hc1 : 1 ≤ c.1 := by
    by_contra h0
    have hsub : μ.cells ⊆ μ.row 0 := by
      intro x hx
      have := hall x hx
      rw [Prod.le_def] at this
      rw [mem_row_iff]
      exact ⟨hx, by omega⟩
    have := Finset.card_le_card hsub
    have h3 : (μ.row 0).card = μ.rowLen 0 := μ.rowLen_eq_card.symm
    have h4 : μ.card = μ.cells.card := rfl
    omega
  have hc2 : 1 ≤ c.2 := by
    by_contra h0
    have hsub : μ.cells ⊆ μ.col 0 := by
      intro x hx
      have := hall x hx
      rw [Prod.le_def] at this
      rw [mem_col_iff]
      exact ⟨hx, by omega⟩
    have := Finset.card_le_card hsub
    have h3 : (μ.col 0).card = μ.colLen 0 := μ.colLen_eq_card.symm
    have h4 : μ.card = μ.cells.card := rfl
    omega
  rw [standardCount_eq_sum_corners hpos, hcorn, Finset.sum_singleton]
  set ν := erase μ c with hν
  have hcard : ν.card + 1 = μ.card := hc.card_erase
  have hM : max (ν.rowLen 0) (ν.colLen 0) ≤ max (μ.rowLen 0) (μ.colLen 0) := max_erase_le hc
  have hnotle : ∀ x ∈ ν, x ≠ c ∧ x ∈ μ := fun x hx =>
    ⟨((hc.mem_erase_iff).mp hx).2, ((hc.mem_erase_iff).mp hx).1⟩
  have hcν : c ∉ ν := hc.notMem_erase
  have hA : IsCorner ν (c.1 - 1, c.2) := by
    refine (isCorner_def _ _).mpr ⟨?_, fun hmem => ?_, fun hmem => ?_⟩
    · rw [hc.mem_erase_iff]
      refine ⟨μ.up_left_mem (by simp) le_rfl hc.mem, fun h => ?_⟩
      have := congrArg Prod.fst h; simp at this; omega
    · have := hall _ (hnotle _ hmem).2
      rw [Prod.le_def] at this; simp at this
    · apply hcν
      have : (c.1 - 1 + 1, c.2) = c := Prod.ext (by simp; omega) rfl
      simpa [this] using hmem
  have hB : IsCorner ν (c.1, c.2 - 1) := by
    refine (isCorner_def _ _).mpr ⟨?_, fun hmem => ?_, fun hmem => ?_⟩
    · rw [hc.mem_erase_iff]
      refine ⟨μ.up_left_mem le_rfl (by simp) hc.mem, fun h => ?_⟩
      have := congrArg Prod.snd h; simp at this; omega
    · apply hcν
      have : (c.1, c.2 - 1 + 1) = c := Prod.ext rfl (by simp; omega)
      simpa [this] using hmem
    · have := hall _ (hnotle _ hmem).2
      rw [Prod.le_def] at this; simp at this
  have hne : (c.1 - 1, c.2) ≠ (c.1, c.2 - 1) := by
    intro h
    have := congrArg Prod.fst h; simp at this; omega
  have IHν : ∀ ξ : YoungDiagram, ξ.card < ν.card →
      2 ^ ((ξ.card - max (ξ.rowLen 0) (ξ.colLen 0)) / 2) ≤ standardCount ξ :=
    fun ξ hξ => IH ξ (by omega)
  refine le_trans ?_ (two_mul_pow_le_standardCount hA hB hne IHν)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

end NikolovSegal.KeyThm.T1

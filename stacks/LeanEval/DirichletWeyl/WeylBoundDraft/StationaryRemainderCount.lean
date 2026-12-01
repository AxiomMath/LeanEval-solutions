module
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.StationaryRemainderCount

abbrev Index := (ℕ+ × ℕ+) × (ℕ+ × ℕ+)

def successor : ℕ ↪ ℕ+ where
  toFun n := ⟨n+1,by omega⟩
  inj' := by intro a b h;have := congrArg (fun n : ℕ+ => n.val) h;simpa using this

def positiveRange (B : ℝ) : Finset ℕ+ := (Finset.range ⌊B⌋₊).map successor

lemma mem_positiveRange {B : ℝ} (hB : 0≤B) (n : ℕ+) : n∈positiveRange B ↔ (n : ℝ)≤B := by
  constructor
  · intro hn
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hn
    have hk' : k+1≤⌊B⌋₊ := Finset.mem_range.mp hk
    exact (Nat.cast_le.mpr hk').trans (Nat.floor_le hB)
  · intro hn
    have hf : n.val≤⌊B⌋₊ := Nat.le_floor hn
    apply Finset.mem_map.mpr
    refine ⟨n.natPred,Finset.mem_range.mpr (by have hp := n.natPred_add_one;omega),?_⟩
    apply Subtype.ext
    exact n.natPred_add_one

lemma card_positiveRange {B : ℝ} (hB : 0≤B) : ((positiveRange B).card : ℝ)≤B := by
  simp only [positiveRange,Finset.card_map,Finset.card_range]
  exact Nat.floor_le hB

/-- Actual finite positive lattice box in the original ((m0,m1),(m2,r)) order. -/
def box (B : Fin 4 → ℝ) : Finset Index :=
  (positiveRange (B 0) ×ˢ positiveRange (B 1)) ×ˢ (positiveRange (B 2) ×ˢ positiveRange (B 3))

lemma mem_box {B : Fin 4 → ℝ} (hB : ∀ i, 0≤B i) (w : Index) :
    w∈box B ↔ (w.1.1 : ℝ)≤B 0 ∧ (w.1.2 : ℝ)≤B 1 ∧ (w.2.1 : ℝ)≤B 2 ∧ (w.2.2 : ℝ)≤B 3 := by
  simp only [box,Finset.mem_product,mem_positiveRange (hB _)]
  tauto

lemma card_box {B : Fin 4 → ℝ} (hB : ∀ i, 0≤B i) :
    ((box B).card : ℝ)≤B 0*B 1*B 2*B 3 := by
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  have h3 := hB 3
  simp only [box,Finset.card_product,Nat.cast_mul]
  calc
    _ ≤ (B 0*B 1)*(B 2*B 3) := by gcongr <;> exact card_positiveRange (hB _)
    _ = _ := by ring

end DirichletWeylBound.StationaryRemainderCount

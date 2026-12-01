module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Orbit–stabiliser chains: lower bounds for the order of a group acting on a set

`card_ge_step`: if `L ≤ S` fixes `p` and `T ⊆ S` is a list whose images of `p` are pairwise distinct, then
`|T| · |L| ≤ |S|`.  `chain_ge` iterates this along a list of levels.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {K : Type*} [Group K] {Ω : Type*} [MulAction K Ω]

/-- One step of the orbit–stabiliser chain: cardinality lower bound for `S` from that of `L` and a transversal. -/
theorem card_ge_step [Finite K] (S L : Subgroup K) (hLS : L ≤ S) (p : Ω)
    (hL : ∀ l ∈ L, l • p = p) (T : List K) (hT : ∀ t ∈ T, t ∈ S)
    (hdist : (T.map (fun t => t • p)).Nodup) : T.length * Nat.card L ≤ Nat.card S := by
  classical
  have horb : Nat.card (MulAction.orbit (↥S) p) * Nat.card (MulAction.stabilizer (↥S) p) =
      Nat.card S := by
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
    exact Subgroup.index_mul_card _
  haveI : Finite (MulAction.orbit (↥S) p) := Finite.of_surjective
    (fun s : ↥S => (⟨s • p, s, rfl⟩ : MulAction.orbit (↥S) p)) (by
      rintro ⟨x, s, rfl⟩; exact ⟨s, rfl⟩)
  have h1 : T.length ≤ Nat.card (MulAction.orbit (↥S) p) := by
    have hinj : T.length = (T.map (fun t => t • p)).toFinset.card := by
      rw [List.toFinset_card_of_nodup hdist, List.length_map]
    rw [hinj]
    have hsub : ((T.map (fun t => t • p)).toFinset : Set Ω) ⊆ MulAction.orbit (↥S) p := by
      intro x hx
      simp only [List.coe_toFinset, List.mem_map, Set.mem_setOf_eq] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨⟨t, hT t ht⟩, rfl⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    rwa [Nat.card_coe_set_eq]
  have h2 : Nat.card L ≤ Nat.card (MulAction.stabilizer (↥S) p) := by
    have hle : L.subgroupOf S ≤ MulAction.stabilizer (↥S) p := by
      intro x hx
      exact hL x hx
    calc Nat.card L = Nat.card (L.subgroupOf S) := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLS).toEquiv]
      _ ≤ _ := Subgroup.card_le_of_le hle
  rw [← horb]
  exact Nat.mul_le_mul h1 h2

/-- product of a word (indices into `alph`) -/
@[expose] def wordProd (alph : List K) : List ℕ → K
  | [] => 1
  | i :: w => alph.getD i 1 * wordProd alph w

/-- Word products over an alphabet contained in `S` lie in `S`. -/
theorem wordProd_mem {S : Subgroup K} {alph : List K} (h : ∀ g ∈ alph, g ∈ S) :
    ∀ w : List ℕ, wordProd alph w ∈ S := by
  intro w
  induction w with
  | nil => exact S.one_mem
  | cons i w ih =>
    refine S.mul_mem ?_ ih
    by_cases hi : i < alph.length
    · have : alph.getD i 1 = alph[i] := by simp [List.getD_eq_getElem?_getD, hi]
      rw [this]; exact h _ (List.getElem_mem hi)
    · have : alph.getD i 1 = 1 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      rw [this]; exact S.one_mem

/-- one level: a point, generator words and transversal words (indices into the current alphabet) -/
structure Level where
  p : List ℕ
  gens : List (List ℕ)
  T : List (List ℕ)

/-- the chain condition for group elements acting on `Ω` -/
@[expose] def ChainOK (N : Subgroup K) (pt : List ℕ → Ω) :
    Subgroup K → List K → List Level → Prop
  | _, _, [] => True
  | S, alph, lv :: rest =>
      (∀ g ∈ alph, g ∈ S) ∧
      (∀ w ∈ lv.gens, wordProd alph w • pt lv.p = pt lv.p) ∧
      ((lv.T.map (fun w => wordProd alph w • pt lv.p)).Nodup) ∧
      ChainOK N pt (Subgroup.closure {g | g ∈ lv.gens.map (wordProd alph)} ⊔ N)
        (lv.gens.map (wordProd alph)) rest

/-- Cardinality lower bound along a chain of levels (product of transversal lengths). -/
theorem chain_ge [Finite K] (N : Subgroup K) (pt : List ℕ → Ω)
    (hN : ∀ n ∈ N, ∀ v, n • pt v = pt v) :
    ∀ (lvls : List Level) (S : Subgroup K) (alph : List K), N ≤ S →
      ChainOK N pt S alph lvls →
      (lvls.map (fun lv => lv.T.length)).prod * Nat.card N ≤ Nat.card S := by
  intro lvls
  induction lvls with
  | nil =>
    intro S alph hNS _
    simpa using Subgroup.card_le_of_le hNS
  | cons lv rest ih =>
    intro S alph hNS ⟨hal, hfix, hnd, hrest⟩
    set gens' := lv.gens.map (wordProd alph) with hg'
    set L := Subgroup.closure {g | g ∈ gens'} ⊔ N with hL
    have hgS : ∀ g ∈ gens', g ∈ S := by
      intro g hg
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hg
      exact wordProd_mem hal w
    have hLS : L ≤ S := by
      refine sup_le ?_ hNS
      rw [Subgroup.closure_le]
      exact fun g hg => hgS g hg
    have hLfix : ∀ l ∈ L, l • pt lv.p = pt lv.p := by
      let st := MulAction.stabilizer K (pt lv.p)
      have h1 : Subgroup.closure {g | g ∈ gens'} ≤ st := by
        rw [Subgroup.closure_le]
        intro g hg
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hg
        exact hfix w hw
      have h2 : N ≤ st := fun n hn => hN n hn _
      intro l hl
      exact (sup_le h1 h2 : L ≤ st) hl
    have hNL : N ≤ L := le_sup_right
    have hstep := card_ge_step S L hLS (pt lv.p) hLfix (lv.T.map (wordProd alph))
      (fun t ht => by
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 ht
        exact wordProd_mem hal w)
      (by simpa [List.map_map, Function.comp_def] using hnd)
    have hih := ih L gens' hNL hrest
    calc ((lv :: rest).map (fun lv => lv.T.length)).prod * Nat.card N
        = lv.T.length * ((rest.map (fun lv => lv.T.length)).prod * Nat.card N) := by
          simp [mul_assoc]
      _ ≤ lv.T.length * Nat.card L := Nat.mul_le_mul_left _ hih
      _ ≤ Nat.card S := by simpa using hstep

end CFSG.LeanEval.Ore.M.C5B

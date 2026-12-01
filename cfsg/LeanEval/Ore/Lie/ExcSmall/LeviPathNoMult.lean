module

public import LeanEval.Ore.Lie.ExcSmall.LeviPath
public import CFSG.LieType.Chevalley.RootCommutatorPairs

/-!
# No multiples along a type-A path

For `i < j < k` (or `k < j < i`) the only commutator candidate `(a, b)` with
`a • pathRoot i j + b • pathRoot j k` a root is `(1, 1)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {m : ℕ}

theorem sum_single_apply_node {node : Fin m → Fin τ.rank} (hinj : Function.Injective node)
    (P : Fin m → Prop) [DecidablePred P] (l : Fin m) :
    (∑ l' : Fin m, if P l' then (Pi.single (node l') (1 : ℤ) : Fin τ.rank → ℤ) else 0) (node l) =
      if P l then 1 else 0 := by
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · by_cases h : P l <;> simp [h]
  · intro l' _ hl'
    by_cases h : P l'
    · have : node l ≠ node l' := fun e => hl' (hinj e).symm
      simp [h, Pi.single_apply, this]
    · simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_single_apply_notMem {node : Fin m → Fin τ.rank} (P : Fin m → Prop) [DecidablePred P]
    {x : Fin τ.rank} (hx : x ∉ Set.range node) :
    (∑ l' : Fin m, if P l' then (Pi.single (node l') (1 : ℤ) : Fin τ.rank → ℤ) else 0) x = 0 := by
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun l' _ => ?_
  by_cases h : P l'
  · have : x ≠ node l' := fun e => hx ⟨l', e.symm⟩
    simp [h, Pi.single_apply, this]
  · simp [h]

theorem pathRoot_apply_node {node : Fin m → Fin τ.rank} (hinj : Function.Injective node)
    (u w : Fin (m + 1)) (l : Fin m) :
    pathRoot node u w (node l) = if u < w then (if u.val ≤ l.val ∧ l.val < w.val then 1 else 0)
      else -(if w.val ≤ l.val ∧ l.val < u.val then 1 else 0) := by
  classical
  unfold pathRoot
  by_cases h : u < w
  · rw [if_pos h, if_pos h]
    convert sum_single_apply_node hinj (fun l' : Fin m => u.val ≤ l'.val ∧ l'.val < w.val) l
  · rw [if_neg h, if_neg h, Pi.neg_apply]
    congr 1
    convert sum_single_apply_node hinj (fun l' : Fin m => w.val ≤ l'.val ∧ l'.val < u.val) l

theorem pathRoot_apply_notMem {node : Fin m → Fin τ.rank} (u w : Fin (m + 1)) {x : Fin τ.rank}
    (hx : x ∉ Set.range node) : pathRoot node u w x = 0 := by
  classical
  unfold pathRoot
  by_cases h : u < w
  · rw [if_pos h]
    convert sum_single_apply_notMem (fun l' : Fin m => u.val ≤ l'.val ∧ l'.val < w.val) hx
  · rw [if_neg h, Pi.neg_apply, neg_eq_zero]
    convert sum_single_apply_notMem (fun l' : Fin m => w.val ≤ l'.val ∧ l'.val < u.val) hx

theorem pathRoot_abs_le {node : Fin m → Fin τ.rank} (hinj : Function.Injective node)
    (u w : Fin (m + 1)) (l : Fin m) : |pathRoot node u w (node l)| ≤ 1 := by
  rw [pathRoot_apply_node hinj]
  split_ifs <;> simp

theorem path_no_multiples {node : Fin m → Fin τ.rank} (hp : IsPath τ m node)
    (hR : PathRootsOK τ node) {i j k : Fin (m + 1)}
    (h : (i < j ∧ j < k) ∨ (k < j ∧ j < i)) :
    ∀ p ∈ commCandidates, p ≠ (1, 1) →
      ¬ IsRoot τ (p.1 • pathRoot node i j + p.2 • pathRoot node j k) := by
  classical
  intro p hp1 hp11 hroot
  have hpc := mem_commCandidates.1 hp1
  obtain ⟨a, b⟩ := p
  simp only at hpc hp11 hroot
  obtain ⟨⟨ha1, ha3⟩, hb1, hb3⟩ := hpc
  have hinj := hp.inj
  obtain ⟨u, w, huw, heq⟩ := hR _ hroot (fun x hx => by
    simp [pathRoot_apply_notMem _ _ (node := node) hx])
  have hcoord : ∀ l : Fin m, |(a • pathRoot node i j + b • pathRoot node j k) (node l)| ≤ 1 := by
    intro l; rw [heq]; exact pathRoot_abs_le hinj u w l
  simp only [Pi.add_apply, Pi.smul_apply] at hcoord
  simp only [nsmul_eq_mul] at hcoord
  apply hp11
  rcases h with ⟨hij, hjk⟩ | ⟨hkj, hji⟩
  · have hi : i.val < m := by have := Fin.lt_def.1 hij; have := Fin.lt_def.1 hjk; have := k.2; omega
    have hj : j.val < m := by have := Fin.lt_def.1 hjk; have := k.2; omega
    have h0 := hcoord ⟨i.val, hi⟩
    have h1 := hcoord ⟨j.val, hj⟩
    rw [pathRoot_apply_node hinj, pathRoot_apply_node hinj] at h0 h1
    have hij' := Fin.lt_def.1 hij
    have hjk' := Fin.lt_def.1 hjk
    simp only [hij, hjk, if_true, Fin.lt_def] at h0 h1
    have e0 : ¬ (j.val ≤ i.val ∧ i.val < k.val) := by omega
    have e1 : ¬ (i.val ≤ j.val ∧ j.val < j.val) := by omega
    rw [if_pos ⟨le_refl _, hij'⟩, if_neg e0] at h0
    rw [if_neg e1, if_pos ⟨le_refl _, hjk'⟩] at h1
    simp only [mul_one, mul_zero, add_zero, zero_add] at h0 h1
    rw [abs_le] at h0 h1
    have ha : a = 1 := by push_cast at h0; omega
    have hb : b = 1 := by push_cast at h1; omega
    rw [ha, hb]
  · have hk : k.val < m := by have := Fin.lt_def.1 hkj; have := Fin.lt_def.1 hji; have := i.2; omega
    have hj : j.val < m := by have := Fin.lt_def.1 hji; have := i.2; omega
    have h0 := hcoord ⟨j.val, hj⟩
    have h1 := hcoord ⟨k.val, hk⟩
    rw [pathRoot_apply_node hinj, pathRoot_apply_node hinj] at h0 h1
    have hkj' := Fin.lt_def.1 hkj
    have hji' := Fin.lt_def.1 hji
    have n1 : ¬ i < j := not_lt.2 hji.le
    have n2 : ¬ j < k := not_lt.2 hkj.le
    simp only [n1, n2, if_false] at h0 h1
    have e0 : ¬ (k.val ≤ j.val ∧ j.val < j.val) := by omega
    have e1 : ¬ (j.val ≤ k.val ∧ k.val < i.val) := by omega
    rw [if_pos ⟨le_refl _, hji'⟩, if_neg e0] at h0
    rw [if_neg e1, if_pos ⟨le_refl _, hkj'⟩] at h1
    simp only [mul_neg, mul_one, mul_zero, add_zero, zero_add, neg_zero] at h0 h1
    rw [abs_le] at h0 h1
    have ha : a = 1 := by push_cast at h0; omega
    have hb : b = 1 := by push_cast at h1; omega
    rw [ha, hb]

end CFSG.LeanEval.Ore.ExcSmall

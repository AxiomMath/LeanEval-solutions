module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finite.Card

/-!
# Multiple transitivity from transversals; size of a pointwise stabilizer
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic

open Equiv

/-- Elements of `G` fixing every point `< r`. -/
@[expose] def PStab {n : ℕ} (G : Subgroup (Perm (Fin n))) (r : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {g | g ∈ G ∧ ∀ i : Fin n, i.val < r → g i = i}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨G.mul_mem ha hb, fun i hi => by simp [Perm.mul_apply, hb' i hi, ha' i hi]⟩
  one_mem' := ⟨G.one_mem, fun i _ => rfl⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨G.inv_mem ha, fun i hi => ?_⟩
    rw [Perm.inv_eq_iff_eq, ha' i hi]

theorem mem_PStab {n : ℕ} {G : Subgroup (Perm (Fin n))} {r : ℕ} {g : Perm (Fin n)} :
    g ∈ PStab G r ↔ g ∈ G ∧ ∀ i : Fin n, i.val < r → g i = i := Iff.rfl

theorem transK {n k : ℕ} (hkn : k ≤ n) (G : Subgroup (Perm (Fin n)))
    (hT : ∀ l < k, ∀ p : Fin n, l ≤ p.val → ∃ u ∈ G, (∀ i : Fin n, i.val < l → u i = i) ∧
      ∀ q : Fin n, q.val = l → u q = p) :
    ∀ m ≤ k, ∀ t : ℕ → Fin n, (∀ i < m, ∀ j < m, t i = t j → i = j) →
      ∃ h ∈ G, ∀ i : Fin n, i.val < m → h i = t i.val := by
  intro m
  induction m with
  | zero => intro _ t _; exact ⟨1, G.one_mem, fun i hi => by omega⟩
  | succ m ih =>
    intro hm t ht
    obtain ⟨h', hh', hh'e⟩ := ih (by omega) t (fun i hi j hj => ht i (by omega) j (by omega))
    set p : Fin n := h'⁻¹ (t m) with hp
    have hpm : m ≤ p.val := by
      by_contra hlt
      push Not at hlt
      have h1 := hh'e p hlt
      have h2 : h' p = t m := by rw [hp]; simp
      have := ht p.val (by omega) m (by omega) (by rw [← h1, h2])
      omega
    obtain ⟨u, hu, hu1, hu2⟩ := hT m (by omega) p hpm
    refine ⟨h' * u, G.mul_mem hh' hu, fun i hi => ?_⟩
    rw [Perm.mul_apply]
    by_cases him : i.val < m
    · rw [hu1 i him]; exact hh'e i him
    · have : i.val = m := by omega
      rw [hu2 i this, hp]; simp [this]

theorem card_stab {n r : ℕ} (hr0 : 0 < r) (hrn : r ≤ n) (G : Subgroup (Perm (Fin n)))
    (hT : ∀ t : ℕ → Fin n, (∀ i < r, ∀ j < r, t i = t j → i = j) →
      ∃ h ∈ G, ∀ i : Fin n, i.val < r → h i = t i.val) :
    Nat.card (PStab G r) * n.descFactorial r ≤ Nat.card G := by
  classical
  have hn : 0 < n := by omega
  let ext : (Fin r ↪ Fin n) → ℕ → Fin n := fun t i => if h : i < r then t ⟨i, h⟩ else ⟨0, hn⟩
  have hext : ∀ t : Fin r ↪ Fin n, ∀ i < r, ∀ j < r, ext t i = ext t j → i = j := by
    intro t i hi j hj h
    simp only [ext, dif_pos hi, dif_pos hj] at h
    exact congrArg Fin.val (t.injective h)
  have hex : ∀ t : Fin r ↪ Fin n, ∃ h ∈ G, ∀ i : Fin n, i.val < r → h i = ext t i.val :=
    fun t => hT (ext t) (hext t)
  choose H hH hHe using hex
  let ψ : PStab G r × (Fin r ↪ Fin n) → G := fun st =>
    ⟨H st.2 * st.1, G.mul_mem (hH st.2) st.1.2.1⟩
  have hψ : Function.Injective ψ := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have h1 : H t * s = H t' * s' := congrArg Subtype.val h
    have htt : t = t' := by
      ext ⟨i, hi⟩
      have := congrArg (fun f => f ⟨i, by omega⟩) h1
      simp only [Perm.mul_apply] at this
      rw [s.2.2 ⟨i, by omega⟩ hi, s'.2.2 ⟨i, by omega⟩ hi, hHe t _ hi, hHe t' _ hi] at this
      simpa [ext, hi] using congrArg Fin.val this
    subst htt
    have : s = s' := Subtype.ext (mul_left_cancel h1)
    rw [this]
  have := Nat.card_le_card_of_injective ψ hψ
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin r ↪ Fin n),
    Fintype.card_embedding_eq] at this
  simpa using this

theorem stab_cover {n r M : ℕ} (G : Subgroup (Perm (Fin n))) (hS : Nat.card (PStab G r) ≤ M)
    (f : Fin M → Perm (Fin n)) (hf : ∀ j, f j ∈ PStab G r) (hinj : Function.Injective f) :
    ∀ s ∈ PStab G r, ∃ j, f j = s := by
  intro s hs
  let F : Fin M → PStab G r := fun j => ⟨f j, hf j⟩
  have hFi : Function.Injective F := fun a b h => hinj (congrArg Subtype.val h)
  have hb : Function.Bijective F :=
    hFi.bijective_of_nat_card_le (by simpa using hS)
  obtain ⟨j, hj⟩ := hb.2 ⟨s, hs⟩
  exact ⟨j, congrArg Subtype.val hj⟩

end CFSG.LeanEval.Ore.Sporadic

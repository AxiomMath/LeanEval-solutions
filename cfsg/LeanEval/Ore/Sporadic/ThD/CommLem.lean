module

public import LeanEval.Ore.Sporadic.ThD.Rank
public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.ThD.Cover
public import LeanEval.Ore.Sporadic.ThD.Cover

/-!
# Th, Ore: from commutator witnesses to `reps i ∈ commutatorSet ThG` (general lemmas)

A witness `w` (a commutator of known order and rank invariants) is conjugate to some `reps j`
(`reps_cover`); the order and the invariants `fixRkN` (exported by `rkTab` for the classes with an entry)
pin down `j`.  For classes without an entry, witnesses with different invariants are non-conjugate, and
the classes of a given order are exhausted by them (plus the inverse of a witness, when the class is not
real).
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3.AllConj

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

theorem orderOf_symm (g : J) : orderOf (thEquivJ.symm g) = orderOf g := by
  have := orderOf_thEquivJ (thEquivJ.symm g)
  rw [MulEquiv.apply_symm_apply] at this
  exact this.symm

theorem isConj_pow {a b : ThG} (h : IsConj a b) (n : ℕ) : IsConj (a ^ n) (b ^ n) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨c, by rw [← hc, conj_pow]⟩

theorem reps_fixRkN (j : Fin 48) (h1 : j ≠ 42) (h2 : j ≠ 47) (n a : ℕ) (h : (n, a) ∈ rkTab j) :
    fixRkN (reps j) n = a := by
  rw [reps_eq_reps0 j h1 h2]; exact reps0_fixRkN j n a h

theorem fixRk_inv (g : ThG) : fixRk g⁻¹ = fixRk g := by
  unfold fixRk
  set U : GL (Fin 248) (ZMod 2) := (thEquivJ g : J).val
  have hU : (U : Matrix (Fin 248) (Fin 248) (ZMod 2)) * ((U⁻¹ : GL (Fin 248) (ZMod 2)) :
      Matrix (Fin 248) (Fin 248) (ZMod 2)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hU' : ((U⁻¹ : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2)) *
      (U : Matrix (Fin 248) (Fin 248) (ZMod 2)) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e : (𝕄 (thEquivJ g⁻¹)) = ((U⁻¹ : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2)) := by
    simp [U]
  rw [e]
  have : ((U⁻¹ : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2)) - 1 =
      ((U⁻¹ : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2)) *
        (1 - (U : Matrix (Fin 248) (Fin 248) (ZMod 2))) := by
    rw [Matrix.mul_sub, hU', Matrix.mul_one]
  rw [this, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hU)]
  have h3 : (1 - (U : Matrix (Fin 248) (Fin 248) (ZMod 2))) = (U : Matrix (Fin 248) (Fin 248) (ZMod 2)) - 1 := by
    ext i j
    simp only [Matrix.sub_apply]
    exact (by decide : ∀ x y : ZMod 2, x - y = y - x) _ _
  rw [h3]

/-- a commutator `w` of order `ord i` whose invariant `fixRkN w n = a` (with `(n, a) ∈ rkTab i`) differs from the
entries of all other classes of the same order is conjugate to `reps i` -/
theorem comm_rk (i : Fin 48) (hi : ord i ≠ 31 ∧ ord i ≠ 39) {w : ThG} (hw : w ∈ commutatorSet ThG)
    (hord : orderOf w = ord i) {n a : ℕ} (hmem : (n, a) ∈ rkTab i) (hwr : fixRkN w n = a)
    (hdis : ∀ j : Fin 48, ord j = ord i → j ≠ i →
      (rkTab j).any (fun p => p.1 == n && p.2 != a) = true) :
    reps i ∈ commutatorSet ThG := by
  obtain ⟨j, hj⟩ := reps_cover w
  have hoj : ord j = ord i := by rw [← reps_order j, ← hord]; exact (orderOf_eq_of_isConj hj).symm
  by_cases hji : j = i
  · subst hji; exact mem_commutatorSet_of_isConj hj hw
  · exfalso
    obtain ⟨p, hp, hpp⟩ := List.any_eq_true.1 (hdis j hoj hji)
    obtain ⟨p1, p2⟩ := p
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hpp
    obtain ⟨h1, hne⟩ := hpp
    rw [h1] at hp
    have ha' : (n, p2) ∈ rkTab j := hp
    set a' := p2
    have h42 : j ≠ 42 := by
      rintro rfl; have : ord 42 = 31 := by decide
      exact hi.1 (by omega)
    have h47 : j ≠ 47 := by
      rintro rfl; have : ord 47 = 39 := by decide
      exact hi.2 (by omega)
    have := reps_fixRkN j h42 h47 n a' ha'
    rw [← fixRkN_conj hj n, hwr] at this
    exact hne this.symm

theorem isConj_inv {a b : ThG} (h : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨c, by rw [← hc]; simp [mul_assoc]⟩

/-- two non-conjugate commutators of order `n`, where only the classes `i`, `j` have order `n` -/
theorem cover2 {i j : Fin 48} (hij : i ≠ j) {n : ℕ} (hall : ∀ k : Fin 48, ord k = n → k = i ∨ k = j)
    {w1 w2 : ThG} (h1 : w1 ∈ commutatorSet ThG) (h2 : w2 ∈ commutatorSet ThG)
    (o1 : orderOf w1 = n) (o2 : orderOf w2 = n) (hnc : ¬ IsConj w1 w2) :
    reps i ∈ commutatorSet ThG ∧ reps j ∈ commutatorSet ThG := by
  obtain ⟨k1, hk1⟩ := reps_cover w1
  obtain ⟨k2, hk2⟩ := reps_cover w2
  have ok1 : ord k1 = n := by rw [← reps_order k1, ← o1]; exact (orderOf_eq_of_isConj hk1).symm
  have ok2 : ord k2 = n := by rw [← reps_order k2, ← o2]; exact (orderOf_eq_of_isConj hk2).symm
  have c1 := mem_commutatorSet_of_isConj hk1 h1
  have c2 := mem_commutatorSet_of_isConj hk2 h2
  have hne : k1 ≠ k2 := by
    rintro rfl; exact hnc (hk1.trans hk2.symm)
  rcases hall k1 ok1 with rfl | rfl <;> rcases hall k2 ok2 with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨c1, c2⟩
  · exact ⟨c2, c1⟩
  · exact absurd rfl hne

/-- one commutator `w` whose class and whose inverse's class are among the two non-real classes `i`, `j` -/
theorem pair_cover' {i j : Fin 48} (hi : ¬ IsConj (reps i) (reps i)⁻¹) (hj : ¬ IsConj (reps j) (reps j)⁻¹)
    {w : ThG} (hw : w ∈ commutatorSet ThG)
    (hcl : ∀ k : Fin 48, IsConj w (reps k) → k = i ∨ k = j)
    (hcl' : ∀ k : Fin 48, IsConj w⁻¹ (reps k) → k = i ∨ k = j) :
    reps i ∈ commutatorSet ThG ∧ reps j ∈ commutatorSet ThG := by
  obtain ⟨k1, hk1⟩ := reps_cover w
  obtain ⟨k2, hk2⟩ := reps_cover w⁻¹
  have c1 := mem_commutatorSet_of_isConj hk1 hw
  have c2 := mem_commutatorSet_of_isConj hk2 (inv_mem_commutatorSet hw)
  have hne : k1 ≠ k2 := by
    rintro rfl
    have h3 : IsConj (reps k1) (reps k1)⁻¹ := hk2.symm.trans (isConj_inv hk1)
    rcases hcl k1 hk1 with rfl | rfl
    · exact hi h3
    · exact hj h3
  rcases hcl k1 hk1 with rfl | rfl <;> rcases hcl' k2 hk2 with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨c1, c2⟩
  · exact ⟨c2, c1⟩
  · exact absurd rfl hne

theorem pair_cover {i j : Fin 48} {n : ℕ} (hall : ∀ k : Fin 48, ord k = n → k = i ∨ k = j)
    (hi : ¬ IsConj (reps i) (reps i)⁻¹) (hj : ¬ IsConj (reps j) (reps j)⁻¹)
    {w : ThG} (hw : w ∈ commutatorSet ThG) (ow : orderOf w = n) :
    reps i ∈ commutatorSet ThG ∧ reps j ∈ commutatorSet ThG := by
  refine pair_cover' hi hj hw (fun k hk => hall k ?_) (fun k hk => hall k ?_)
  · rw [← reps_order k, ← ow]; exact (orderOf_eq_of_isConj hk).symm
  · rw [← reps_order k]
    exact (orderOf_eq_of_isConj hk).symm.trans (by rw [orderOf_inv, ow])

/-- the three classes of order 27 -/
theorem cover27 (hall : ∀ k : Fin 48, ord k = 27 → k = 35 ∨ k = 36 ∨ k = 37)
    (hp : ¬ IsConj (reps 36) (reps 36)⁻¹) (hq : ¬ IsConj (reps 37) (reps 37)⁻¹)
    {wa wb : ThG} (hwa : wa ∈ commutatorSet ThG) (hwb : wb ∈ commutatorSet ThG)
    (oa : orderOf wa = 27) (ob : orderOf wb = 27) (hrk : fixRk wa ≠ fixRk wb) :
    reps 35 ∈ commutatorSet ThG ∧ reps 36 ∈ commutatorSet ThG ∧ reps 37 ∈ commutatorSet ThG := by
  obtain ⟨ka, hka⟩ := reps_cover wa
  obtain ⟨ka', hka'⟩ := reps_cover wa⁻¹
  obtain ⟨kb, hkb⟩ := reps_cover wb
  obtain ⟨kb', hkb'⟩ := reps_cover wb⁻¹
  have oka : ord ka = 27 := by rw [← reps_order ka, ← oa]; exact (orderOf_eq_of_isConj hka).symm
  have okb : ord kb = 27 := by rw [← reps_order kb, ← ob]; exact (orderOf_eq_of_isConj hkb).symm
  have oka' : ord ka' = 27 := by
    rw [← reps_order ka']; exact (orderOf_eq_of_isConj hka').symm.trans (by rw [orderOf_inv, oa])
  have okb' : ord kb' = 27 := by
    rw [← reps_order kb']; exact (orderOf_eq_of_isConj hkb').symm.trans (by rw [orderOf_inv, ob])
  have ca := mem_commutatorSet_of_isConj hka hwa
  have ca' := mem_commutatorSet_of_isConj hka' (inv_mem_commutatorSet hwa)
  have cb := mem_commutatorSet_of_isConj hkb hwb
  have cb' := mem_commutatorSet_of_isConj hkb' (inv_mem_commutatorSet hwb)
  have d1 : ka ≠ kb := by
    rintro rfl; exact hrk (fixRk_conj (hka.trans hkb.symm))
  have d2 : ka ≠ kb' := by
    rintro rfl; have := fixRk_conj (hka.trans hkb'.symm); rw [fixRk_inv] at this; exact hrk this
  have d3 : ka' ≠ kb := by
    rintro rfl; have := fixRk_conj (hka'.trans hkb.symm); rw [fixRk_inv] at this; exact hrk this
  have d4 : ka' ≠ kb' := by
    rintro rfl; have := fixRk_conj (hka'.trans hkb'.symm); rw [fixRk_inv, fixRk_inv] at this; exact hrk this
  have r1 : ka = ka' → ka.val = 35 := by
    rintro rfl
    have h3 : IsConj (reps ka) (reps ka)⁻¹ := hka'.symm.trans (isConj_inv hka)
    rcases hall ka oka with h | h | h
    · rw [h]; rfl
    · subst h; exact absurd h3 hp
    · subst h; exact absurd h3 hq
  have r2 : kb = kb' → kb.val = 35 := by
    rintro rfl
    have h3 : IsConj (reps kb) (reps kb)⁻¹ := hkb'.symm.trans (isConj_inv hkb)
    rcases hall kb okb with h | h | h
    · rw [h]; rfl
    · subst h; exact absurd h3 hp
    · subst h; exact absurd h3 hq
  have va := hall ka oka
  have va' := hall ka' oka'
  have vb := hall kb okb
  have vb' := hall kb' okb'
  have fa : ka.val = 35 ∨ ka.val = 36 ∨ ka.val = 37 := by
    rcases va with h | h | h <;> simp [h]
  have fa' : ka'.val = 35 ∨ ka'.val = 36 ∨ ka'.val = 37 := by
    rcases va' with h | h | h <;> simp [h]
  have fb : kb.val = 35 ∨ kb.val = 36 ∨ kb.val = 37 := by
    rcases vb with h | h | h <;> simp [h]
  have fb' : kb'.val = 35 ∨ kb'.val = 36 ∨ kb'.val = 37 := by
    rcases vb' with h | h | h <;> simp [h]
  have e1 : ka.val ≠ kb.val := fun h => d1 (Fin.ext h)
  have e2 : ka.val ≠ kb'.val := fun h => d2 (Fin.ext h)
  have e3 : ka'.val ≠ kb.val := fun h => d3 (Fin.ext h)
  have e4 : ka'.val ≠ kb'.val := fun h => d4 (Fin.ext h)
  have s1 : ka.val = ka'.val → ka.val = 35 := fun h => r1 (Fin.ext h)
  have s2 : kb.val = kb'.val → kb.val = 35 := fun h => r2 (Fin.ext h)
  have key : ∀ t : Fin 48, (t.val = 35 ∨ t.val = 36 ∨ t.val = 37) →
      (t.val = ka.val ∨ t.val = ka'.val ∨ t.val = kb.val ∨ t.val = kb'.val) := by
    intro t ht; omega
  have mem : ∀ t : Fin 48, (t.val = 35 ∨ t.val = 36 ∨ t.val = 37) → reps t ∈ commutatorSet ThG := by
    intro t ht
    rcases key t ht with h | h | h | h
    · rw [Fin.ext h]; exact ca
    · rw [Fin.ext h]; exact ca'
    · rw [Fin.ext h]; exact cb
    · rw [Fin.ext h]; exact cb'
  exact ⟨mem 35 (by simp), mem 36 (by simp), mem 37 (by simp)⟩

/-! ### non-reality from a Galois-conjugate non-conjugate class -/

theorem isConj_pow_mul {g : ThG} {m n : ℕ} (hm : IsConj g (g ^ m)) (hn : IsConj g (g ^ n)) :
    IsConj g (g ^ (m * n)) := by
  have := isConj_pow hn m
  rw [← pow_mul, mul_comm] at this
  exact hm.trans this

theorem isConj_pow_mod {g : ThG} {o : ℕ} (hg : orderOf g = o) {m : ℕ} :
    IsConj g (g ^ m) ↔ IsConj g (g ^ (m % o)) := by
  rw [← hg, pow_mod_orderOf]

/-- if every element of order 15 is conjugate to `g` or `g ^ 11`, and `g ≁ g ^ 11`, then `g` is not real -/
theorem nonreal_15 {g : ThG} (ho : orderOf g = 15)
    (hcl : ∀ y : ThG, orderOf y = 15 → IsConj y g ∨ IsConj y (g ^ 11)) (hnc : ¬ IsConj g (g ^ 11)) :
    ¬ IsConj g g⁻¹ := by
  intro h
  have h14 : IsConj g (g ^ 14) := by
    have : g ^ 14 = g⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ, show 14 + 1 = orderOf g by omega, pow_orderOf_eq_one]
    rw [this]; exact h
  have key : IsConj g (g ^ 2) → False := by
    intro h2
    have h28 := isConj_pow_mul h2 h14
    have h13 : IsConj g (g ^ 13) := by
      have := (isConj_pow_mod ho).1 h28
      simpa using this
    have h26 := isConj_pow_mul h13 h2
    exact hnc (by have := (isConj_pow_mod ho).1 h26; simpa using this)
  have hg2 : orderOf (g ^ 2) = 15 := by
    rw [orderOf_pow' _ (by norm_num), ho]; norm_num
  rcases hcl (g ^ 2) hg2 with h2 | h2
  · exact key h2.symm
  · have h4 := isConj_pow h2 8
    rw [← pow_mul, ← pow_mul] at h4
    have e16 : g ^ (2 * 8) = g := by
      rw [show 2 * 8 = 15 + 1 by norm_num, pow_succ, ← ho, pow_orderOf_eq_one, one_mul]
    rw [e16] at h4
    have h13 : IsConj g (g ^ 13) := by
      have := (isConj_pow_mod ho).1 h4
      simpa using this
    have h182 := isConj_pow_mul h13 h14
    have h2' : IsConj g (g ^ 2) := by
      have := (isConj_pow_mod ho).1 h182
      simpa using this
    exact key h2'

/-- if every element of order 30 is conjugate to `g` or `g ^ 11`, and `g ≁ g ^ 11`, then `g` is not real -/
theorem nonreal_30 {g : ThG} (ho : orderOf g = 30)
    (hcl : ∀ y : ThG, orderOf y = 30 → IsConj y g ∨ IsConj y (g ^ 11)) (hnc : ¬ IsConj g (g ^ 11)) :
    ¬ IsConj g g⁻¹ := by
  intro h
  have h29 : IsConj g (g ^ 29) := by
    have : g ^ 29 = g⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ, show 29 + 1 = orderOf g by omega, pow_orderOf_eq_one]
    rw [this]; exact h
  have key : IsConj g (g ^ 7) → False := by
    intro h7
    have h203 := isConj_pow_mul h7 h29
    have h23 : IsConj g (g ^ 23) := by
      have := (isConj_pow_mod ho).1 h203
      simpa using this
    have h161 := isConj_pow_mul h23 h7
    exact hnc (by have := (isConj_pow_mod ho).1 h161; simpa using this)
  have hg7 : orderOf (g ^ 7) = 30 := by
    rw [orderOf_pow' _ (by norm_num), ho]; norm_num
  rcases hcl (g ^ 7) hg7 with h7 | h7
  · exact key h7.symm
  · have h4 := isConj_pow h7 13
    rw [← pow_mul, ← pow_mul] at h4
    have e91 : g ^ (7 * 13) = g := by
      rw [show 7 * 13 = 3 * 30 + 1 by norm_num, pow_succ, pow_mul', ← ho, pow_orderOf_eq_one, one_pow, one_mul]
    rw [e91] at h4
    have h23 : IsConj g (g ^ 23) := by
      have := (isConj_pow_mod ho).1 h4
      simpa using this
    have h667 := isConj_pow_mul h23 h29
    have h7' : IsConj g (g ^ 7) := by
      have := (isConj_pow_mod ho).1 h667
      simpa using this
    exact key h7'

end CFSG.LeanEval.Ore.ThD

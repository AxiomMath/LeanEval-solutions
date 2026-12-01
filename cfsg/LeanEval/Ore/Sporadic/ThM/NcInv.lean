module

public import LeanEval.Ore.Sporadic.ThM.NcLib

/-!
# Th: non-conjugacy in `M` through one lift `L₀` of a coset representative (inverse pairs)

`nc_inv_words W1 W2 Lw`: if `x = wordProd W1`, `y = wordProd W2` both have `x^12 = y^12 = z`, the image
`σ` of `x` in `A9` has order `n` and `C_{A9}(σ)` has at most `n` elements (so `C_{A9}(σ) = ⟨σ⟩`), the lift
`Lw` conjugates `σ` to the image of `y`, and no `nfAt k * Lw` conjugates `x` to `y`, then `x ≁ y`.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.Sporadic.Th.Max3.AltQuot

/-- the 512 pair facts `nf_k · L · x ≠ y · nf_k · L` -/
@[expose] def ncPairs (W1 W2 Lw : List Gen) : PairL :=
  List.ofFn fun k : Fin 512 =>
    (.mul (.nf k) (.word (Lw ++ W1)), .mul (.word W2) (.mul (.nf k) (.word Lw)), false)

theorem ncPairs_mem (W1 W2 Lw : List Gen) (k : Fin 512) :
    ((.mul (.nf k) (.word (Lw ++ W1)), .mul (.word W2) (.mul (.nf k) (.word Lw)), false) :
      CFSG.KC.Th.Expr.TE × CFSG.KC.Th.Expr.TE × Bool) ∈ ncPairs W1 W2 Lw := by
  unfold ncPairs
  exact List.mem_ofFn.2 ⟨k, rfl⟩

theorem hne_of_facts {W1 W2 Lw : List Gen} (h : CFSG.KC.Th.Expr.TE.Facts (ncPairs W1 W2 Lw)) (k : Fin 512) :
    nfAt k * wordProd Lw * wordProd W1 ≠ wordProd W2 * (nfAt k * wordProd Lw) := by
  have h1 := ((facts_iff _).1 h) _ (ncPairs_mem W1 W2 Lw k)
  have h2 : eqRows (mulRows (rowsNfAt k) (wordRows rowsX rowsY (Lw ++ W1)))
      (mulRows (wordRows rowsX rowsY W2) (mulRows (rowsNfAt k) (wordRows rowsX rowsY Lw))) = false := h1
  have hl := (isRows_nfAt k).mul (IsRows.word isRows_x isRows_y (Lw ++ W1))
  have hr := (IsRows.word isRows_x isRows_y W2).mul
    ((isRows_nfAt k).mul (IsRows.word isRows_x isRows_y Lw))
  have := hl.ne_of_eqRows hr h2
  rwa [wordProd_append, ← mul_assoc] at this

theorem rep_pow_z (W : List Gen) (o : ℕ) (ps : List ℕ) (mask : ℕ)
    (hF : CFSG.KC.Th.Expr.TE.Facts (repPairs W o ps mask)) : wordProd W ^ (o / 2) = z := by
  have hR : IsRows (wordRows rowsX rowsY W) (wordProd W) := IsRows.word isRows_x isRows_y W
  rw [facts_iff] at hF
  have hz : eqRows (powRows (wordRows rowsX rowsY W) (o / 2)) rowsZ = true :=
    hF (CFSG.KC.Th.Expr.TE.pow (.word W) (o / 2), .z, true)
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (by simp [repHead])))))
  exact (hR.pow (o / 2)).eq_of_eqRows isRows_z hz

theorem orderOf_perm9 (σ : Equiv.Perm (Fin 9)) (n : ℕ) (hn : 0 < n) (h1 : σ ^ n = 1)
    (hp : ∀ p ∈ Finset.range (n + 1), p.Prime → p ∣ n → σ ^ (n / p) ≠ 1) : orderOf σ = n :=
  orderOf_eq_of_pow_and_pow_div_prime hn h1 fun p hp' hpd =>
    hp p (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn hpd))) hp' hpd

theorem nc_inv_words (W1 W2 Lw : List Gen) (n : ℕ)
    (hx : wordProd W1 ^ 12 = z) (hy : wordProd W2 ^ 12 = z)
    (σ : Equiv.Perm (Fin 9)) (hσe : (W1.map (Gen.eval aPerm bPerm)).prod = σ)
    (hσ : σ ∈ alternatingGroup (Fin 9))
    (hA : ∀ hσ' : σ ∈ alternatingGroup (Fin 9),
      Nat.card (Subgroup.centralizer ({(⟨σ, hσ'⟩ : alternatingGroup (Fin 9))} :
        Set (alternatingGroup (Fin 9)))) ≤ n)
    (hord : orderOf σ = n)
    (h0 : (Lw.map (Gen.eval aPerm bPerm)).prod * σ * (Lw.map (Gen.eval aPerm bPerm)).prod⁻¹ =
      (W2.map (Gen.eval aPerm bPerm)).prod)
    (hne : ∀ k : Fin 512, nfAt k * wordProd Lw * wordProd W1 ≠ wordProd W2 * (nfAt k * wordProd Lw)) :
    ¬ IsConj (wordProd W1) (wordProd W2) := by
  subst hσe
  let f : ↥M →* alternatingGroup (Fin 9) :=
    (kappa : _ ≃* alternatingGroup (Fin 9)).toMonoidHom.comp proj
  have hf : ∀ w : List Gen, ((f ⟨wordProd w, wordProd_mem_M w⟩ : alternatingGroup (Fin 9)) :
      Equiv.Perm (Fin 9)) = (w.map (Gen.eval aPerm bPerm)).prod := fun w => kappa_proj_wordProd w
  refine nc_inv_abs M f nfAt ?_ (wordProd_mem_M W1) (wordProd_mem_M W2) (wordProd_mem_M Lw)
    (fun g hg => conj_mem_M hx hy hg) n
    (f ⟨wordProd W1, wordProd_mem_M W1⟩) (f ⟨wordProd W2, wordProd_mem_M W2⟩)
    (f ⟨wordProd Lw, wordProd_mem_M Lw⟩) rfl rfl rfl ?_ ?_ ?_ hne
  · intro m hm
    have h1 : proj m = 1 := (kappa.map_eq_one_iff).1 hm
    exact InvRep.exists_nfAt_eq (proj_eq_one_iff.1 h1)
  · apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hf]
    exact h0
  · have e : f ⟨wordProd W1, wordProd_mem_M W1⟩ = ⟨_, hσ⟩ := Subtype.ext (hf W1)
    rw [e, ← Subgroup.orderOf_coe]
    exact hord
  · have e : f ⟨wordProd W1, wordProd_mem_M W1⟩ = ⟨_, hσ⟩ := Subtype.ext (hf W1)
    rw [e]
    exact hA hσ

theorem nc_cycle_ls (W1 W2 : List Gen) {n : ℕ} (hx : wordProd W1 ^ n = z) (hy : wordProd W2 ^ n = z)
    (ls1 ls2 : List (List (Fin 9)))
    (e1 : (W1.map (Gen.eval aPerm bPerm)).prod = (ls1.map List.formPerm).prod)
    (e2 : (W2.map (Gen.eval aPerm bPerm)).prod = (ls2.map List.formPerm).prod)
    (hnd1 : ∀ l ∈ ls1, l.Nodup ∧ 2 ≤ l.length)
    (hd1 : (ls1.map List.formPerm).Pairwise Equiv.Perm.Disjoint)
    (hnd2 : ∀ l ∈ ls2, l.Nodup ∧ 2 ≤ l.length)
    (hd2 : (ls2.map List.formPerm).Pairwise Equiv.Perm.Disjoint)
    (hlen : (↑(ls1.map List.length) : Multiset ℕ) ≠ ↑(ls2.map List.length)) :
    ¬ IsConj (wordProd W1) (wordProd W2) :=
  nc_cycle hx hy (by
    rw [e1, e2, cycleType_formPerm_prod ls1 hnd1 hd1, cycleType_formPerm_prod ls2 hnd2 hd2]
    exact hlen)

theorem isConj_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) {a b : G}
    (h : IsConj (e a) (e b)) : IsConj a b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine isConj_iff.2 ⟨e.symm c, e.injective ?_⟩
  simpa using hc

theorem nc_transfer {G H : Type*} [Group G] [Group H] (e : G ≃* H) {a b : G}
    (h : ¬ IsConj a b) : ¬ IsConj (e a) (e b) := fun h' => h (isConj_of_equiv e h')

/-- the single pair fact `W^n = z` -/
@[expose] def powPairs (W : List Gen) (n : ℕ) : PairL := [(.pow (.word W) n, .z, true)]

theorem powz_of_facts {W : List Gen} {n : ℕ} (h : CFSG.KC.Th.Expr.TE.Facts (powPairs W n)) :
    wordProd W ^ n = z := by
  have := (facts_iff _).1 h (.pow (.word W) n, .z, true) (by simp [powPairs])
  have h2 : eqRows (powRows (wordRows rowsX rowsY W) n) rowsZ = true := this
  exact ((IsRows.word isRows_x isRows_y W).pow n).eq_of_eqRows isRows_z h2

end CFSG.LeanEval.Ore.ThM

module

public import LeanEval.Ore.Sporadic.ThM.Cent
public import LeanEval.Ore.Sporadic.ThM.Alt
public import CFSG.Certificates.Kernel.Th.ExprSound

/-!
# Th, Ore: representative certificates

Defines the kernel-fact lists `repHead`, `repPs`, `repNf`, `repPairs` (order `o` of a word, prime-power non-vanishing, centraliser coset table) used to certify class representatives in `M` (ATLAS of Finite Groups).
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.Sporadic.Th.Max3.AltQuot

abbrev PairL := List (CFSG.KC.Th.Expr.TE × CFSG.KC.Th.Expr.TE × Bool)

@[expose] def repHead (W : List Gen) (o : ℕ) : PairL :=
  [(.pow (.word W) o, .one, true), (.pow (.word W) (o / 2), .z, true)]

@[expose] def repPs (W : List Gen) (o : ℕ) (ps : List ℕ) : PairL :=
  ps.map fun p => (.pow (.word W) (o / p), .one, false)

@[expose] def repNf (W : List Gen) (mask : ℕ) : PairL :=
  List.ofFn fun k : Fin 512 => (.mul (.word W) (.nf k), .mul (.nf k) (.word W), mask.testBit k)

/-- the list of kernel-checked matrix facts for a representative -/
@[expose] def repPairs (W : List Gen) (o : ℕ) (ps : List ℕ) (mask : ℕ) : PairL :=
  repHead W o ++ repPs W o ps ++ repNf W mask

theorem facts_iff : ∀ l : PairL,
    CFSG.KC.Th.Expr.TE.Facts l ↔ ∀ t ∈ l, eqRows t.1.rows t.2.1.rows = t.2.2
  | [] => by simp [CFSG.KC.Th.Expr.TE.Facts]
  | t :: l => by
    cases l with
    | nil => simp [CFSG.KC.Th.Expr.TE.Facts]
    | cons u l =>
      rw [CFSG.KC.Th.Expr.TE.Facts, facts_iff (u :: l)]
      constructor
      · rintro ⟨h1, h2⟩ a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact h1
        · exact h2 a ha
      · intro h
        exact ⟨h t List.mem_cons_self, fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
      · intro h; exact nomatch h

theorem rep_main (W : List Gen) (o : ℕ) (ho : 0 < o) (ps : List ℕ) (mask : ℕ)
    (hF : CFSG.KC.Th.Expr.TE.Facts (repPairs W o ps mask))
    (hps : o.primeFactors ⊆ ps.toFinset)
    (nQ : ℕ) (hQ : (Finset.univ.filter (fun k : Fin 512 => mask.testBit k = true)).card ≤ nQ)
    (σ : Equiv.Perm (Fin 9))
    (hσe : (W.map (Gen.eval aPerm bPerm)).prod = σ) (nA : ℕ)
    (hA : ∀ hσ : σ ∈ alternatingGroup (Fin 9),
      Nat.card (Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))}) ≤ nA) :
    orderOf (wordProd W) = o ∧ Nat.card (Subgroup.centralizer ({wordProd W} : Set J)) ≤ nQ * nA := by
  have hR : IsRows (wordRows rowsX rowsY W) (wordProd W) := IsRows.word isRows_x isRows_y W
  rw [facts_iff] at hF
  have hpow : eqRows (powRows (wordRows rowsX rowsY W) o) idRows = true :=
    hF (CFSG.KC.Th.Expr.TE.pow (.word W) o, .one, true)
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (by simp [repHead])))))
  have hz : eqRows (powRows (wordRows rowsX rowsY W) (o / 2)) rowsZ = true :=
    hF (CFSG.KC.Th.Expr.TE.pow (.word W) (o / 2), .z, true)
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (by simp [repHead])))))
  have hnot : ∀ p ∈ o.primeFactors, eqRows (powRows (wordRows rowsX rowsY W) (o / p)) idRows = false := by
    intro p hp
    have hp' : p ∈ ps := List.mem_toFinset.1 (hps hp)
    exact hF (CFSG.KC.Th.Expr.TE.pow (.word W) (o / p), .one, false)
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨p, hp', rfl⟩)))))
  refine ⟨?_, ?_⟩
  · refine orderOf_eq_of_pow_and_pow_div_prime ho ((hR.pow o).eq_of_eqRows IsRows.one hpow) ?_
    intro p hp hpd h
    have hmem : p ∈ o.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpd, ho.ne'⟩
    exact (hR.pow (o / p)).ne_of_eqRows IsRows.one (hnot p hmem) h
  · have hσ : σ ∈ alternatingGroup (Fin 9) := by
      rw [← hσe, ← kappa_proj_wordProd]; exact (kappa (proj ⟨wordProd W, wordProd_mem_M W⟩)).2
    refine card_cent_le (wordProd_mem_M W) (n := o / 2) ?_ _ hR nQ ?_ σ hσ ?_ nA (hA hσ)
    · exact (hR.pow (o / 2)).eq_of_eqRows isRows_z hz
    · refine le_trans (Finset.card_le_card fun k hk => ?_) hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have := hF (CFSG.KC.Th.Expr.TE.mul (.word W) (.nf k), CFSG.KC.Th.Expr.TE.mul (.nf k) (.word W), mask.testBit k)
        (List.mem_append.2 (Or.inr (List.mem_ofFn.2 ⟨k, rfl⟩)))
      exact (show eqRows (mulRows (wordRows rowsX rowsY W) (rowsNfAt k)) (mulRows (rowsNfAt k) (wordRows rowsX rowsY W)) = mask.testBit ↑k from this).symm.trans hk
    · rw [kappa_proj_wordProd, hσe]

theorem hps_of (o : ℕ) (ps : List ℕ)
    (h : ∀ p ∈ Finset.range (o + 1), p.Prime → p ∣ o → p ∈ ps) : o.primeFactors ⊆ ps.toFinset := by
  intro p hp
  obtain ⟨hpp, hpd, ho⟩ := Nat.mem_primeFactors.1 hp
  exact List.mem_toFinset.2 (h p (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero ho) hpd))) hpp hpd)

theorem altA1 (ls : List (List (Fin 9))) (c : ℕ)
    (hnd : ∀ l ∈ ls, l.Nodup ∧ 2 ≤ l.length)
    (hd : (ls.map List.formPerm).Pairwise Equiv.Perm.Disjoint)
    (hc : Nat.factorial (Fintype.card (Fin 9) - (ls.map List.length).sum) * (ls.map List.length).prod *
      ∏ n ∈ (ls.map List.length).toFinset, Nat.factorial ((ls.map List.length).count n) = c) :
    ∀ hσ : (ls.map List.formPerm).prod ∈ alternatingGroup (Fin 9),
      Nat.card (Subgroup.centralizer {(⟨(ls.map List.formPerm).prod, hσ⟩ : alternatingGroup (Fin 9))}) ≤ c :=
  fun hσ => (card_alt_cent_le _ hσ).trans (card_cent_perm9 ls c hnd hd hc).le

theorem altA2 (ls : List (List (Fin 9))) (c nA : ℕ) (τ : Equiv.Perm (Fin 9))
    (hτ : Equiv.Perm.sign τ = -1) (hcomm : τ * (ls.map List.formPerm).prod = (ls.map List.formPerm).prod * τ)
    (hnd : ∀ l ∈ ls, l.Nodup ∧ 2 ≤ l.length)
    (hd : (ls.map List.formPerm).Pairwise Equiv.Perm.Disjoint)
    (hc : Nat.factorial (Fintype.card (Fin 9) - (ls.map List.length).sum) * (ls.map List.length).prod *
      ∏ n ∈ (ls.map List.length).toFinset, Nat.factorial ((ls.map List.length).count n) = c)
    (h2 : c = 2 * nA) :
    ∀ hσ : (ls.map List.formPerm).prod ∈ alternatingGroup (Fin 9),
      Nat.card (Subgroup.centralizer {(⟨(ls.map List.formPerm).prod, hσ⟩ : alternatingGroup (Fin 9))}) ≤ nA := by
  intro hσ
  have h1 := card_alt_cent_half _ hσ τ hτ hcomm
  rw [card_cent_perm9 ls c hnd hd hc] at h1
  omega

/-- inverse word -/
@[expose] def invW : List Gen → List Gen
  | [] => []
  | .x :: w => invW w ++ [.x]
  | .y :: w => invW w ++ [.y, .y, .y, .y, .y]

theorem wordProd_append (u v : List Gen) : wordProd (u ++ v) = wordProd u * wordProd v := by
  simp [wordProd]

theorem x_inv_eq : x⁻¹ = x := by
  exact inv_eq_of_mul_eq_one_right x_mul_self

theorem y_inv_eq : y⁻¹ = y ^ 5 := by
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact y_pow_six)

theorem wordProd_invW (w : List Gen) : wordProd (invW w) = (wordProd w)⁻¹ := by
  induction w with
  | nil => simp [invW, wordProd]
  | cons l w ih =>
    cases l
    · have : wordProd (Gen.x :: w) = x * wordProd w := by simp [wordProd, Gen.eval]
      rw [this, mul_inv_rev, invW, wordProd_append, ih, x_inv_eq]
      simp [wordProd, Gen.eval]
    · have : wordProd (Gen.y :: w) = y * wordProd w := by simp [wordProd, Gen.eval]
      rw [this, mul_inv_rev, invW, wordProd_append, ih, y_inv_eq]
      simp [wordProd, Gen.eval, pow_succ, mul_assoc]

theorem comm_wit (a b : List Gen) :
    wordProd a * wordProd b * (wordProd a)⁻¹ * (wordProd b)⁻¹ = wordProd (a ++ b ++ invW a ++ invW b) := by
  simp only [wordProd_append, wordProd_invW, mul_assoc]

end CFSG.LeanEval.Ore.ThM

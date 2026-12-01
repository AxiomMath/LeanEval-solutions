module

public import LeanEval.Ore.Sporadic.ThM.Excl

/-!
# Th, Ore: kernel facts excluding cosets from centralisers

Definitions `exclPairs`, `exclOne` of kernel-checkable facts excluding cosets `w Q` from the centraliser of a word, with the lemmas to combine them.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.Sporadic.Th.Max3.AltQuot

/-- kernel facts excluding the cosets `w Q`, `w ∈ ws`, from the centraliser of `G` -/
@[expose] def exclPairs (G : List Gen) (ws : List (List Gen)) : PairL :=
  ws.flatMap fun w => List.ofFn fun k : Fin 512 =>
    (.mul (.mul (.word w) (.nf k)) (.word G), .mul (.word G) (.mul (.word w) (.nf k)), false)

@[expose] def exclOne (G w : List Gen) : PairL :=
  List.ofFn fun k : Fin 512 =>
    (.mul (.mul (.word w) (.nf k)) (.word G), .mul (.word G) (.mul (.word w) (.nf k)), false)

theorem facts_append {l1 l2 : PairL} (h1 : CFSG.KC.Th.Expr.TE.Facts l1)
    (h2 : CFSG.KC.Th.Expr.TE.Facts l2) : CFSG.KC.Th.Expr.TE.Facts (l1 ++ l2) :=
  (facts_iff _).2 fun t ht => by
    rcases List.mem_append.1 ht with h | h
    · exact (facts_iff _).1 h1 t h
    · exact (facts_iff _).1 h2 t h

theorem facts_excl_nil (G : List Gen) : CFSG.KC.Th.Expr.TE.Facts (exclPairs G []) :=
  (facts_iff _).2 fun t ht => by simp only [exclPairs, List.flatMap_nil, List.not_mem_nil] at ht

theorem facts_excl_cons {G w : List Gen} {ws : List (List Gen)}
    (h1 : CFSG.KC.Th.Expr.TE.Facts (exclOne G w)) (h2 : CFSG.KC.Th.Expr.TE.Facts (exclPairs G ws)) :
    CFSG.KC.Th.Expr.TE.Facts (exclPairs G (w :: ws)) := by
  have : exclPairs G (w :: ws) = exclOne G w ++ exclPairs G ws := by
    rfl
  rw [this]
  exact facts_append h1 h2

theorem rep_main_excl (W : List Gen) (o : ℕ) (ho : 0 < o) (ps : List ℕ) (mask : ℕ)
    (EW : List (Equiv.Perm (Fin 9) × List Gen))
    (hF : CFSG.KC.Th.Expr.TE.Facts (repPairs W o ps mask ++ exclPairs W (EW.map Prod.snd)))
    (hps : o.primeFactors ⊆ ps.toFinset)
    (nQ : ℕ) (hQ : (Finset.univ.filter (fun k : Fin 512 => mask.testBit k = true)).card ≤ nQ)
    (σ : Equiv.Perm (Fin 9))
    (hσe : (W.map (Gen.eval aPerm bPerm)).prod = σ) (nA : ℕ)
    (hA : ∀ hσ : σ ∈ alternatingGroup (Fin 9),
      Nat.card (Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))}) ≤ nA)
    (hEW : ∀ p ∈ EW, (p.2.map (Gen.eval aPerm bPerm)).prod = p.1 ∧ Equiv.Perm.sign p.1 = 1 ∧
      p.1 * σ = σ * p.1)
    (hnd : (EW.map Prod.fst).Nodup) :
    orderOf (wordProd W) = o ∧
      Nat.card (Subgroup.centralizer ({wordProd W} : Set J)) ≤ nQ * (nA - EW.length) := by
  have hF' := (facts_iff _).1 hF
  have hF1 : CFSG.KC.Th.Expr.TE.Facts (repPairs W o ps mask) :=
    (facts_iff _).2 fun t ht => hF' t (List.mem_append.2 (Or.inl ht))
  have hR : IsRows (wordRows rowsX rowsY W) (wordProd W) := IsRows.word isRows_x isRows_y W
  have h1 := rep_main W o ho ps mask hF1 hps nQ hQ σ hσe nA hA
  refine ⟨h1.1, ?_⟩
  -- the cardinality bound
  have hz : eqRows (powRows (wordRows rowsX rowsY W) (o / 2)) rowsZ = true :=
    ((facts_iff _).1 hF1) (CFSG.KC.Th.Expr.TE.pow (.word W) (o / 2), .z, true)
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (by simp [repHead])))))
  have hσ : σ ∈ alternatingGroup (Fin 9) := by
    rw [← hσe, ← kappa_proj_wordProd]; exact (kappa (proj ⟨wordProd W, wordProd_mem_M W⟩)).2
  have hQ' : (Finset.univ.filter (fun k : Fin 512 =>
      eqRows (mulRows (wordRows rowsX rowsY W) (rowsNfAt k))
        (mulRows (rowsNfAt k) (wordRows rowsX rowsY W)) = true)).card ≤ nQ := by
    refine le_trans (Finset.card_le_card fun k hk => ?_) hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have := ((facts_iff _).1 hF1) (CFSG.KC.Th.Expr.TE.mul (.word W) (.nf k),
        CFSG.KC.Th.Expr.TE.mul (.nf k) (.word W), mask.testBit k)
      (List.mem_append.2 (Or.inr (List.mem_ofFn.2 ⟨k, rfl⟩)))
    exact (show eqRows (mulRows (wordRows rowsX rowsY W) (rowsNfAt k))
      (mulRows (rowsNfAt k) (wordRows rowsX rowsY W)) = mask.testBit ↑k from this).symm.trans hk
  refine card_cent_le_excl (wordProd_mem_M W) (n := o / 2)
    ((hR.pow (o / 2)).eq_of_eqRows isRows_z hz) _ hR nQ hQ' σ hσ
    (by rw [kappa_proj_wordProd, hσe]) nA (hA hσ) (EW.map Prod.fst) hnd ?_ ?_ |>.trans ?_
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨h1, h2, h3⟩ := hEW p hp
    refine ⟨?_, h3⟩
    exact Equiv.Perm.mem_alternatingGroup.2 h2
  · intro e he h hh
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨h1, h2, h3⟩ := hEW p hp
    have hwM := wordProd_mem_M p.2
    have hne : ∀ k : Fin 512, wordProd p.2 * nfAt k * wordProd W ≠ wordProd W * (wordProd p.2 * nfAt k) := by
      intro k
      have hmem : (CFSG.KC.Th.Expr.TE.mul (CFSG.KC.Th.Expr.TE.mul (.word p.2) (.nf k)) (.word W),
          CFSG.KC.Th.Expr.TE.mul (.word W) (CFSG.KC.Th.Expr.TE.mul (.word p.2) (.nf k)), false)
          ∈ repPairs W o ps mask ++ exclPairs W (EW.map Prod.snd) := by
        refine List.mem_append.2 (Or.inr ?_)
        simp only [exclPairs, List.mem_flatMap, List.mem_ofFn, List.mem_map]
        exact ⟨p.2, ⟨p, hp, rfl⟩, k, rfl⟩
      have hk := hF' _ hmem
      have hw : IsRows (wordRows rowsX rowsY p.2) (wordProd p.2) := IsRows.word isRows_x isRows_y p.2
      exact ((hw.mul (isRows_nfAt k)).mul hR).ne_of_eqRows (hR.mul (hw.mul (isRows_nfAt k))) hk
    refine excl_of_nf (wordProd_mem_M W) hwM hne h ?_
    rw [kappa_proj_wordProd, h1]
    exact hh
  · rw [List.length_map]

end CFSG.LeanEval.Ore.ThM

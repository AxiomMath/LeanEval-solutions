module

public import LeanEval.Ore.Sporadic.ThM.ExclSq
public import LeanEval.Ore.Sporadic.ThM.RepExcl

/-!
# Th, Ore: representatives with a centraliser bound by exclusion through the square (`rep_main_sq`)
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.Sporadic.Th.Max3.AltQuot

/-- kernel facts: `w` neither commutes with `W²` nor with `W² z`-twisted -/
@[expose] def sqOne (W w : List Gen) : PairL :=
  [(.mul (.word w) (.pow (.word W) 2), .mul (.pow (.word W) 2) (.word w), false),
   (.mul (.word w) (.pow (.word W) 2), .mul (.mul (.pow (.word W) 2) .z) (.word w), false)]

@[expose] def sqPairs (W : List Gen) (ws : List (List Gen)) : PairL := ws.flatMap (sqOne W)

theorem facts_sq_nil (W : List Gen) : CFSG.KC.Th.Expr.TE.Facts (sqPairs W []) :=
  (facts_iff _).2 fun t ht => absurd ht (List.not_mem_nil)

theorem facts_sq_cons {W w : List Gen} {ws : List (List Gen)}
    (h1 : CFSG.KC.Th.Expr.TE.Facts (sqOne W w)) (h2 : CFSG.KC.Th.Expr.TE.Facts (sqPairs W ws)) :
    CFSG.KC.Th.Expr.TE.Facts (sqPairs W (w :: ws)) := by
  have : sqPairs W (w :: ws) = sqOne W w ++ sqPairs W ws := List.flatMap_cons
  rw [this]
  exact facts_append h1 h2


theorem facts_sq_append {W : List Gen} {l1 l2 : List (List Gen)}
    (h1 : CFSG.KC.Th.Expr.TE.Facts (sqPairs W l1)) (h2 : CFSG.KC.Th.Expr.TE.Facts (sqPairs W l2)) :
    CFSG.KC.Th.Expr.TE.Facts (sqPairs W (l1 ++ l2)) := by
  have : sqPairs W (l1 ++ l2) = sqPairs W l1 ++ sqPairs W l2 := List.flatMap_append
  rw [this]
  exact facts_append h1 h2

theorem map_snd_pair {α β : Type*} (f : β → α) (ws : List β) :
    (ws.map fun w => (f w, w)).map Prod.snd = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons]; rw [ih]

theorem map_fst_pair {α β : Type*} (f : β → α) (ws : List β) :
    (ws.map fun w => (f w, w)).map Prod.fst = ws.map f := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons]; rw [ih]

theorem rep_main_sq (W : List Gen) (o : ℕ) (ho : 0 < o) (ps : List ℕ) (mask : ℕ)
    (EW : List (Equiv.Perm (Fin 9) × List Gen))
    (hF : CFSG.KC.Th.Expr.TE.Facts (repPairs W o ps mask ++ sqPairs W (EW.map Prod.snd)))
    (hps : o.primeFactors ⊆ ps.toFinset)
    (nQ : ℕ) (hQ : (Finset.univ.filter (fun k : Fin 512 => mask.testBit k = true)).card ≤ nQ)
    (σ : Equiv.Perm (Fin 9))
    (hσe : (W.map (Gen.eval aPerm bPerm)).prod = σ) (hσ2 : σ * σ = 1) (nA : ℕ)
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
  -- g² ∈ Q
  have hgq : wordProd W * wordProd W ∈ Q := by
    have e1 : (kappa (proj (⟨wordProd W, wordProd_mem_M W⟩ * ⟨wordProd W, wordProd_mem_M W⟩ : ↥M)) :
        Equiv.Perm (Fin 9)) = 1 := by
      rw [map_mul, map_mul, Subgroup.coe_mul, kappa_proj_wordProd, hσe, hσ2]
    have e2 : proj (⟨wordProd W, wordProd_mem_M W⟩ * ⟨wordProd W, wordProd_mem_M W⟩ : ↥M) = 1 :=
      kappa.injective (Subtype.ext (by rw [e1, map_one]; rfl))
    have h3 := (proj_eq_one_iff).1 e2
    rwa [Subgroup.coe_mul] at h3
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
    have hw : IsRows (wordRows rowsX rowsY p.2) (wordProd p.2) := IsRows.word isRows_x isRows_y p.2
    have hmem1 : (CFSG.KC.Th.Expr.TE.mul (.word p.2) (.pow (.word W) 2),
        CFSG.KC.Th.Expr.TE.mul (.pow (.word W) 2) (.word p.2), false)
        ∈ repPairs W o ps mask ++ sqPairs W (EW.map Prod.snd) := by
      refine List.mem_append.2 (Or.inr ?_)
      simp only [sqPairs, sqOne, List.mem_flatMap, List.mem_map]
      exact ⟨p.2, ⟨p, hp, rfl⟩, by simp⟩
    have hmem2 : (CFSG.KC.Th.Expr.TE.mul (.word p.2) (.pow (.word W) 2),
        CFSG.KC.Th.Expr.TE.mul (CFSG.KC.Th.Expr.TE.mul (.pow (.word W) 2) .z) (.word p.2), false)
        ∈ repPairs W o ps mask ++ sqPairs W (EW.map Prod.snd) := by
      refine List.mem_append.2 (Or.inr ?_)
      simp only [sqPairs, sqOne, List.mem_flatMap, List.mem_map]
      exact ⟨p.2, ⟨p, hp, rfl⟩, by simp⟩
    have hk1 := hF' _ hmem1
    have hk2 := hF' _ hmem2
    have n1 : wordProd p.2 * (wordProd W * wordProd W) ≠ (wordProd W * wordProd W) * wordProd p.2 := by
      rw [← pow_two]
      exact (hw.mul (hR.pow 2)).ne_of_eqRows ((hR.pow 2).mul hw) hk1
    have n2 : wordProd p.2 * (wordProd W * wordProd W) ≠ (wordProd W * wordProd W) * z * wordProd p.2 := by
      rw [← pow_two]
      exact (hw.mul (hR.pow 2)).ne_of_eqRows (((hR.pow 2).mul isRows_z).mul hw) hk2
    refine excl_of_sq hwM (wordProd_mem_M W) hgq n1 n2 h ?_
    rw [kappa_proj_wordProd, h1]
    exact hh
  · rw [List.length_map]

end CFSG.LeanEval.Ore.ThM

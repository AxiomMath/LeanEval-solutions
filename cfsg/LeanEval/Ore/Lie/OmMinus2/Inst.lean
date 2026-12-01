module

public import LeanEval.Ore.Lie.OmMinus2.Main
public import LeanEval.Ore.Lie.OmMinus2.Trv

/-!
# Ω⁻_{2m+2}(2): the instance interface

Candidate sets for the stabiliser chain and the final statement `ore_commutator_inst`, whose
hypotheses are all kernel-decidable statements about the explicit data.
-/

public section

namespace CFSG.LeanEval.Ore.OmM2

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

open CFSG.LeanEval.Ore.CertKitOm Equiv
open scoped commutatorElement

variable {m : ℕ} {D : CertData}

/-- Sum of the base vectors selected by the bits of `s` below `i`. -/
@[expose] def spv (P : PtsData m D.n) (b : ℕ → Fin D.n) (i s : ℕ) : V m :=
  (((List.range i).filter fun j => s.testBit j).map fun j => P.pts (b j)).sum

/-- Candidate images of the base point `b i` once `b 0, …, b (i-1)` are fixed. -/
@[expose] def cand (P : PtsData m D.n) (b : ℕ → Fin D.n) (i : ℕ) : Finset (Fin D.n) :=
  Finset.univ.filter fun w => (∀ j < i, pol m (P.pts w) (P.pts (b j)) = pol m (P.pts (b i)) (P.pts (b j))) ∧
    ∀ s < 2 ^ i, (P.pts w = spv P b i s ↔ P.pts (b i) = spv P b i s)

theorem mem_cand (P : PtsData m D.n) (b : ℕ → Fin D.n) (i : ℕ) (w : Fin D.n) :
    w ∈ cand P b i ↔
      (∀ j < i, pol m (P.pts w) (P.pts (b j)) = pol m (P.pts (b i)) (P.pts (b j))) ∧
        ∀ s < 2 ^ i, (P.pts w = spv P b i s ↔ P.pts (b i) = spv P b i s) := by
  unfold cand; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem spv_fixed (P : PtsData m D.n) (b : ℕ → Fin D.n) (i s : ℕ) (g : Orth m)
    (hg : ∀ j < i, P.rho g (b j) = b j) : g.1 (spv P b i s) = spv P b i s := by
  have hfix : ∀ j < i, g.1 (P.pts (b j)) = P.pts (b j) := by
    intro j hj; rw [← P.pts_rho, hg j hj]
  unfold spv
  have : ∀ L : List ℕ, (∀ j ∈ L, j < i) →
      g.1 ((L.map fun j => P.pts (b j)).sum) = (L.map fun j => P.pts (b j)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro hL
      simp only [List.map_cons, List.sum_cons, map_add]
      rw [hfix a (hL a (by simp)), ih (fun j hj => hL j (by simp [hj]))]
  apply this
  intro j hj
  exact List.mem_range.1 (List.mem_of_mem_filter hj)

theorem rho_mem_cand (P : PtsData m D.n) (b : ℕ → Fin D.n) (i : ℕ) (g : Orth m)
    (hg : ∀ j < i, P.rho g (b j) = b j) : P.rho g (b i) ∈ cand P b i := by
  rw [mem_cand]
  have hfix : ∀ j < i, g.1 (P.pts (b j)) = P.pts (b j) := by
    intro j hj; rw [← P.pts_rho, hg j hj]
  constructor
  · intro j hj
    rw [P.pts_rho]
    conv_lhs => rw [← hfix j hj]
    exact pol_orth g _ _
  · intro s _
    rw [P.pts_rho]
    have := spv_fixed P b i s g hg
    constructor
    · intro h
      apply g.1.injective
      rw [h, this]
    · intro h
      rw [h, this]

/-- Certificate criterion for Ore's statement in the commutator subgroup of `Orth m`, instantiated on a permutation model with a base, span check, orbit-product bound and explicit commutator words. -/
theorem ore_commutator_inst (P : PtsData m D.n)
    (k : ℕ) (b : ℕ → Fin D.n)
    (hspanChk : ∀ j : Idx m, ∃ s < 2 ^ k, spv P b k s = Pi.single j 1)
    (hprod : ∏ i ∈ Finset.range k, (cand P b i).card ≤ 2 * D.order)
    (wXA wYA wXB wYB : List (V m))
    (hXA : ∀ u ∈ wXA, Q2 m u = 1) (hYA : ∀ u ∈ wYA, Q2 m u = 1)
    (hXB : ∀ u ∈ wXB, Q2 m u = 1) (hYB : ∀ u ∈ wYB, Q2 m u = 1)
    (αA αB : Fin D.n → Fin D.n)
    (hαA : ∀ i, wordVec (wXA ++ wYA ++ wXA.reverse ++ wYA.reverse) (P.pts i) = P.pts (αA i))
    (hαB : ∀ i, wordVec (wXB ++ wYB ++ wXB.reverse ++ wYB.reverse) (P.pts i) = P.pts (αB i))
    (hmn : D.m ≤ D.n)
    (hCA : ∀ σ : Perm (Fin D.n), (∀ i, σ i = αA i) → D.E.PR D.CA σ)
    (hCAi : ∀ σ : Perm (Fin D.n), (∀ i, σ (αA i) = i) → D.E.PR D.CAi σ)
    (hCB : ∀ σ : Perm (Fin D.n), (∀ i, σ i = αB i) → D.E.PR D.CB σ)
    (hCBi : ∀ σ : Perm (Fin D.n), (∀ i, σ (αB i) = i) → D.E.PR D.CBi σ)
    (hlab : D.labInvOK = true) (hcov : D.coverOK = true) (hTs : D.TsOK = true)
    (hfx : D.fxOK = true) (hdec : D.decompOK = true)
    (hrep : (List.range D.K).all D.repOK = true) (hsum : D.sumOK = true)
    (hcls : ∀ k < D.K, D.classOK k = true)
    (hpair : ∀ j k, j < D.K → k < D.K → j < k → D.pairOK j k = true ∨ D.sepOK j k = true) :
    commutatorSet (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)) = Set.univ := by
  classical
  let XA : Orth m := (wXA.map (trv m)).prod
  let YA : Orth m := (wYA.map (trv m)).prod
  let XB : Orth m := (wXB.map (trv m)).prod
  let YB : Orth m := (wYB.map (trv m)).prod
  have hAw : (⁅XA, YA⁆ : Orth m) =
      ((wXA ++ wYA ++ wXA.reverse ++ wYA.reverse).map (trv m)).prod := by
    simp only [commutatorElement_def, XA, YA, prod_word_inv _ hXA, prod_word_inv _ hYA,
      List.map_append, List.prod_append, mul_assoc]
  have hBw : (⁅XB, YB⁆ : Orth m) =
      ((wXB ++ wYB ++ wXB.reverse ++ wYB.reverse).map (trv m)).prod := by
    simp only [commutatorElement_def, XB, YB, prod_word_inv _ hXB, prod_word_inv _ hYB,
      List.map_append, List.prod_append, mul_assoc]
  have hAall : ∀ u ∈ wXA ++ wYA ++ wXA.reverse ++ wYA.reverse, Q2 m u = 1 := by
    intro u hu
    simp only [List.mem_append, List.mem_reverse] at hu
    rcases hu with ((h | h) | h) | h
    exacts [hXA u h, hYA u h, hXA u h, hYA u h]
  have hBall : ∀ u ∈ wXB ++ wYB ++ wXB.reverse ++ wYB.reverse, Q2 m u = 1 := by
    intro u hu
    simp only [List.mem_append, List.mem_reverse] at hu
    rcases hu with ((h | h) | h) | h
    exacts [hXB u h, hYB u h, hXB u h, hYB u h]
  have hrA : ∀ i, P.rho ⁅XA, YA⁆ i = αA i := by
    intro i
    apply P.inj
    rw [P.pts_rho, hAw, prod_word_apply _ hAall, hαA]
  have hrB : ∀ i, P.rho ⁅XB, YB⁆ i = αB i := by
    intro i
    apply P.inj
    rw [P.pts_rho, hBw, prod_word_apply _ hBall, hαB]
  refine ore_commutator_of_certs P k b (cand P b) (fun i _ g hg => rho_mem_cand P b i g hg) ?_
    hprod ⁅XA, YA⁆ ⁅XB, YB⁆
    (Subgroup.commutator_mem_commutator XA.2 YA.2) (Subgroup.commutator_mem_commutator XB.2 YB.2)
    hmn (hCA _ hrA) (hCAi _ ?_) (hCB _ hrB) (hCBi _ ?_) hlab hcov hTs hfx hdec hrep hsum hcls hpair
  · intro j
    obtain ⟨s, -, hs⟩ := hspanChk j
    refine ⟨(List.range k).filter fun j => s.testBit j, ?_, hs⟩
    intro i hi
    exact List.mem_range.1 (List.mem_of_mem_filter hi)
  · intro i
    show (P.rho ⁅XA, YA⁆)⁻¹ (αA i) = i
    rw [← hrA i]; exact Equiv.symm_apply_apply _ _
  · intro i
    show (P.rho ⁅XB, YB⁆)⁻¹ (αB i) = i
    rw [← hrB i]; exact Equiv.symm_apply_apply _ _

end CFSG.LeanEval.Ore.OmM2

module

public import LeanEval.Ore.Lie.ReeF4.Coord.MulMain
public import CFSG.LieType.Chevalley.GraphFixedHighestRoot
public import CFSG.LieType.Chevalley.ExceptionalFieldFourCoverLifts
public import CFSG.LieType.Ree.LargeReeInvolutionTCentralizerBruhat

/-!
# P5: conjugation of `radS`/`radA` by `Y_S`/`Y_A` in coordinates (certificate infrastructure)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.LieType.Ree CFSG.LieType.Ree.LargeReeInvolution CFSG.Blueprint.Chevalley
  CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps CFSG.LieType.Ree.ReeTag

variable {K : Type} [Field K] [CharP K 2]

/-- Permute the root labels of a word by a table (indexed by `r - 24`); zero factors dropped. -/
@[expose] def permWordF (perm : List ℕ) (w : Word) : Word :=
  (w.filter fun f => !f.2.isEmpty).map fun f => (perm.getD (f.1 - 24) 0, f.2)

theorem wordEval_conj (ξ : ℕ → K) (w₀ : WeylGroup F4.tag) (perm : List ℕ) :
    ∀ W : Word, (∀ f ∈ W, 24 ≤ f.1 ∧ f.1 ≤ 47 ∧ (f.2 ≠ [] →
      orbitCertRoot F4.tag (perm.getD (f.1 - 24) 0) = w₀ • orbitCertRoot F4.tag f.1)) →
      canonicalRep (coxeterSystem F4.tag) K w₀ * wordEval K ξ W *
        (canonicalRep (coxeterSystem F4.tag) K w₀)⁻¹ = wordEval K ξ (permWordF perm W) := by
  intro W
  induction W with
  | nil => intro _; simp [permWordF, wordEval_nil]
  | cons f W ih =>
    intro h
    have ih' := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have e : ∀ c a b : ModGL F4.tag K, c * (a * b) * c⁻¹ = (c * a * c⁻¹) * (c * b * c⁻¹) :=
      fun c a b => by group
    rw [wordEval_cons, e, ih']
    obtain ⟨h1, h2, h3⟩ := h f List.mem_cons_self
    by_cases hp : f.2 = []
    · have hz : polyEval ξ f.2 = 0 := by rw [hp, polyEval_nil]
      simp [permWordF, List.filter_cons, hp, hz, pinnedX_zero, wordEval_nil]
      rw [polyEval_nil, pinnedX_zero]
    · have hr := (sylowRoot_pos h1 h2).1
      rw [canonicalRep_mul_pinnedX_mul_inv_of_two CharTwo.two_eq_zero w₀ hr, ← h3 hp]
      have : permWordF perm (f :: W) = (perm.getD (f.1 - 24) 0, f.2) :: permWordF perm W := by
        simp [permWordF, List.filter_cons, hp]
      rw [this, wordEval_cons]

theorem wordEval_inv (ξ : ℕ → K) : ∀ W : Word, (wordEval K ξ W)⁻¹ = wordEval K ξ W.reverse := by
  intro W
  induction W with
  | nil => simp [wordEval_nil]
  | cons f W ih =>
    rw [wordEval_cons, mul_inv_rev, ih, List.reverse_cons, wordEval_append, ExceptionalCover.pinnedX_inv_charTwo]
    simp [wordEval_cons, wordEval_nil]

/-- Drop the monomials containing a variable of `zs` (variables known to evaluate to `0`). -/
@[expose] def dropPoly (zs : List ℕ) (p : Poly) : Poly :=
  p.filter fun m => !(m.any fun v => zs.contains v)

@[expose] def dropWord (zs : List ℕ) (w : Word) : Word :=
  (w.map fun f => (f.1, dropPoly zs f.2)).filter fun f => !f.2.isEmpty

theorem polyEval_dropPoly (ξ : ℕ → K) (zs : List ℕ) (hz : ∀ v ∈ zs, ξ v = 0) :
    ∀ p : Poly, polyEval ξ (dropPoly zs p) = polyEval ξ p := by
  intro p
  induction p with
  | nil => simp [dropPoly]
  | cons m p ih =>
    have ih' : polyEval ξ (p.filter fun m => !(m.any fun v => zs.contains v)) = polyEval ξ p := ih
    by_cases h : m.any (fun v => zs.contains v) = true
    · obtain ⟨v, hv, hzv⟩ := List.any_eq_true.1 h
      have h0 : monoEval ξ m = 0 := by
        unfold monoEval
        exact List.prod_eq_zero (List.mem_map.2 ⟨v, hv, hz v (List.contains_iff_mem.1 hzv)⟩)
      simp only [dropPoly, List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false] at ih' ⊢
      rw [ih', polyEval_cons, h0, zero_add]
    · simp only [dropPoly, List.filter_cons, h, Bool.not_false, if_true] at ih' ⊢
      rw [polyEval_cons, polyEval_cons, ih']

theorem wordEval_dropWord (ξ : ℕ → K) (zs : List ℕ) (hz : ∀ v ∈ zs, ξ v = 0) :
    ∀ W : Word, wordEval K ξ (dropWord zs W) = wordEval K ξ W := by
  intro W
  induction W with
  | nil => simp [dropWord, wordEval_nil]
  | cons f W ih =>
    have ih' : wordEval K ξ ((W.map fun f => (f.1, dropPoly zs f.2)).filter fun f => !f.2.isEmpty) =
        wordEval K ξ W := ih
    rw [wordEval_cons, ← ih']
    by_cases hp : (dropPoly zs f.2).isEmpty = true
    · have hz0 : polyEval ξ f.2 = 0 := by
        rw [← polyEval_dropPoly ξ zs hz, List.isEmpty_iff.1 hp, polyEval_nil]
      simp [dropWord, List.filter_cons, hp, hz0, pinnedX_zero]
    · simp [dropWord, List.filter_cons, hp, wordEval_cons, polyEval_dropPoly ξ zs hz]

theorem wordEval_eq_posWord {n : ℕ} {W : Word} {T : List Poly}
    (h : collectCheck n W T = true) (ξ : ℕ → K) :
    wordEval K ξ W = wordEval K ξ (posWord 24 T) := by
  simp only [collectCheck, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, beq_iff_eq,
    Nat.beq_eq] at h
  obtain ⟨⟨hw, hT⟩, hc⟩ := h
  have h1 := wordEval_collect ξ n [] W (by simp) hw
  rw [List.reverse_nil, List.nil_append, hc, wordEval_filter] at h1
  exact h1.symm

end CFSG.LeanEval.Ore.Ree4

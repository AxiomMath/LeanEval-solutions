module

public import LeanEval.Ore.Lie.ExcSmall.LeviCT
public import CFSG.LieType.Chevalley.AllRootWeylConjugation
public import CFSG.LieType.Chevalley.A2Commutator
public import CFSG.LieType.Chevalley.RootCommutator
public import CFSG.HardMathSupport.Foote.Proving.RootStringOne

/-!
# Recovering the signs: `ψ (transvection i k c) = pinnedX (pathRoot i k) (ε * c)`
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial CFSG.LieType.Steinberg.Adjoint
open scoped MatrixGroups commutatorElement

variable {τ : Tag} {K : Type} [Field K]

theorem allRootWeylSign_pm {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) (i : Fin τ.rank) :
    allRootWeylSign τ i α = 1 ∨ allRootWeylSign τ i α = -1 := by
  have h := allRootWeylSign_eq hα i
  set F := rootOperatorFamily τ
  have h1 := F.pinnedFamilySign_eq α
  have h2 := F.sign_eq i ⟨α, hα⟩
  have h3 := F.pinnedFamilySign_eq (reflect τ i α)
  rw [h]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp [h1, h2, h3]

/-- the commutator of the positive simple root elements of an adjacent pair -/
theorem simple_pos_comm {a b : Fin τ.rank} (hab : τ.cartan a b = -1) (hba : τ.cartan b a = -1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ c d : K,
      ⁅xUnit τ K a c, xUnit τ K b d⁆ =
        pinnedX τ K (Pi.single b 1 + Pi.single a 1) ((s : K) * (c * d)) := by
  have hroot := isRoot_single τ b
  refine ⟨allRootWeylSign τ a (Pi.single b 1), allRootWeylSign_pm hroot a, fun c d => ?_⟩
  rw [(a2_simple_root_commutatorElement K hab hba c d).1, ← pinnedX_single,
    weylElt_one_mul_pinnedX_mul_inv K a hroot]
  congr 1
  unfold reflect
  ext j
  simp [hab, Pi.single_apply]

/-- the commutator of the negative simple root elements of an adjacent pair -/
theorem simple_neg_comm {a b : Fin τ.rank} (hab : τ.cartan a b = -1) (hba : τ.cartan b a = -1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ c d : K,
      ⁅yUnit τ K a c, yUnit τ K b d⁆ =
        pinnedX τ K (-Pi.single b 1 + -Pi.single a 1) ((s : K) * (c * d)) := by
  have hroot := isRoot_neg_single τ b
  refine ⟨-allRootWeylSign τ a (-Pi.single b 1), ?_, fun c d => ?_⟩
  · rcases allRootWeylSign_pm hroot a with h | h <;> simp [h]
  · rw [(a2_simple_root_commutatorElement K hab hba c d).2, ← pinnedX_neg_single,
      weylElt_one_mul_pinnedX_mul_inv K a hroot]
    congr 1
    · unfold reflect
      ext j
      simp [hab, Pi.single_apply]
      split_ifs <;> simp_all
    · push_cast; ring


section Good

variable {m : ℕ} (ψ : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K)
  (node : Fin m → Fin τ.rank)

/-- `ψ` maps the `(i,k)`-transvections to `pinnedX (pathRoot i k)` up to a sign -/
@[expose] def Good (i k : Fin (m + 1)) : Prop :=
  ∀ hik : i ≠ k, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ c : K,
    ψ (Matrix.SpecialLinearGroup.transvection hik c) = pinnedX τ K (pathRoot node i k) ((s : K) * c)

variable {ψ node}

theorem good_step {i j k : Fin (m + 1)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : Good ψ node i j) (h2 : Good ψ node j k)
    (hC : ∃ C : ℤ, (C = 1 ∨ C = -1) ∧ ∀ c d : K,
      ⁅pinnedX τ K (pathRoot node i j) c, pinnedX τ K (pathRoot node j k) d⁆ =
        pinnedX τ K (pathRoot node i k) ((C : K) * (c * d))) :
    Good ψ node i k := by
  intro _
  obtain ⟨s1, hs1, e1⟩ := h1 hij
  obtain ⟨s2, hs2, e2⟩ := h2 hjk
  obtain ⟨C, hC1, hCe⟩ := hC
  refine ⟨C * s1 * s2, ?_, fun c => ?_⟩
  · rcases hC1 with h | h <;> rcases hs1 with h' | h' <;> rcases hs2 with h'' | h'' <;>
      simp [h, h', h'']
  · have key := Matrix.SpecialLinearGroup.commutatorElement_transvection hij hjk hik c (1 : K)
    rw [mul_one] at key
    rw [← key, map_commutatorElement, e1, e2, hCe]
    congr 1
    push_cast
    ring

theorem pathRoot_adj_pos (node : Fin m → Fin τ.rank) (k : Fin m) :
    pathRoot node k.castSucc k.succ = Pi.single (node k) 1 := by
  classical
  have := Spath_single node k.2
  unfold Spath at this
  simpa [pathRoot, Fin.castSucc_lt_succ, Fin.val_succ] using this

theorem pathRoot_adj_neg (node : Fin m → Fin τ.rank) (k : Fin m) :
    pathRoot node k.succ k.castSucc = -Pi.single (node k) 1 := by
  rw [pathRoot_neg node (Fin.castSucc_lt_succ (i := k)).ne, pathRoot_adj_pos]

theorem pathRoot_add (node : Fin m → Fin τ.rank) (i j k : Fin (m + 1)) :
    pathRoot node i j + pathRoot node j k = pathRoot node i k := by
  rw [pathRoot_eq_sub, pathRoot_eq_sub, pathRoot_eq_sub]
  abel

theorem good_adjU (hψ : ∀ (i : Fin m) (A : SL(2, K)),
    ψ (CFSG.ClassicalInvolution.WeakCT.blockSL2 K m i A) = simpleRootSL2 τ K (node i) A)
    (k : Fin m) : Good ψ node k.castSucc k.succ := by
  intro hik
  refine ⟨1, Or.inl rfl, fun c => ?_⟩
  rw [← CFSG.ClassicalInvolution.WeakCT.blockSL2_transvection_up k c, hψ,
    ← sl2Upper_eq_transvection, pathRoot_adj_pos, pinnedX_single]
  rw [Int.cast_one, one_mul]
  exact simpleRootSL2_uSL (τ := τ) (K := K) (node k) c

theorem good_adjD (hψ : ∀ (i : Fin m) (A : SL(2, K)),
    ψ (CFSG.ClassicalInvolution.WeakCT.blockSL2 K m i A) = simpleRootSL2 τ K (node i) A)
    (k : Fin m) : Good ψ node k.succ k.castSucc := by
  intro hik
  refine ⟨1, Or.inl rfl, fun c => ?_⟩
  rw [← CFSG.ClassicalInvolution.WeakCT.blockSL2_transvection_down k c, hψ,
    ← sl2Lower_eq_transvection, pathRoot_adj_neg, pinnedX_neg_single]
  rw [Int.cast_one, one_mul]
  exact simpleRootSL2_vSL (τ := τ) (K := K) (node k) c

end Good

end CFSG.LeanEval.Ore.ExcSmall

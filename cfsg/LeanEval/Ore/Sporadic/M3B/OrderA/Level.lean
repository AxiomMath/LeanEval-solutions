module

public import LeanEval.Ore.Sporadic.M3B.OrderA.TreeSpec
public import LeanEval.Ore.Sporadic.M3B.OrderA.LB
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# M-3B P9: one level of the chain

`level_lb`: if the packed tree check `goT` succeeds on letters `xs ∈ K`, and `S ≤ K` fixes `v0`,
then `(c + 1) * |S| ≤ |K|`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

variable {D p d : ℕ} [NeZero p]

/-- the initial state -/
@[expose] def initSt (D p d : ℕ) (v0 : Fin d → ZMod p) : St :=
  ([], cV D v0, mset 0 (ixN D p d (cV D v0)), 1)

theorem tree_exists (hp : p ≤ D) (hD : d * (p * p) < D) (K : Subgroup (GL (Fin d) (ZMod p)))
    (m : ℕ) (xs : ℕ → GL (Fin d) (ZMod p)) (hx : ∀ l < m, xs l ∈ K) (letM : List ℕ)
    (hlet : ∀ l < m, letM.getD l 0 = cM D ((xs l : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)))
    (v0 : Fin d → ZMod p)
    (chunks : List (ℕ × ℕ × Option St))
    (hrun : (runChunks D p d letM m chunks (initSt D p d v0)).isSome = true) :
    ∃ h : Fin ((chunks.map (·.1)).sum + 1) → GL (Fin d) (ZMod p), (∀ k, h k ∈ K) ∧
      Function.Injective fun k => ((h k : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)).mulVec v0 := by
  have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hD
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.1 hrun
  obtain ⟨ks, hinvk, hlen, htake⟩ := runChunks_spec hp hD m letM
    (fun l => ((xs l : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p))) hlet chunks
    (initSt D p d v0) S' [v0]
    (by
      unfold Inv
      refine ⟨rfl, ?_, ?_, ?_, by simp, by
        intro k hk hk0; simp [initSt] at hk; omega⟩
      · intro q hq
        simp only [initSt] at hq ⊢
        have : q = 0 := by omega
        subst this
        simp only [vecAt, Nat.zero_div, show ¬ (0 < 1 / 256) by omega, if_false, Nat.zero_mod,
          List.getD_cons_zero]
        unfold digit
        simp [Nat.mod_eq_of_lt (cV_lt D hp hD0 v0)]
      · simpa [initSt] using cV_lt D hp hD0 v0
      · intro i
        simp only [initSt]
        rw [mtest_init]
        simp) hS'
  unfold Inv at hinvk
  obtain ⟨hlen0, hI, hcur, hM, hnd, htree⟩ := hinvk
  have h0 : ks.getD 0 0 = v0 := by
    have : ks.take 1 = [v0] := htake
    cases ks with
    | nil => simp at this
    | cons a t => simp at this; simp [this]
  have hlenk : ks.length = (chunks.map (·.1)).sum + 1 := by simpa [add_comm] using hlen
  have key : ∀ k, k < (chunks.map (·.1)).sum + 1 →
      ∃ g ∈ K, (g : Matrix (Fin d) (Fin d) (ZMod p)).mulVec v0 = ks.getD k 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨1, K.one_mem, by rw [Units.val_one, Matrix.one_mulVec, h0]⟩
      · obtain ⟨l, hl, q, hq, e⟩ := htree k (by omega) (by omega)
        obtain ⟨g, hg, eg⟩ := ih q hq (by omega)
        refine ⟨xs l * g, K.mul_mem (hx l hl) hg, ?_⟩
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, eg, e]
  choose! h hK he using key
  refine ⟨fun k => h k, fun k => hK k (by omega), ?_⟩
  intro k l hkl
  have hkl' := hkl
  simp only [he k (by omega), he l (by omega)] at hkl'
  have hk : k.val < ks.length := by omega
  have hl : l.val < ks.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hl] at hkl'
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 (by simpa using hkl'))

theorem level_lb (hp : p ≤ D) (hD : d * (p * p) < D) (K S : Subgroup (GL (Fin d) (ZMod p)))
    [Finite K] (hSK : S ≤ K) (m : ℕ) (xs : ℕ → GL (Fin d) (ZMod p)) (hx : ∀ l < m, xs l ∈ K)
    (letM : List ℕ)
    (hlet : ∀ l < m, letM.getD l 0 = cM D ((xs l : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)))
    (v0 : Fin d → ZMod p) (hS : ∀ σ ∈ S, ((σ : GL (Fin d) (ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p)).mulVec v0 = v0)
    (chunks : List (ℕ × ℕ × Option St))
    (hrun : (runChunks D p d letM m chunks (initSt D p d v0)).isSome = true) :
    ((chunks.map (·.1)).sum + 1) * Nat.card S ≤ Nat.card K := by
  obtain ⟨h, hK, hinj⟩ := tree_exists hp hD K m xs hx letM hlet v0 chunks hrun
  refine card_lb K S hSK (fun g : GL (Fin d) (ZMod p) => (g : Matrix (Fin d) (Fin d) (ZMod p)).mulVec v0)
    (fun g σ hσ => ?_) ((chunks.map (·.1)).sum + 1) h hK hinj
  simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hS σ hσ]

end CFSG.LeanEval.Ore.M3B

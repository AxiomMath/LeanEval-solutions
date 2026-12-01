module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredFw
public import LeanEval.Ore.Sporadic.BD.B3BP.HCardUImg

/-!
# Assembly for the `Dred` leaf: from tree certificates to `exists_conj_repD`

`H = C_{ρ(H0)}(y1)` has order `≤ 2^14·3^4·5`; the orbit of `repA k` under `H` (tree certificate,
`tree_orbit`) bounds `|C_H(repA k)|`; a tree certificate for `C_H(repA k)` lists it completely; a
conjugator table finishes (`dred_of_cert`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3

/-- inverse word -/
def dinv (w : List ℤ) : List ℤ := w.reverse.map (fun l => -l)

/-- step of the subgroup tree: right multiplication by a generator -/
def stepKC (gc : List ℕ) (x l : ℕ) : ℕ := mm x (gc.getD l 0)

/-- step of the orbit tree: conjugation by a generator -/
def stepOC (gc gi : List ℕ) (x l : ℕ) : ℕ := mm (mm (gc.getD l 0) x) (gi.getD l 0)

/-- code of `x^(2^m)` -/
def sqIter : ℕ → ℕ → ℕ
  | x, 0 => x
  | x, m + 1 => sqIter (mm x x) m

/-- code of `repD i` -/
def cRep (i : ℕ) : ℕ := if i = 2 then Wc wD4 else Wc wY1

/-- generators of `H = C(y1)` -/
def GenH (wH : List (List ℤ)) (gc gi : List ℕ) : Prop :=
  gc.length = wH.length ∧ gi.length = wH.length ∧
  ∀ l < wH.length, gc.getD l 0 = Wc (wH.getD l []) ∧ gi.getD l 0 = Wc (dinv (wH.getD l [])) ∧ letterOk (wH.getD l []) ∧ letterOk (dinv (wH.getD l [])) ∧
    mm (Wc (wH.getD l [])) (Wc wY1) = mm (Wc wY1) (Wc (wH.getD l [])) ∧
    mm (Wc (wH.getD l [])) (Wc (dinv (wH.getD l []))) = cId

instance (wH : List (List ℤ)) (gc gi : List ℕ) : Decidable (GenH wH gc gi) := by unfold GenH; infer_instance

/-- generators of `C_H(A)` -/
def GenK (wK : List (List ℤ)) (wA : List ℤ) (gk : List ℕ) : Prop :=
  gk.length = wK.length ∧
  ∀ l < wK.length, gk.getD l 0 = Wc (wK.getD l []) ∧ letterOk (wK.getD l []) ∧
    mm (Wc (wK.getD l [])) (Wc wY1) = mm (Wc wY1) (Wc (wK.getD l [])) ∧
    mm (Wc (wK.getD l [])) (Wc wA) = mm (Wc wA) (Wc (wK.getD l []))

instance (wK : List (List ℤ)) (wA : List ℤ) (gk : List ℕ) : Decidable (GenK wK wA gk) := by
  unfold GenK; infer_instance

/-- facts on the fixed words -/
def RepsOk : Prop :=
  letterOk wY1 ∧ letterOk wD4 ∧ Wc wY1 ≠ cId ∧ ∀ i < 5, cRep i = cMat ((repD i : GL (Fin 12) (ZMod 3)) : Mat)

theorem Wg_inv_eq {w : List ℤ} (h1 : letterOk w) (h2 : letterOk (dinv w))
    (h : mm (Wc w) (Wc (dinv w)) = cId) : (Wg w)⁻¹ = Wg (dinv w) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  apply cMat_inj
  rw [Units.val_mul, cMat_mul, cMat_Wg _ h1, cMat_Wg _ h2, h, Units.val_one, cId_ok]

theorem Wg_comm {w v : List ℤ} (h1 : letterOk w) (h2 : letterOk v)
    (h : mm (Wc w) (Wc v) = mm (Wc v) (Wc w)) : Wg w * Wg v = Wg v * Wg w := by
  apply Units.ext
  apply cMat_inj
  rw [Units.val_mul, Units.val_mul, cMat_mul, cMat_mul, cMat_Wg _ h1, cMat_Wg _ h2, h]

theorem gen_range_mem (w : List ℤ) : Wg w ∈ rhoH0.range := by
  have hgens := CFSG.LeanEval.Ore.M3B.gen_mem_range
  exact Wg_mem _ (hgens _ (by simp)) (hgens _ (by simp)) (hgens _ (by simp)) w

theorem cMat_sqIter (m : ℕ) : ∀ D : GLt, cMat ((D ^ 2 ^ m : GLt) : Mat) = sqIter (cMat (D : Mat)) m := by
  induction m with
  | zero => intro D; simp [sqIter]
  | succ m ih =>
    intro D
    have : D ^ 2 ^ (m + 1) = (D * D) ^ 2 ^ m := by
      rw [pow_succ', pow_mul, sq]
    rw [this, ih, sqIter, Units.val_mul, cMat_mul]

theorem y1_ne_one (h : RepsOk) : y1 ≠ 1 := by
  intro e
  apply h.2.2.1
  have : cMat ((y1 : GLt) : Mat) = Wc wY1 := cMat_Wg _ h.1
  rw [← this, e, Units.val_one, cId_ok]

/-- orbit counting: `N` distinct conjugates of `A` under `Hy` -/
theorem tree_orbit {Hy' : Subgroup GLt} {A : GLt} {wH : List (List ℤ)} {N : ℕ}
    {gc gi : List ℕ} {E par lab perm : ℕ → ℕ}
    (hmem : ∀ l < wH.length, Wg (wH.getD l []) ∈ Hy') (hG : GenH wH gc gi)
    (h : TreeChk (cMat (A : Mat)) (stepOC gc gi) wH.length N E par lab perm) :
    N * Nat.card ↥(Hy' ⊓ Subgroup.centralizer {A}) ≤ Nat.card Hy' := by
  obtain ⟨g, hgQ, hgc, hginj⟩ := tree_inj
    (Q := fun y : GLt => ∃ c ∈ Hy', y = c * A * c⁻¹)
    (stepF := fun y l => Wg (wH.getD l []) * y * Wg (dinv (wH.getD l [])))
    (stepC := stepOC gc gi) (r := cMat (A : Mat)) (nl := wH.length) (N := N)
    ⟨A, ⟨1, Hy'.one_mem, by simp⟩, rfl⟩
    (by
      rintro l hl y ⟨c, hc, hy⟩
      obtain ⟨hc1, hc2, hl1, hl2, -, hl4⟩ := hG.2.2 l hl
      refine ⟨⟨Wg (wH.getD l []) * c, Hy'.mul_mem (hmem l hl) hc, ?_⟩, ?_⟩
      · rw [hy, ← Wg_inv_eq hl1 hl2 hl4]; group
      · rw [Units.val_mul, Units.val_mul, cMat_mul, cMat_mul, cMat_Wg _ hl1, cMat_Wg _ hl2]
        rw [stepOC, hc1, hc2])
    h
  choose c hcH hcg using hgQ
  let F : Fin N × ↥(Hy' ⊓ Subgroup.centralizer {A}) → ↥Hy' := fun p =>
    ⟨c p.1 * p.2.1, Hy'.mul_mem (hcH p.1) (Subgroup.mem_inf.1 p.2.2).1⟩
  have hinj : Function.Injective F := by
    intro p q hpq
    have hEq : c p.1 * p.2.1 = c q.1 * q.2.1 := congrArg Subtype.val hpq
    have hc1 : Commute p.2.1 A :=
      Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 p.2.2).2
    have hc2 : Commute q.2.1 A :=
      Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 q.2.2).2
    have hu : (c q.1)⁻¹ * c p.1 = q.2.1 * p.2.1⁻¹ := by
      calc (c q.1)⁻¹ * c p.1 = (c q.1)⁻¹ * (c p.1 * p.2.1) * p.2.1⁻¹ := by group
        _ = (c q.1)⁻¹ * (c q.1 * q.2.1) * p.2.1⁻¹ := by rw [hEq]
        _ = q.2.1 * p.2.1⁻¹ := by group
    have hcu : Commute ((c q.1)⁻¹ * c p.1) A := by
      rw [hu]; exact Commute.mul_left hc2 hc1.inv_left
    have hgg : g p.1 = g q.1 := by
      rw [hcg p.1, hcg q.1]
      calc c p.1 * A * (c p.1)⁻¹
          = c q.1 * (((c q.1)⁻¹ * c p.1) * A * ((c q.1)⁻¹ * c p.1)⁻¹) * (c q.1)⁻¹ := by group
        _ = c q.1 * A * (c q.1)⁻¹ := by rw [hcu.mul_inv_cancel]
    have h1 : p.1 = q.1 := hginj hgg
    have h2 : p.2.1 = q.2.1 := by rw [h1] at hEq; exact mul_left_cancel hEq
    exact Prod.ext h1 (Subtype.ext h2)
  have := Nat.card_le_card_of_injective F hinj
  simpa [Nat.card_prod] using this

end CFSG.LeanEval.Ore.M

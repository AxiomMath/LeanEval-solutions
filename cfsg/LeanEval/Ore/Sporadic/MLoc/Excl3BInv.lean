module

public import LeanEval.Ore.Sporadic.MLoc.Excl3B
public import LeanEval.Ore.Sporadic.M3W.Facts
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBElem

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated (Gmat)
open CFSG.AGLEmbedding.Norton.MON5_7 (tbw tbq)
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.LeanEval.Ore.M3W

theorem emul_fst' {n : ℕ} (B : Fin n → Fin n → ZMod 3) (x y : Elt n) :
    (emul B x y).1 = x.1 + y.1 := rfl

theorem epow_fst' {n : ℕ} (B : Fin n → Fin n → ZMod 3) (x : Elt n) (k : ℕ) :
    (epow B x k).1 = k • x.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [epow, emul_fst', ih, succ_nsmul]

theorem foldl_fst' {n : ℕ} (B : Fin n → Fin n → ZMod 3) (l : List (Elt n)) :
    ∀ a : Elt n, (l.foldl (emul B) a).1 = a.1 + (l.map Prod.fst).sum := by
  induction l with
  | nil => intro a; simp
  | cons x l ih => intro a; rw [List.foldl_cons, ih, emul_fst']; simp [add_assoc]

theorem subst_fst' {n : ℕ} (B : Fin n → Fin n → ZMod 3) (D : ActD n) (x : Elt n) :
    (subst B D x).1 = ∑ i, ((x.1 i).val) • (D.1 i).1 := by
  unfold subst
  rw [emul_fst']
  show (eprod B _).1 + _ = _
  rw [eprod, foldl_fst', List.map_ofFn, List.sum_ofFn]
  simp [eone, epow_fst']

/-- the action of `w3G` on `QQ` in `IsAct` form -/
@[expose] noncomputable def Dw : ActD 12 :=
  (fun i => emul tbSys.B (epow tbSys.B (Pi.single i 1, 0) 2) (0, (cW i : ZMod 3)), 1)

theorem w3G_isAct : IsAct tbSys w3G Dw := by
  refine ⟨fun i => ?_, ?_⟩
  · have hc : ((cW i : ℕ) : ZMod 3).val = cW i := by fin_cases i <;> decide
    show w3G⁻¹ * tbq i * w3G = tbSys.nf (emul tbSys.B (epow tbSys.B (Pi.single i 1, 0) 2) _)
    rw [← Sys.nf_mul tbSys_good, Sys.nf_epow tbSys_good, tbSys_nf_single, tbSys_nf_zero, hc]
    exact w3G_conj i
  · show w3G⁻¹ * tbSys.z * w3G = tbSys.z ^ (1 : ZMod 3).val
    rw [ZMod.val_one, pow_one, w3G_inv]
    show w3G * tbw * w3G = tbw
    rw [w3G_comm, mul_assoc, w3G_mul_self, mul_one]

theorem w3G_inverts_QQ (r : Gmat) (hr : r ∈ QQ) :
    w3G * r * w3G⁻¹ * r ∈ Subgroup.zpowers tbw := by
  obtain ⟨x, rfl⟩ := exists_nf_of_mem hr
  have h1 : w3G⁻¹ * tbSys.nf x * w3G = tbSys.nf (subst tbSys.B Dw x) :=
    (w3G_isAct).conj_nf tbSys_good x
  have e : w3G * tbSys.nf x * w3G⁻¹ = w3G⁻¹ * tbSys.nf x * w3G := by rw [w3G_inv]
  rw [e, h1, Sys.nf_mul tbSys_good]
  have hfst : (emul tbSys.B (subst tbSys.B Dw x) x).1 = 0 := by
    rw [emul_fst', subst_fst']
    funext j
    simp only [Dw, emul_fst', epow_fst', Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
      Pi.single_apply, Pi.zero_apply, add_zero, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    generalize x.1 j = a
    revert a
    decide
  rw [nf_zero_fst _ hfst]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

/-- `ThreeBInv` follows from `ThreeBCore` and the certified involution `w3G`. -/
theorem threeBInv_of_core (hcore : ThreeBCore) : ThreeBInv := by
  obtain ⟨h1, -⟩ := hcore
  refine ⟨w3G, orderOf_w3G, w3G_comm, fun r hr => ?_⟩
  have hmem : (r : Gmat) ∈ ((CFSG.pCore 3 (Subgroup.centralizer ({tbw} : Set Gmat))).map
      (Subgroup.centralizer ({tbw} : Set Gmat)).subtype) := ⟨r, hr, rfl⟩
  rw [h1] at hmem
  exact w3G_inverts_QQ _ hmem

end CFSG.LeanEval.Ore.M

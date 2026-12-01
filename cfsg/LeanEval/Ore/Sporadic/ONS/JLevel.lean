module

public import LeanEval.Ore.Sporadic.ONS.Scan
public import LeanEval.Ore.Sporadic.CertKitBig.NonConj

/-!
# O'Nan: statements on the corpus matrix group `J`

A path code `cs` determines the element `repJ cs : J` (a product of Schreier-tree transversals,
i.e. an explicit word in the generators `ga`, `gb` via the corpus SLP letters); `ρ (repJ cs)` is the
permutation `onPath.perm cs`.
-/

set_option maxRecDepth 20000

public noncomputable section

namespace CFSG.LeanEval.Ore.ONS

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.ON CFSG.Sporadic.ON.Native

@[expose] noncomputable def letterJ (a : PA) : J := if a.1 then (tauG a.2.1 a.2.2)⁻¹ else tauG a.2.1 a.2.2

/-- the element of `J` given by a path code -/
@[expose] noncomputable def repJ (cs : List PA) : J := (cs.map letterJ).prod

theorem ρ_letterJ (a : PA) : ρ (letterJ a) = onPath.letter a := by
  unfold letterJ PathData.letter
  split_ifs
  · rw [map_inv]; rfl
  · rfl

theorem ρ_repJ (cs : List PA) : ρ (repJ cs) = onPath.perm cs := by
  unfold repJ PathData.perm
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => ρ_letterJ a

theorem JequivGp_repJ {cs : List PA} (hv : onPath.Valid cs) :
    JequivGp (repJ cs) = ⟨onPath.perm cs, valid_perm_mem hv⟩ := by
  apply Subtype.ext
  have e : ((JequivGp (repJ cs) : Gp) : Perm (Fin nPts)) = ρ (repJ cs) := by
    first | rfl | simp [JequivGp] | exact MonoidHom.ofInjective_apply ρ_injective
  exact e.trans (ρ_repJ cs)

/-- **Centraliser bound in `J`.** -/
theorem cent_J_le (cs : List PA) (A0 : List ℕ) (e1 e2 : ℕ) (hv : validB cs = true)
    (hi1 : (fun w => onPath.ev cs w)^[e1] 0 = 1) (hi2 : (fun w => onPath.ev cs w)^[e2] 0 = 2)
    (hscan : ∀ k, k < CertificateChecks.KernelSpor.ONC.TCNT 0 → scanB (frcE e1 e2) cs A0 k = true)
    (h1 : ∀ t ∈ forcedTs onPath cs (frcE e1 e2) posT 1 [],
      onPath.ev t 1 ∈ [1] ∨ (cfgF (frcE e1 e2) cs cs).condK 1 [] t = false ∨
        (cfgF (frcE e1 e2) cs cs).sub (3 - 1 - 1) (1 + 1) t = 0)
    (h2 : ∀ t ∈ forcedTs onPath cs (frcE e1 e2) posT 2 [],
      onPath.ev t 2 ∈ [2] ∨ (cfgF (frcE e1 e2) cs cs).condK 2 [] t = false ∨
        (cfgF (frcE e1 e2) cs cs).sub (3 - 1 - 2) (2 + 1) t = 0) :
    Nat.card (Subgroup.centralizer ({repJ cs} : Set J)) ≤ A0.length := by
  have hv' := valid_of_validB hv
  refine le_trans ?_ (on_cent_le_scan cs A0 e1 e2 hv hi1 hi2 hscan h1 h2)
  let f : Subgroup.centralizer ({repJ cs} : Set J) →
      Subgroup.centralizer ({(⟨onPath.perm cs, valid_perm_mem hv'⟩ : Gp)} : Set Gp) :=
    fun c => ⟨JequivGp c.1, by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have hc := Subgroup.mem_centralizer_iff.1 c.2 (repJ cs) (Set.mem_singleton _)
      rw [← JequivGp_repJ hv', ← map_mul, ← map_mul, hc]⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have : JequivGp a.1 = JequivGp b.1 := congrArg (fun z => z.1) hab
    exact Subtype.ext (JequivGp.injective this)
  exact Nat.card_le_card_of_injective f hinj

theorem orderOf_repJ {cs : List PA} (hv : validB cs = true) {o : ℕ} (ho : 0 < o)
    (h1 : ∀ j < 3, (fun z => onPath.ev cs z)^[o] j = j)
    (h2 : ∀ p ∈ Nat.primeFactorsList o, ∃ j < 3, (fun z => onPath.ev cs z)^[o / p] j ≠ j) :
    orderOf (repJ cs) = o := by
  have hv' := valid_of_validB hv
  have e1 : orderOf (repJ cs) = orderOf (⟨onPath.perm cs, valid_perm_mem hv'⟩ : Gp) := by
    rw [← JequivGp_repJ hv']
    exact (orderOf_injective (JequivGp : J →* Gp) JequivGp.injective (repJ cs)).symm
  rw [e1, Subgroup.orderOf_mk]
  refine orderOf_eq_of_base (m := 3) on_base (valid_perm_mem hv') ho (fun j hj => ?_)
    (fun p hp hpo => ?_)
  · rw [← iter_ev (D := onPath) (cg2 := cs) (g2 := onPath.perm cs) ⟨hv', rfl⟩ o j
      (by unfold nPts; omega)]
    exact h1 j hj
  · obtain ⟨j, hj, hne⟩ := h2 p ((Nat.mem_primeFactorsList ho.ne').2 ⟨hp, hpo⟩)
    refine ⟨j, hj, ?_⟩
    rw [← iter_ev (D := onPath) (cg2 := cs) (g2 := onPath.perm cs) ⟨hv', rfl⟩ (o / p) j
      (by unfold nPts; omega)]
    exact hne

/-- **Non-conjugacy in `J`** from the forced scan. -/
theorem notConj_J (frc : ℕ → Option (ℕ × ℕ)) {cj ck : List PA} (hj : validB cj = true)
    (hk : validB ck = true)
    (hfrc : ∀ i < 3, ∀ e j, frc i = some (e, j) → j < i ∧ app (onPath.perm cj ^ e) j = i)
    (h : (cfgF frc cj ck).sub 3 0 [] = 0) : ¬ IsConj (repJ cj) (repJ ck) := by
  have hj' := valid_of_validB hj
  have hk' := valid_of_validB hk
  intro hconj
  obtain ⟨c, hc⟩ := isConj_iff.1 hconj
  refine on_not_conj frc hj' hk' hfrc h (isConj_iff.2 ⟨JequivGp c, ?_⟩)
  rw [← JequivGp_repJ hj', ← JequivGp_repJ hk', ← map_inv, ← map_mul, ← map_mul, hc]

attribute [local instance] commutatorElement

/-- the representative is a commutator of two explicit elements of `J` (witness checked on the
three base points only) -/
theorem repJ_comm {cs xs ys : List PA} (hc : validB cs = true) (hx : validB xs = true)
    (hy : validB ys = true)
    (hbase : ∀ j < 3, onPath.ev cs j = onPath.ev (commCode xs ys) j) :
    repJ cs = ⁅repJ xs, repJ ys⁆ := by
  have hc' := valid_of_validB hc
  have hx' := valid_of_validB hx
  have hy' := valid_of_validB hy
  apply ρ_injective
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, ρ_repJ, ρ_repJ,
    ρ_repJ]
  have hcomm := pathEnc_comm onPath (x := xs) (y := ys) ⟨hx', rfl⟩ ⟨hy', rfl⟩
  have hvc : onPath.Valid (commCode xs ys) := hcomm.1
  have hperm : onPath.perm (commCode xs ys) =
      onPath.perm xs * onPath.perm ys * (onPath.perm xs)⁻¹ * (onPath.perm ys)⁻¹ := hcomm.2.symm
  rw [← hperm]
  have hG1 := valid_perm_mem hc'
  have hG2 := valid_perm_mem hvc
  have : (onPath.perm cs)⁻¹ * onPath.perm (commCode xs ys) = 1 := by
    apply on_base _ (Gp.mul_mem (Gp.inv_mem hG1) hG2)
    intro j hj
    have hjn : j < nPts := by unfold nPts; omega
    rw [app_mul, ← onPath.ev_eq (commCode xs ys) hvc j hjn, ← hbase j hj,
      onPath.ev_eq cs hc' j hjn, app_inv_app]
  exact inv_mul_eq_one.1 this

end CFSG.LeanEval.Ore.ONS

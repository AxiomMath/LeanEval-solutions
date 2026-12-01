module

public import LeanEval.Ore.Lie.ExcResidue.BitFlip
public import LeanEval.Ore.Lie.ExcResidue.BitStep
public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords
public import CFSG.LieType.Chevalley.ChevalleySplitBN
public import CFSG.LieType.Chevalley.IntrinsicSimplePairs

/-!
# Square bit at `q = 3` from a pivot (exceptional residue, wave 2)

If a cell element `v t u` has a nonzero simple coordinate at the node `j` (either side), then one
root conjugation `x_j(c⁻¹)` / `y_j(-b⁻¹)` multiplies the torus part by `α_j^∨(-1)`; as
`ϖ_j(α_j^∨(-1)) = -1` is a non-square in `𝔽_3`, one of the two cell conjugates has `ϖ_j(t)` a square.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LeanEval.Ore.Chev CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

/-- The `y`-side flip: conjugation by `y_j(-c₀)` on `V * T0 * (q * x_j(b))`. -/
theorem flip_conj' (j : Fin τ.rank) {b c0 : K} (hν : 1 + b * c0 ≠ 0) {V T0 q : ModGL τ K}
    (hV : V ∈ negUnipotent τ K) (hT : T0 ∈ torusGroup τ K) (hq : q ∈ Rad τ K j) :
    ∃ v' ∈ negUnipotent τ K, ∃ u' ∈ posUnipotent τ K,
      yUnit τ K j (-c0) * (V * T0 * (q * xUnit τ K j b)) * (yUnit τ K j (-c0))⁻¹ =
        v' * (T0 * torusElt τ K j (Units.mk0 (1 + b * c0) hν)) * u' := by
  set ν : K := 1 + b * c0 with hνdef
  set h := torusElt τ K j (Units.mk0 ν hν) with hh
  have hhT : h ∈ torusGroup τ K := Hge_le_torus j.val (torusElt_mem_Hge j _)
  set w := c0 / ν with hw
  have e1 : xUnit τ K j b * yUnit τ K j c0 = yUnit τ K j w * h * xUnit τ K j (b / ν) :=
    xUnit_mul_yUnit j b c0 hν
  obtain ⟨ε, hε⟩ := (torus_conj_xy (τ := τ) (K := K) j hT).2
  have e2 : T0 * yUnit τ K j w = yUnit τ K j ((ε : K) * w) * T0 := by
    have := hε w
    calc T0 * yUnit τ K j w = (T0 * yUnit τ K j w * T0⁻¹) * T0 := by group
      _ = _ := by rw [this]
  have hq' : (yUnit τ K j w)⁻¹ * q * yUnit τ K j w ∈ Rad τ K j := by
    have := conj_mem_Rad (yUnit_mem_levi j (-w)) hq
    rw [yUnit_neg] at this
    simpa using this
  have hq'' : h⁻¹ * ((yUnit τ K j w)⁻¹ * q * yUnit τ K j w) * h ∈ Rad τ K j := by
    have := conj_mem_Rad (inv_mem (torus_mem_levi (j := j) hhT)) hq'
    simpa using this
  have hcomm : h * T0 = T0 * h := torus_comm hhT hT
  refine ⟨yUnit τ K j (-c0) * V * yUnit τ K j ((ε : K) * w), ?_,
    (h⁻¹ * ((yUnit τ K j w)⁻¹ * q * yUnit τ K j w) * h) * xUnit τ K j (b / ν),
    mul_mem (Rad_le_pos j hq'') (xUnit_mem_pos j _), ?_⟩
  · exact mul_mem (mul_mem (yUnit_mem_neg j _) hV) (yUnit_mem_neg j _)
  · have : yUnit τ K j (-c0) = (yUnit τ K j c0)⁻¹ := yUnit_neg j c0
    calc yUnit τ K j (-c0) * (V * T0 * (q * xUnit τ K j b)) * (yUnit τ K j (-c0))⁻¹
        = (yUnit τ K j c0)⁻¹ * V * T0 * q * (xUnit τ K j b * yUnit τ K j c0) := by
          rw [this]; group
      _ = (yUnit τ K j c0)⁻¹ * V * T0 * q * (yUnit τ K j w * h * xUnit τ K j (b / ν)) := by
          rw [e1]
      _ = (yUnit τ K j c0)⁻¹ * V * (T0 * yUnit τ K j w) *
            ((yUnit τ K j w)⁻¹ * q * yUnit τ K j w) * h * xUnit τ K j (b / ν) := by group
      _ = (yUnit τ K j c0)⁻¹ * V * (yUnit τ K j ((ε : K) * w) * T0) *
            ((yUnit τ K j w)⁻¹ * q * yUnit τ K j w) * h * xUnit τ K j (b / ν) := by rw [e2]
      _ = _ := by rw [this]; group


theorem prod_zpow_sum_group {G ι : Type*} [CommGroup G] [DecidableEq ι] (ξ : G) (s : Finset ι)
    (f : ι → ℤ) : ∏ i ∈ s, ξ ^ f i = ξ ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, zpow_add, ih]

theorem unit_eq_one_or_neg_one [Finite K] (hK : Nat.card K = 3) (x : Kˣ) : x = 1 ∨ x = -1 := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have hc : Nat.card Kˣ = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  have h1 : x ^ 2 = 1 := by
    rw [← hc]; exact pow_card_eq_one'
  have h2 : ((x : K) - 1) * ((x : K) + 1) = 0 := by
    have : (x : K) ^ 2 = 1 := by simpa using congrArg Units.val h1
    linear_combination this
  rcases mul_eq_zero.1 h2 with h | h
  · left; exact Units.ext (sub_eq_zero.1 h)
  · right; exact Units.ext (by simpa [eq_neg_iff_add_eq_zero] using h)

theorem sq_flip_alt [Finite K] (hK : Nat.card K = 3) {j : Fin τ.rank} {e : Fin τ.rank → ℤ}
    (he : InvCartanRow τ j e) (a : Fin τ.rank → Kˣ) :
    SqBit τ K e a ∨ SqBit τ K e (a * fun l => (-1 : Kˣ) ^ τ.cartan j l) := by
  unfold SqBit
  have hprod : ∏ i, (a * fun l => (-1 : Kˣ) ^ τ.cartan j l) i ^ e i =
      (∏ i, a i ^ e i) * (-1 : Kˣ) := by
    simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
    congr 1
    simp only [← zpow_mul]
    rw [prod_zpow_sum_group]
    have := he j
    simp only [if_true] at this
    rw [show (∑ i, τ.cartan j i * e i) = 1 by
      rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _]
    simp
  rw [hprod]
  rcases unit_eq_one_or_neg_one hK (∏ i, a i ^ e i) with h | h
  · left; rw [h]; exact ⟨1, by simp⟩
  · right; rw [h]; exact ⟨1, by simp⟩


/-- From `V ∈ U⁻`, `T = rootDiagUnit a`, `U ∈ U⁺` produce `bigCellMat` data. -/
theorem bigCellMat_of_vtu {V T U : ModGL τ K} (hV : V ∈ negUnipotent τ K)
    (hU : U ∈ posUnipotent τ K) {a : Fin τ.rank → Kˣ} (ha : rootDiagUnit τ a = T) :
    ∃ cm cp : Fin (nPos τ) → K,
      bigCellMat cm a cp = natMat τ K ((V * T * U : ModGL τ K) : Module.End K (RootModule τ K)) := by
  have hbij := (positive_root_collection τ K).2 (posRootEnum τ) (posRootEnum_injective τ)
    (range_posRootEnum τ)
  have hV' : nLong K * V * (nLong K)⁻¹ ∈ posUnipotent τ K := by
    have h := (canonical_weyl_root_transport τ K).1 (longest τ) {α | IsRoot τ α ∧ height α < 0}
      fun α hα => hα.1
    rw [image_longest_negRoots] at h
    have hmem : (MulAut.conj (nLong K)).toMonoidHom V ∈
        (rootSpan τ K {α | IsRoot τ α ∧ height α < 0}).map
          (MulAut.conj (nLong K)).toMonoidHom := Subgroup.mem_map_of_mem _ hV
    rw [h] at hmem
    exact hmem
  obtain ⟨cm, -, hcm⟩ := hbij.2.2 hV'
  obtain ⟨cp, -, hcp⟩ := hbij.2.2 hU
  refine ⟨cm, cp, ?_⟩
  have e1 : uProd K cm = nLong K * V * (nLong K)⁻¹ := hcm
  have e2 : uProd K cp = U := hcp
  rw [bigCellMat_eq_natMat, ha, e1, e2]
  congr 2
  group

theorem two_eq_neg_one [Finite K] (hK : Nat.card K = 3) : (2 : K) = -1 := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have h := FiniteField.cast_card_eq_zero K
  rw [← Nat.card_eq_fintype_card, hK] at h
  have h3 : (3 : K) = 0 := by exact_mod_cast h
  linear_combination h3

theorem sq_of_pivot [Finite K] (hK : Nat.card K = 3) {j : Fin τ.rank} {e : Fin τ.rank → ℤ}
    (he : InvCartanRow τ j e) (g k0 : adjointGroup τ K) {V T U : ModGL τ K}
    (hV : V ∈ negUnipotent τ K) (hT : T ∈ torusGroup τ K) (hU : U ∈ posUnipotent τ K)
    (hg : ((k0 * g * k0⁻¹ : adjointGroup τ K) : ModGL τ K) = V * T * U)
    (hpiv : (∃ (c : K) (n : ModGL τ K), n ∈ NegRad τ K j ∧ V = yUnit τ K j c * n ∧ c ≠ 0) ∨
      (∃ (q : ModGL τ K) (b : K), q ∈ Rad τ K j ∧ U = q * xUnit τ K j b ∧ b ≠ 0)) :
    ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
      bigCellMat cm a cp =
        natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) ∧
      SqBit τ K e a := by
  classical
  obtain ⟨a0, ha0⟩ := exists_rootDiagUnit_eq_of_mem_torusGroup hT
  by_cases hs : SqBit τ K e a0
  · obtain ⟨cm, cp, h⟩ := bigCellMat_of_vtu hV hU ha0.symm
    exact ⟨k0, cm, cp, a0, by rw [h, ← hg], hs⟩
  · have hs' := (sq_flip_alt hK he a0).resolve_left hs
    have hneg : (Units.mk0 (2 : K) (by
        rw [two_eq_neg_one hK]; exact neg_ne_zero.2 one_ne_zero) : Kˣ) = -1 :=
      Units.ext (by simpa using two_eq_neg_one hK)
    have hf : torusElt τ K j (-1 : Kˣ) = rootDiagUnit τ (fun l => (-1 : Kˣ) ^ τ.cartan j l) :=
      torusElt_eq_rootDiagUnit j (-1)
    rcases hpiv with ⟨c, n, hn, hVn, hc⟩ | ⟨q, b, hq, hUq, hb⟩
    · -- conjugate by x_j(c⁻¹)
      have hν : 1 + c⁻¹ * c ≠ 0 := by
        rw [inv_mul_cancel₀ hc, one_add_one_eq_two, two_eq_neg_one hK]
        exact neg_ne_zero.2 one_ne_zero
      obtain ⟨v', hv', u', hu', hconj⟩ := flip_conj j hν hn hT hU
      have hxA : xUnit τ K j c⁻¹ ∈ adjointGroup τ K :=
        posUnipotent_le_adjointGroup (xUnit_mem_pos j _)
      refine ⟨⟨xUnit τ K j c⁻¹, hxA⟩ * k0, ?_⟩
      have hh : torusElt τ K j (Units.mk0 (1 + c⁻¹ * c) hν) = rootDiagUnit τ
          (fun l => (-1 : Kˣ) ^ τ.cartan j l) := by
        rw [← hf]; congr 1
        have hval : (1 + c⁻¹ * c : K) = -1 := by
          rw [inv_mul_cancel₀ hc, one_add_one_eq_two, two_eq_neg_one hK]
        exact Units.ext (by simpa using hval)
      obtain ⟨cm, cp, h⟩ := bigCellMat_of_vtu (T := T * torusElt τ K j (Units.mk0 (1 + c⁻¹ * c) hν))
        hv' hu' (a := a0 * fun l => (-1 : Kˣ) ^ τ.cartan j l)
        (by rw [rootDiagUnit_mul, ha0, hh])
      refine ⟨cm, cp, a0 * fun l => (-1 : Kˣ) ^ τ.cartan j l, ?_, hs'⟩
      rw [h, ← hconj]
      congr 2
      have : ((⟨xUnit τ K j c⁻¹, hxA⟩ * k0 * g * (⟨xUnit τ K j c⁻¹, hxA⟩ * k0)⁻¹ : adjointGroup τ K) :
          ModGL τ K) = xUnit τ K j c⁻¹ * (((k0 * g * k0⁻¹ : adjointGroup τ K)) : ModGL τ K) *
            (xUnit τ K j c⁻¹)⁻¹ := by
        simp [mul_assoc]
      rw [this, hg, hVn]
    · -- conjugate by y_j(-b⁻¹)
      have hν : 1 + b * b⁻¹ ≠ 0 := by
        rw [mul_inv_cancel₀ hb, one_add_one_eq_two, two_eq_neg_one hK]
        exact neg_ne_zero.2 one_ne_zero
      obtain ⟨v', hv', u', hu', hconj⟩ := flip_conj' (c0 := b⁻¹) j hν hV hT hq
      have hyA : yUnit τ K j (-b⁻¹) ∈ adjointGroup τ K :=
        negUnipotent_le_adjointGroup (yUnit_mem_neg j _)
      have hh : torusElt τ K j (Units.mk0 (1 + b * b⁻¹) hν) = rootDiagUnit τ
          (fun l => (-1 : Kˣ) ^ τ.cartan j l) := by
        rw [← hf]; congr 1
        have hval : (1 + b * b⁻¹ : K) = -1 := by
          rw [mul_inv_cancel₀ hb, one_add_one_eq_two, two_eq_neg_one hK]
        exact Units.ext (by simpa using hval)
      obtain ⟨cm, cp, h⟩ := bigCellMat_of_vtu (T := T * torusElt τ K j (Units.mk0 (1 + b * b⁻¹) hν))
        hv' hu' (a := a0 * fun l => (-1 : Kˣ) ^ τ.cartan j l)
        (by rw [rootDiagUnit_mul, ha0, hh])
      refine ⟨⟨yUnit τ K j (-b⁻¹), hyA⟩ * k0, cm, cp, a0 * fun l => (-1 : Kˣ) ^ τ.cartan j l, ?_, hs'⟩
      rw [h, ← hconj]
      congr 2
      have : ((⟨yUnit τ K j (-b⁻¹), hyA⟩ * k0 * g * (⟨yUnit τ K j (-b⁻¹), hyA⟩ * k0)⁻¹ :
          adjointGroup τ K) : ModGL τ K) = yUnit τ K j (-b⁻¹) *
            (((k0 * g * k0⁻¹ : adjointGroup τ K)) : ModGL τ K) * (yUnit τ K j (-b⁻¹))⁻¹ := by
        simp [mul_assoc]
      rw [this, hg, hUq]

end CFSG.LeanEval.Ore.ExcResidue

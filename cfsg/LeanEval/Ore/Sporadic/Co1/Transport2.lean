module

public import LeanEval.Ore.Sporadic.Co1.Transport

/-!
# Fast evaluation of type patterns and the non-conjugacy criterion
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.KC.Co1BBound CFSG.KC.M1F2 CFSG.KC.Co1BSpin CFSG.KC.Co1F2 CFSG.Sporadic.SmallF2
  CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelCo1B CFSG.Sporadic.Co1Schreier
  CFSG.Sporadic.Co1Block Matrix

open CFSG.HardMathSupport.Dickson.I271.TabCo1 (typV typV_mulVec colsOf powList lt_of_mem_certVecs)
open CFSG.KC.F2W (vmF_lt)
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1F (exists_mem_of_certX toVecD_mem_certX)

variable {R : Native.Rows} {k : GL24} {n : Nat} {TL : List Nat}

theorem vmP_spec (rk : MRep R k) (hcs : colsOf (powList R n) = (TL.map (unpackR 24)).toArray)
    (hTL : TL.length = n) {a : Nat} (ha : a < n) (y : Nat) :
    toVecD 24 (vmP n TL a y) =
      ((k ^ a : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *ᵥ toVecD 24 y := by
  have h1 := vm_cs hcs a y
  rw [hTL] at h1
  have h2 : (colsOf (powList R n)).getD a #[] = transposeRows 24 (Native.pow R a) := by
    have hlt : a < (colsOf (powList R n)).size := by simpa [colsOf_size] using ha
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    simp [colsOf, powList]
  rw [← h1, h2]
  exact ((rk.pow a).mulVec y).symm

theorem combP_spec (rk : MRep R k) (hcs : colsOf (powList R n) = (TL.map (unpackR 24)).toArray)
    (hTL : TL.length = n) (S : List Nat) (hS : ∀ a ∈ S, a < n) : ∀ (F y : Nat),
    toVecD 24 (combP n TL S F y) = combV k S (toVecD 24 F) (toVecD 24 y) := by
  induction S with
  | nil => intro F y; rfl
  | cons a S ih =>
    intro F y
    unfold combP combV at ih ⊢
    simp only [List.foldl_cons]
    have := ih (fun b hb => hS b (List.mem_cons_of_mem _ hb)) (F ^^^ vmP n TL a y) y
    rw [this, toVecD_xor, vmP_spec rk hcs hTL (hS a List.mem_cons_self)]

theorem combP_lt (S : List Nat) :
    ∀ (F y : Nat), F < 2 ^ 24 → combP n TL S F y < 2 ^ 24 := by
  induction S with
  | nil => intro F y hF; exact hF
  | cons a S ih =>
    intro F y hF
    unfold combP at ih ⊢
    simp only [List.foldl_cons]
    refine ih _ y (Nat.xor_lt_two_pow hF ?_)
    unfold vmP
    split_ifs
    · simpa using vmF_lt 24 _ y
    · exact Nat.two_pow_pos 24

theorem typK_spec (z : Nat) (hz : z < 2 ^ 24) :
    typK Bound17591.XB z = typV (toVecD 24 z) := by
  rw [← Bound17591.typN_eq, CFSG.HardMathSupport.Dickson.I271.TabCo1.typN_eq hz]

/-- Non-conjugacy from a type pattern realised by `g` and by no certificate vector for `h`
(table-based evaluation). -/
theorem not_conj_of_reach {g h : ↥GA} {Rg Rh : Native.Rows} {ng nh : Nat} {TLg TLh : List Nat}
    (rg : MRep Rg (g : GL24)) (rh : MRep Rh (h : GL24))
    (cg : colsOf (powList Rg ng) = (TLg.map (unpackR 24)).toArray) (lg : TLg.length = ng)
    (ch : colsOf (powList Rh nh) = (TLh.map (unpackR 24)).toArray) (lh : TLh.length = nh)
    {Ag Bg Cg Ah Bh Ch : List Nat}
    (hAg : Ag = TLg.map fun M => tabB M 0) (hBg : Bg = TLg.map fun M => tabB M 1)
    (hCg : Cg = TLg.map fun M => tabB M 2)
    (hAh : Ah = TLh.map fun M => tabB M 0) (hBh : Bh = TLh.map fun M => tabB M 1)
    (hCh : Ch = TLh.map fun M => tabB M 2)
    (conds : List (List Nat × Nat))
    (hSg : ∀ c ∈ conds, ∀ a ∈ c.1, a < ng) (hSh : ∀ c ∈ conds, ∀ a ∈ c.1, a < nh)
    (b : Nat) (hb : memK Bound17591.XB b = true)
    (hbg : (conds.all fun c => Nat.beq
      (typK Bound17591.XB (combQ ng Ag Bg Cg c.1 0 b)) c.2) = true)
    (hz : cntTabK (fun y => conds.all fun c => Nat.beq
      (typK Bound17591.XB (combQ nh Ah Bh Ch c.1 0 y)) c.2)
      CertificateChecks.KernelCo1B.CV.F 0 117 = 0) : ¬ IsConj g h := by
  subst lg lh hAg hBg hCg hAh hBh hCh
  intro hc
  have hbm : b ∈ certVecs.toList := Bound17591.mem_of_memK hb
  have hb24 : b < 2 ^ 24 := lt_of_mem_certVecs hbm
  have hr : Reach (g : GL24) conds := by
    refine ⟨toVecD 24 b, toVecD_mem_certX hbm, fun c hcc => ?_⟩
    have h1 := List.all_eq_true.1 hbg c hcc
    have h2 := Nat.eq_of_beq_eq_true h1
    rw [combQ_eq hb24] at h2
    rw [← h2, typK_spec _ (combP_lt c.1 0 b (by norm_num)),
      combP_spec rg cg rfl c.1 (hSg c hcc) 0 b, toVecD_zero]
  obtain ⟨w', hw', hcond⟩ := reach_conj hc hr
  obtain ⟨y, hy, rfl⟩ := exists_mem_of_certX hw'
  have hy24 : y < 2 ^ 24 := lt_of_mem_certVecs hy
  have hyp : (conds.all fun c => Nat.beq
      (typK Bound17591.XB (combQ TLh.length (TLh.map fun M => tabB M 0)
        (TLh.map fun M => tabB M 1) (TLh.map fun M => tabB M 2) c.1 0 y)) c.2) = true := by
    refine List.all_eq_true.2 fun c hcc => ?_
    have h3 : typK Bound17591.XB (combQ TLh.length (TLh.map fun M => tabB M 0)
        (TLh.map fun M => tabB M 1) (TLh.map fun M => tabB M 2) c.1 0 y) = c.2 := by
      rw [combQ_eq hy24, typK_spec _ (combP_lt c.1 0 y (by norm_num)),
        combP_spec rh ch rfl c.1 (hSh c hcc) 0 y, toVecD_zero]
      exact hcond c hcc
    rw [h3]
    exact Nat.beq_refl _
  have hlen := Bound17591.filter_length (fun y => conds.all fun c => Nat.beq
      (typK Bound17591.XB (combQ TLh.length (TLh.map fun M => tabB M 0)
        (TLh.map fun M => tabB M 1) (TLh.map fun M => tabB M 2) c.1 0 y)) c.2)
  rw [hz] at hlen
  have : y ∈ certVecs.toList.filter (fun y => conds.all fun c => Nat.beq
      (typK Bound17591.XB (combQ TLh.length (TLh.map fun M => tabB M 0)
        (TLh.map fun M => tabB M 1) (TLh.map fun M => tabB M 2) c.1 0 y)) c.2) :=
    List.mem_filter.2 ⟨hy, hyp⟩
  rw [List.length_eq_zero_iff.1 hlen] at this
  simp at this

end CFSG.LeanEval.Ore.Co1S

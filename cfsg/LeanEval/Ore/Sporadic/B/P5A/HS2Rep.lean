module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS
public import CFSG.RankThree.Native.HSMcLAut
public import CFSG.RankThree.Native.HSMcLFiveCentralizers
import CFSG.Certificates.Kernel.BfsPinAlg
import CFSG.Certificates.Kernel.BfsPinSetSound

/-!
# Outer representatives in `hs100R`: membership, orders, fixed-point invariants (packed permutations)
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native CFSG.KC.BfsPin

/-- packed `U` -/
@[expose] noncomputable def UP : ℕ := HP.F 15

theorem permB_UP : permB 100 7 UP = true := by decide +kernel

theorem hs100Arr15_eq : hs100Arr 15 = unpack 100 7 UP := hs100Arr_eq 15 (by norm_num)

/-- the packed element `U * X` -/
@[expose] noncomputable def UX (X : ℕ) : ℕ := pcomp 100 7 (mask 7) UP X

/-- sift check of `U * X` in the `P`-chain -/
@[expose] noncomputable def siftUX (X : ℕ) : Bool :=
  (Nat.beq (Nat.shiftRight (UX X) (100 * 7)) 0 &&
    allN 100 (fun t => Nat.blt (pg 7 (mask 7) (UX X) t) 100) &&
    siftK 100 7 (mask 7) (100 * 7) (pidn 100 7) HC.LR HC.TRI HC.BP 5 0 (UX X))

/-- the permutation of a packed element -/
@[expose] noncomputable def pperm (X : ℕ) : Equiv.Perm (Fin 100) := permOfArr 100 (unpack 100 7 X)

theorem rep_pperm {X : ℕ} (hX : permB 100 7 X = true) :
    Rep 100 (unpack 100 7 X) (pperm X) :=
  rep_of_validA (CFSG.KC.BfsPin.validA_unpack hX)

theorem hsz100 : szOK 100 7 = true := hw100

theorem outer_mem {X : ℕ} (hX : permB 100 7 X = true) (hs : siftUX X = true) :
    pperm X ∈ hs100R ∧ pperm X ∉ hs100P := by
  have hpU : PP 100 7 UP := pp_of_permB hsz100 permB_UP
  have hpX : PP 100 7 X := pp_of_permB hsz100 hX
  have hrep := rep_pperm hX
  have hg : compA 100 (hs100Arr 15) (unpack 100 7 X) = unpack 100 7 (UX X) := by
    rw [hs100Arr15_eq]
    exact compA_PP hpU hpX
  have hsift : siftA 100 hs100PLevels hs100BaseArr 0 (unpack 100 7 (UX X)) = true :=
    siftP rfl (by simpa [siftUX] using hs)
  have hrepU : Rep 100 (compA 100 (hs100Arr 15) (unpack 100 7 X)) (hs100U * pperm X) :=
    rep_compA rep_hs100U hrep
  rw [hg] at hrepU
  have hmem : hs100U * pperm X ∈ hs100P := mem_hs100P_of_sift hrepU hsift
  have hUU : hs100U * (hs100U * pperm X) = pperm X := by
    rw [← mul_assoc, ← pow_two, hs100U_sq, one_mul]
  constructor
  · rw [← hUU]
    exact Subgroup.mul_mem _ hs100U_mem_R (hs100P_le_R hmem)
  · intro hP
    apply hs100U_not_mem_P
    have : hs100U = (hs100U * pperm X) * (pperm X)⁻¹ := by group
    rw [this]
    exact Subgroup.mul_mem _ hmem (Subgroup.inv_mem _ hP)

theorem pperm_pow_rep {X : ℕ} (hX : permB 100 7 X = true) (e : ℕ) :
    Rep 100 (unpack 100 7 (ppow 100 7 (mask 7) (pidn 100 7) X e)) (pperm X ^ e) := by
  have := rep_powArr (rep_pperm hX) e
  rwa [pow_unpack' hsz100 hX e] at this

theorem pperm_pow_eq_one_iff {X : ℕ} (hX : permB 100 7 X = true) (e : ℕ) :
    pperm X ^ e = 1 ↔ Nat.beq (ppow 100 7 (mask 7) (pidn 100 7) X e) (pidn 100 7) = true := by
  have hpX : PP 100 7 X := pp_of_permB hsz100 hX
  rw [← eqA_iff (pperm_pow_rep hX e) rep_idA, idA_eq hsz100,
    eqA_PP (pp_ppow hsz100 hpX e) (CFSG.KC.BfsPin.PP.id hsz100)]

theorem orderOf_pperm {X o : ℕ} (hX : permB 100 7 X = true) (ho : 0 < o)
    (h1 : Nat.beq (ppow 100 7 (mask 7) (pidn 100 7) X o) (pidn 100 7) = true) (ps : List ℕ)
    (hps : o.primeFactors ⊆ ps.toFinset)
    (h2 : ps.all (fun p => !(Nat.beq (ppow 100 7 (mask 7) (pidn 100 7) X (o / p)) (pidn 100 7))) =
      true) : orderOf (pperm X) = o := by
  refine orderOf_eq_of_pow_and_pow_div_prime ho ((pperm_pow_eq_one_iff hX o).2 h1) ?_
  intro p hp hpd h
  have hmem : p ∈ o.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpd, ho.ne'⟩
  have hp' : p ∈ ps := List.mem_toFinset.1 (hps hmem)
  have := (List.all_eq_true.1 h2) p hp'
  rw [Bool.not_eq_true'] at this
  have h3 := (pperm_pow_eq_one_iff hX (o / p)).1 h
  rw [h3] at this
  exact absurd this (by simp)

/-- fixed points of a packed permutation -/
@[expose] noncomputable def fixK (P : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (nat_lit 0)
    (fun i acc => Nat.add acc (Bool.rec (motive := fun _ => ℕ) (nat_lit 0) (nat_lit 1)
      (Nat.beq (pg 7 (mask 7) P i) i))) (nat_lit 100)

/-- number of fixed points -/
noncomputable def fixCount (σ : Equiv.Perm (Fin 100)) : ℕ :=
  open Classical in (Finset.univ.filter fun i : Fin 100 => σ i = i).card

theorem fixK_eq_sum (P : ℕ) : fixK P =
    ∑ i ∈ Finset.range 100, if pg 7 (mask 7) P i = i then 1 else 0 := by
  have h : ∀ n, (Nat.rec (motive := fun _ => ℕ) (nat_lit 0)
    (fun i acc => Nat.add acc (Bool.rec (motive := fun _ => ℕ) (nat_lit 0) (nat_lit 1)
      (Nat.beq (pg 7 (mask 7) P i) i))) n : ℕ) =
      ∑ i ∈ Finset.range n, if pg 7 (mask 7) P i = i then 1 else 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show Nat.add _ _ = _
      rw [Finset.sum_range_succ, ← ih]
      congr 1
      by_cases hc : pg 7 (mask 7) P n = n
      · have : Nat.beq (pg 7 (mask 7) P n) n = true := Nat.beq_eq.mpr hc
        rw [this]; simp [hc]
      · have : Nat.beq (pg 7 (mask 7) P n) n = false := by
          cases hb : Nat.beq (pg 7 (mask 7) P n) n
          · rfl
          · exact absurd (Nat.beq_eq.mp hb) hc
        rw [this]; simp [hc]
  exact h 100

theorem fixCount_pow {X : ℕ} (hX : permB 100 7 X = true) (e : ℕ) :
    fixCount (pperm X ^ e) = fixK (ppow 100 7 (mask 7) (pidn 100 7) X e) := by
  classical
  have hP : ∀ i : Fin 100, ((pperm X ^ e) i : ℕ) =
      pg 7 (mask 7) (ppow 100 7 (mask 7) (pidn 100 7) X e) i := by
    intro i
    have h := pperm_pow_rep hX e i
    rw [← h]
    simp [unpack, Array.getElem_ofFn]
  unfold fixCount
  rw [Finset.card_filter, fixK_eq_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if pg 7 (mask 7) (ppow 100 7 (mask 7) (pidn 100 7) X e) i = i then 1 else 0) 100]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hP i
  by_cases hc : (pperm X ^ e) i = i
  · have h2 : pg 7 (mask 7) (ppow 100 7 (mask 7) (pidn 100 7) X e) i = i := by
      rw [← this, hc]
    simp [hc, h2]
  · have h2 : ¬ pg 7 (mask 7) (ppow 100 7 (mask 7) (pidn 100 7) X e) i = i := by
      intro h3
      apply hc
      apply Fin.ext
      rw [this, h3]
    simp [hc, h2]

theorem fixCount_conj (c g h : Equiv.Perm (Fin 100)) (hh : c * g * c⁻¹ = h) (e : ℕ) :
    fixCount (h ^ e) = fixCount (g ^ e) := by
  classical
  have hpow : h ^ e = c * g ^ e * c⁻¹ := by rw [← hh, conj_pow]
  unfold fixCount
  refine Finset.card_bij (fun i _ => c⁻¹ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hpow] at hi
    simp only [Equiv.Perm.mul_apply] at hi
    have := congrArg (fun z => c⁻¹ z) hi
    simpa using this
  · intro a _ b _ hab
    exact c⁻¹.injective hab
  · intro j hj
    refine ⟨c j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hpow]
    simp [hj]

end CFSG.LeanEval.Ore.P5A

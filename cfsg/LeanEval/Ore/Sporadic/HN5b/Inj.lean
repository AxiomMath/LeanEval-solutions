module

public import LeanEval.Ore.Sporadic.HN5b.Cmp
public import CFSG.Certificates.Kernel.YModel.SchSem
import Mathlib.Tactic.IntervalCases

/-! Injectivity of the lane keys from a sorted-adjacent check. -/

public section

namespace Om

open CFSG.KC CFSG.KC.Loop CFSG.KC.Benes CFSG.KC.YModel.Sch

theorem Pv_congr {A B : Nat → Nat} {f g : Nat} (m : Nat)
    (h : ∀ i, i < m → (A i).testBit f = (B i).testBit g) : Pv A m f = Pv B m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show 2 * Pv A m f + ((A m).testBit f).toNat = 2 * Pv B m g + ((B m).testBit g).toNat
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sorted_lt {L k N Y m n : Nat} (hL : L = 2 ^ k) (hv : StagesValid k N) (hn : n ≤ L)
    (hok : sortOK L k N Y m n = true) :
    ∀ f, f + 1 < n → Pv (fun i => pln L Y i) m (benesPerm k N f) <
      Pv (fun i => pln L Y i) m (benesPerm k N (f + 1)) := by
  intro f hf
  unfold sortOK at hok
  have e := Nat.eq_of_beq_eq_true hok
  set Z := CFSG.KC.MonsterConv.Perm.netApply k L (CFSG.KC.MonsterConv.Perm.repU L m) N Y with hZ
  have hinv := cmpFold_inv (L := L) (A := fun i => pln L Z i) (fun i => pl_pln' L Z i) m f (by omega)
  have hmask : (Nat.sub (Nat.shiftLeft 1 (Nat.sub n 1)) 1).testBit f = true := by
    have : Nat.sub (Nat.shiftLeft 1 (Nat.sub n 1)) 1 = 2 ^ (n - 1) - 1 := by
      show (1 <<< (n - 1)) - 1 = 2 ^ (n - 1) - 1
      rw [Nat.one_shiftLeft]
    rw [this, Nat.testBit_two_pow_sub_one]; simp; omega
  have hlt : (pln L (cmpFold L (fun i => pln L Z i) m) 0).testBit f = true := by
    have := congrArg (fun x => Nat.testBit x f) e
    simp only [] at this
    rw [show Nat.land (pln L (cmpFold L (fun i => pln L Z i) m) 0)
      (Nat.sub (Nat.shiftLeft 1 (Nat.sub n 1)) 1) = (pln L (cmpFold L (fun i => pln L Z i) m) 0) &&&
      (Nat.sub (Nat.shiftLeft 1 (Nat.sub n 1)) 1) from rfl, Nat.testBit_and, hmask] at this
    simpa using this
  rw [hinv.1] at hlt
  have hlt' := of_decide_eq_true hlt
  have e1 : Pv (fun i => pln L Z i) m f = Pv (fun i => pln L Y i) m (benesPerm k N f) := by
    refine Pv_congr m fun i hi => ?_
    subst hL
    rw [bits_pln _ Z i f]
    beta_reduce
    have hf' : f < 2 ^ k := by omega
    have := (testBit_netApply (k := k) (W := 2 ^ k) (P := m) rfl hv Y).1 i hi f hf'
    rw [hZ, show i * 2 ^ k + f = 2 ^ k * i + f by rw [Nat.mul_comm], this, bits_pln _ Y i _]
    beta_reduce
    rw [
      show 2 ^ k * i + benesPerm k N f = i * 2 ^ k + benesPerm k N f by rw [Nat.mul_comm]]
    simp [hf', benesPerm_lt hv hf']
  have e2 : Pv (fun i => pln L Z i) m (f + 1) = Pv (fun i => pln L Y i) m (benesPerm k N (f + 1)) := by
    refine Pv_congr m fun i hi => ?_
    subst hL
    rw [bits_pln _ Z i (f + 1)]
    beta_reduce
    have hf' : f + 1 < 2 ^ k := by omega
    have := (testBit_netApply (k := k) (W := 2 ^ k) (P := m) rfl hv Y).1 i hi (f + 1) hf'
    rw [hZ, show i * 2 ^ k + (f + 1) = 2 ^ k * i + (f + 1) by rw [Nat.mul_comm], this, bits_pln _ Y i _]
    beta_reduce
    rw [
      show 2 ^ k * i + benesPerm k N (f + 1) = i * 2 ^ k + benesPerm k N (f + 1) by rw [Nat.mul_comm]]
    simp [hf', benesPerm_lt hv hf']
  rw [e1, e2] at hlt'
  exact hlt'


theorem sorted_mono {L k N Y m n : Nat} (hL : L = 2 ^ k) (hG : Good k n N)
    (hok : sortOK L k N Y m n = true) :
    ∀ d f, f + d + 1 < n → Pv (fun i => pln L Y i) m (benesPerm k N f) <
      Pv (fun i => pln L Y i) m (benesPerm k N (f + d + 1)) := by
  intro d
  induction d with
  | zero => intro f hf; exact sorted_lt hL hG.2.1 (by have := hG.1; omega) hok f hf
  | succ d ih =>
    intro f hf
    have h1 := ih f (by omega)
    have h2 := sorted_lt hL hG.2.1 (by have := hG.1; omega) (hok := hok) (f + d + 1) (by omega)
    have e : f + (d + 1) + 1 = f + d + 1 + 1 := by omega
    rw [e]
    exact lt_trans h1 h2

/-- keys with equal selected bits are equal lanes -/
theorem sorted_inj {L k N Y m n : Nat} (hL : L = 2 ^ k) (hG : Good k n N)
    (hok : sortOK L k N Y m n = true) {r s : Nat} (hr : r < n) (hs : s < n)
    (h : Pv (fun i => pln L Y i) m r = Pv (fun i => pln L Y i) m s) : r = s := by
  by_contra hne
  have sr := hG.inv_lt hr
  have ss := hG.inv_lt hs
  have er : benesPerm k N (benesInv k N r) = r := benesPerm_benesInv hG.2.1 r
  have es : benesPerm k N (benesInv k N s) = s := benesPerm_benesInv hG.2.1 s
  have hne' : benesInv k N r ≠ benesInv k N s := fun e => hne (by rw [← er, ← es, e])
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · obtain ⟨d, hd⟩ : ∃ d, benesInv k N s = benesInv k N r + d + 1 := ⟨benesInv k N s - benesInv k N r - 1, by omega⟩
    have := sorted_mono hL hG hok d (benesInv k N r) (by omega)
    rw [← hd, er, es] at this
    omega
  · obtain ⟨d, hd⟩ : ∃ d, benesInv k N r = benesInv k N s + d + 1 := ⟨benesInv k N r - benesInv k N s - 1, by omega⟩
    have := sorted_mono hL hG hok d (benesInv k N s) (by omega)
    rw [← hd, er, es] at this
    omega

end Om

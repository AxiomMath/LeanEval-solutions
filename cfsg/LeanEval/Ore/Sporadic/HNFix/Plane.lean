module

public import LeanEval.Ore.Sporadic.HNFix.Defs
public import CFSG.Certificates.Kernel.YModel.SchSem
public import CFSG.Certificates.Kernel.KDense.SortSound

public section

namespace Ore.HNFix

open CFSG.KC CFSG.KC.MonsterConv.Perm CFSG.KC.Benes CFSG.KC.YModel.Sem CFSG.KC.YModel.Sch
  CFSG.KC.KDense.SortAux

theorem rawPlane_col (RAW rec n h c b : Nat) :
    rawPlane RAW rec n h c b = rawPlane RAW rec n h 0 (32 * c + b) := by
  rw [rawPlane_eq, rawPlane_eq]
  have e : Nat.add (Nat.mul 32 0) (32 * c + b) = Nat.add (Nat.mul 32 c) b := by simp
  rw [e]

theorem pow21 : (2 : Nat) ^ 21 = 2097152 := by decide

/-- bit `q` of plane `b` (before stacking). -/
theorem testBit_colPlane {b : Nat} (hb : b < 21) (raw c q : Nat) :
    (Nat.lor (rawPlane raw (nat_lit 64) (nat_lit 2097152) (nat_lit 21) c b)
        (Nat.land (idPlane (nat_lit 2097152) b)
          (Nat.xor (ones (nat_lit 2097152)) (ones (nat_lit 1140000))))).testBit q =
      (decide (q < 2097152) && raw.testBit (64 * q + (32 * c + b)) ||
        (decide (1140000 ≤ q ∧ q < 2097152) && q.testBit b)) := by
  have hid := idPlane_testBit hb q
  rw [pow21] at hid
  rw [nlor, Nat.testBit_or, nland, Nat.testBit_and, nxor, Nat.testBit_xor, testBit_ones',
    testBit_ones', rawPlane_col, testBit_rawPlane (by decide) pow21.symm q, hid]
  by_cases h1 : q < 1140000
  · have h2 : q < 2097152 := by omega
    have h3 : ¬ 1140000 ≤ q := by omega
    simp [h1, h2, h3]
  · by_cases h2 : q < 2097152
    · have h3 : 1140000 ≤ q := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ q < 2097152 := h2
      simp [h1, h2]


theorem testBit_colPl {raw c u r : Nat} (hu : u < 21) (hr : r < 2097152) :
    (colPl raw c).testBit (2097152 * u + r) =
      (raw.testBit (64 * r + (32 * c + u)) ||
        (decide (1140000 ≤ r) && r.testBit u)) := by
  have hP : ∀ b < 21, (Nat.lor (rawPlane raw (nat_lit 64) (nat_lit 2097152) (nat_lit 21) c b)
        (Nat.land (idPlane (nat_lit 2097152) b)
          (Nat.xor (ones (nat_lit 2097152)) (ones (nat_lit 1140000))))) < 2 ^ 2097152 := by
    intro b hb
    refine Nat.lt_pow_two_of_testBit _ fun q hq => ?_
    rw [testBit_colPlane hb]
    have : ¬ q < 2097152 := by omega
    have h2 : ¬ (1140000 ≤ q ∧ q < 2097152) := fun h => this h.2
    simp [this, h2]
  have := (testBit_planes (S := 2097152) (fun b => Nat.lor
    (rawPlane raw (nat_lit 64) (nat_lit 2097152) (nat_lit 21) c b)
        (Nat.land (idPlane (nat_lit 2097152) b)
          (Nat.xor (ones (nat_lit 2097152)) (ones (nat_lit 1140000))))) 21 hP).1 u hu r hr
  unfold colPl
  refine this.trans ?_
  rw [testBit_colPlane hu]
  by_cases h : 1140000 ≤ r <;> simp [h, hr]

theorem good_of_col {raw c N : Nat} {T : Nat → Nat}
    (hv : StagesValid 21 N)
    (hE : netApply 21 (2 ^ 21) (repU (2 ^ 21) 21) N (idP 21) = colPl raw c)
    (hT : ∀ r < 1140000, T r < 1140000 ∧ ∀ b < 21, raw.testBit (64 * r + (32 * c + b)) = (T r).testBit b)
    (hz : ∀ r, 1140000 ≤ r → r < 2097152 → ∀ b < 21, raw.testBit (64 * r + (32 * c + b)) = false) :
    Good 21 1140000 N ∧ ∀ r < 1140000, benesPerm 21 N r = T r := by
  have key : ∀ r < 2097152, ∀ b < 21, (benesPerm 21 N r).testBit b =
      (raw.testBit (64 * r + (32 * c + b)) || (decide (1140000 ≤ r) && r.testBit b)) := by
    intro r hr b hb
    have hr' : r < 2 ^ 21 := by rw [pow21]; exact hr
    have h1 := (testBit_netApply (k := 21) (W := 2 ^ 21) (P := 21) rfl hv (idP 21)).1 b hb r hr'
    rw [hE, pow21] at h1
    rw [pow21] at hr'
    have hlt := benesPerm_lt hv (p := r) (by rw [pow21]; exact hr)
    rw [testBit_colPl hb hr] at h1
    have h2 := testBit_idP (k := 21) (u := b) (r := benesPerm 21 N r) hb hlt
    rw [pow21] at h2
    rw [h2] at h1
    exact h1.symm
  have hlt : ∀ r < 2097152, benesPerm 21 N r < 2097152 := fun r hr => by
    have := benesPerm_lt hv (p := r) (by rw [pow21]; exact hr)
    rwa [pow21] at this
  have hlow : ∀ r < 1140000, benesPerm 21 N r = T r := by
    intro r hr
    apply eq_of_bits (k := 21) (by rw [pow21]; exact hlt r (by omega))
      (by rw [pow21]; have := (hT r hr).1; omega)
    intro b hb
    rw [key r (by omega) b hb, (hT r hr).2 b hb]
    have : ¬ 1140000 ≤ r := by omega
    simp [this]
  refine ⟨⟨by omega, hv, fun i h1 h2 => ?_⟩, hlow⟩
  apply eq_of_bits (k := 21) (by rw [pow21]; exact hlt i h2) (by rw [pow21]; exact h2)
  intro b hb
  rw [key i h2 b hb, hz i h1 h2 b hb]
  simp [h1]

end Ore.HNFix

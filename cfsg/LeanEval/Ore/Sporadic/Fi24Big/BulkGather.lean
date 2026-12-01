module

public import LeanEval.Ore.Sporadic.Fi24Big.EvalW
public import Certificates.Kernel.Sporadic.Fi24Base.Glue

/-!
# Fi24' bulk layer, piece (b): the Benes network `planeL` is a gather by the letter table

Bitsets are naturals; bit `x < N = 306936` is the membership of the corpus-coordinate point `x`.
`gatherL l V` applies the network of the chain letter `l` to `V` (both parities: `planeL` is `netF` for even
and `netR` for odd letters) and masks to `N` bits.  `gatherL_bit`: bit `x ← V[L_l x]` for every `l < 26`.
`gatherW w` applies the networks of the letters of `w` left to right; `gatherW_bit`: bit `x ← V[evW w x]`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt
  CertificateChecks.KernelFi24OrbL CFSG.KD.Fi24Net CFSG.KS.Fi24Net CFSG.KS.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- the network of the letter `l` applied to the bitset `V`, masked to `N = 306936` bits -/
@[expose] noncomputable def gatherL (l V : ℕ) : ℕ := (planeL NW l V) &&& (2 ^ 306936 - 1)

theorem gatherL_lt (l V : ℕ) : gatherL l V < 2 ^ 306936 := by
  unfold gatherL
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

/-- **gather**: bit `x ← V[L_l x]`, for both even (`netF`) and odd (`netR`) letters. -/
theorem gatherL_bit {l V : ℕ} (hl : l < 26) (_hV : V < 2 ^ 306936) {x : ℕ} (hx : x < 306936) :
    (gatherL l V).testBit x = V.testBit (LN NW l x) := by
  unfold gatherL
  rw [Nat.testBit_and, testBit_planeL (nv_LN hl) V x, Nat.testBit_two_pow_sub_one]
  simp [hx]

/-- the networks of the letters of `w`, leftmost letter first -/
@[expose] noncomputable def gatherW : List ℕ → ℕ → ℕ
  | [], V => V
  | l :: w, V => gatherW w (gatherL l V)

theorem gatherW_lt {w : List ℕ} {V : ℕ} (hV : V < 2 ^ 306936) : gatherW w V < 2 ^ 306936 := by
  induction w generalizing V with
  | nil => exact hV
  | cons l w ih => exact ih (gatherL_lt l V)

theorem gatherW_bit {w : List ℕ} {V : ℕ} (hw : ∀ l ∈ w, l < 26) (hV : V < 2 ^ 306936) {x : ℕ}
    (hx : x < 306936) : (gatherW w V).testBit x = V.testBit (evW w x) := by
  induction w generalizing V with
  | nil => rfl
  | cons l w ih =>
    have hl : l < 26 := hw l List.mem_cons_self
    have hw' : ∀ z ∈ w, z < 26 := fun z hz => hw z (List.mem_cons_of_mem _ hz)
    have hlt : evW w x < 306936 := (apWord_ev w hw' x hx).2
    show (gatherW w (gatherL l V)).testBit x = V.testBit (evW (l :: w) x)
    rw [ih hw' (gatherL_lt l V), gatherL_bit hl hV hlt]
    rfl

-- kernel sanity: the all-ones vector is fixed by the network of the letter `0` (a full 2^19-bit pass)
set_option maxRecDepth 100000 in
set_option profiler true in
theorem gatherL_ones0 : gatherL 0 (2 ^ 306936 - 1) = 2 ^ 306936 - 1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S

module

public import Certificates.Kernel.Sporadic.Fi24Base.Glue
public import Certificates.Kernel.Sporadic.Fi24OrbL.Bridge
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Classes

/-!
# Fixed-point counts of `Fi24'` elements in the 306936-point action

`fi24_fix_sound`: if the corpus Benes/bitset checker `fixOK (planeL NW) w c` accepts the word `w`
(in the 26 chain letters), then `wordElt w ∈ J` has exactly `c` fixed points on `Fin 306936`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

theorem card_fix_eq {G : Type*} [Group G] {n : ℕ} [MulAction G (Fin n)] {T : Table} {g : G}
    (h : Rep n T g) :
    ((List.range n).filter fun i => ap T i == i).length =
      Nat.card {x : Fin n // g • x = x} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, CFSG.KS.Fi24FixP.len_filter_range,
    ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hi, he⟩
    refine ⟨⟨i, hi⟩, ?_, rfl⟩
    rw [h i hi, idx_of_lt g hi] at he
    exact Fin.ext he
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.isLt, ?_⟩
    rw [h x.val x.isLt, idx_of_lt g x.isLt, hx]

/-- `fixCount24 T` counts fixed points of any table representing `g`. -/
theorem fixCount24_eq_card {T : Table} {g : J} (h : Rep 306936 T g) :
    fixCount24 T = Nat.card {x : Fin 306936 // g • x = x} :=
  card_fix_eq h

/-- **Soundness of the fixed-point checker.** If the kernel Benes/bitset counter accepts the word
`w` (26 chain letters) with count `c`, the element `wordElt w ∈ J` fixes exactly `c` points. -/
theorem fi24_fix_sound {w : List ℕ} (hw : ∀ l ∈ w, l < 26) {c : ℕ}
    (h : fixOK (planeL CFSG.KD.Fi24Net.NW) w c = true) :
    Nat.card {x : Fin 306936 // wordElt w • x = x} = c := by
  have hw' : ∀ z ∈ w, z < (CFSG.Sporadic.Fi24.letters).size := by
    intro z hz
    rw [letters_size_eq]
    exact hw z hz
  rw [← fixCount24_eq_card (rep_wordTable w hw')]
  exact CFSG.KS.Fi24FixP.fixCount24_of (L := CFSG.Sporadic.Fi24.letters)
    (σ := CFSG.KS.Fi24Net.LN CFSG.KD.Fi24Net.NW) (A := planeL CFSG.KD.Fi24Net.NW)
    (fun l hl x hx => CertificateChecks.KernelFi24OrbL.letters_LN l hl x hx)
    (fun _ hl _ hx => LN_lt hl hx) (fun _ hl _ hq => LN_lt19 hl hq)
    (fun _ hl v q _ => CFSG.KS.Fi24NetPt.testBit_planeL (nv_LN hl) v q) hw h

end CFSG.LeanEval.Ore.Fi24Fix

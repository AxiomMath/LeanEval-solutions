module

public import LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG.DataOkG
public import Certificates.Kernel.KDense.Y443.Base

/-!
# G27: extended kernel-dense table — `item_cong2`, `item_ne2`

Versions of `item_cong`/`item_ne` for the extended table `KDTG.T2` (using `data_ok2`): a verified chunk plan yields `Cong5D` of the evaluated words resp. `wordLin` inequality.
-/

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG

open CFSG.KC CFSG.KC.KDense CFSG.KC.KDense.Y443 CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443
open CertificateChecks.KernelKDense CertificateChecks.KernelKDense.Y443

/-- `item_cong` for the extended table -/
theorem item_cong2 {p : List (List Native.Gen × List Native.Gen)} {S : ℕ → St} {CH : ℕ → ℕ} {nch : ℕ}
    {IT : List ℕ} (hL : pairsLetterOK p = true) (hS : ∀ x < 3, S x = CFSG.KD.KDF.I x)
    (hplan : planOK (words p) CH nch IT = true)
    (hch : ∀ k < nch, chunkOK CFSG.KD.KDF.F CFSG.KD.KDTG.T2 (words p) S (CH k) = true)
    (t : ℕ) (ht : t < IT.length) (hk : IT[t]! / 4 % 2 = 0) :
    (∀ g ∈ (p.getD t ([], [])).1, g.validB = true) ∧ (∀ g ∈ (p.getD t ([], [])).2, g.validB = true) ∧
      Cong5D (Native.evalWord (p.getD t ([], [])).1 (wit (IT[t]! % 4)))
        (Native.evalWord (p.getD t ([], [])).2 (wit (IT[t]! % 4))) := by
  have h := plan_sound data_ok2 (words p) (words_letterOK hL) S wit (rep_wit hS) CH nch IT hplan
    hch t ht
  rw [words_even, words_odd] at h
  exact ⟨h.1, h.2.1, h.2.2.1 hk⟩

/-- `item_ne` for the extended table -/
theorem item_ne2 {p : List (List Native.Gen × List Native.Gen)} {S : ℕ → St} {CH : ℕ → ℕ} {nch : ℕ}
    {IT : List ℕ} (hL : pairsLetterOK p = true) (hS : ∀ x < 3, S x = CFSG.KD.KDF.I x)
    (hplan : planOK (words p) CH nch IT = true)
    (hch : ∀ k < nch, chunkOK CFSG.KD.KDF.F CFSG.KD.KDTG.T2 (words p) S (CH k) = true)
    (t : ℕ) (ht : t < IT.length) (hk : IT[t]! / 4 % 2 = 1) :
    wordLin (p.getD t ([], [])).1 ≠ wordLin (p.getD t ([], [])).2 := by
  have h := plan_sound data_ok2 (words p) (words_letterOK hL) S wit (rep_wit hS) CH nch IT hplan
    hch t ht
  rw [words_even, words_odd] at h
  obtain ⟨k, hk', hne⟩ := h.2.2.2 hk
  exact wordLin_ne_of_res5_ne h.1 h.2.1 hk' hne

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.G27.Id.TabG

end

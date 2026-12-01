module

public import Certificates.Kernel.Sporadic.ON2.Split
public import CFSG.Sporadic.ON.Lines

public section

/-! # FixKit for `O'N`, `J`: the negation table

Proves that the negation table of the corpus orbit data agrees with the tree `ONW2.NEG`
(`negT_tab`), so that the packed negation table can be linked to the corpus.
-/

set_option maxRecDepth 400000

namespace CertificateChecks.KernelSpor.ON2

open CFSG.KC.Enum CFSG.KS CFSG.KS.ON CFSG.F3.Native CFSG.Sporadic.Fi23.Native
open CFSG.Sporadic.ON.Native CFSG.Sporadic.ON.Kernel CFSG.ONSchreier.Native CFSG.Sporadic.Th.Native
open CertificateChecks.KernelSpor.ON (cols_of canon_of list_eq strictB_eq' pt_of)

/-- the negation table of the corpus is the tree `ONW2.NEG` (this is the content of `neg_ok`). -/
theorem negT_tab {i : Nat} (hi : i < 245520) :
    ap (negTable (orbitData ()) posOrb) i = tab ONW2.NEG i := by
  have hidx := index_sound keys2 canon2 (pt_of sortAll fun _ => rfl)
  have e := pt_of negAll (fun _ => rfl) i hi
  unfold negAt at e
  rw [strictB_eq'] at e
  obtain ⟨h1, h2⟩ := (bAnd_iff _ _).1 e
  obtain ⟨h3, -⟩ := (bAnd_iff _ _).1 h2
  have hj : tab ONW2.NEG i < 245520 := Nat.blt_eq ▸ h1
  have hk : key ONW.K (tab ONW2.NEG i) = vneg (key ONW.K i) := Nat.eq_of_beq_eq_true h3
  have hneg : (orbitData ()).keys[i]!.neg = (orbitData ()).keys[tab ONW2.NEG i]! := by
    rw [key_get hi, key_get hj, wOfK_vneg (canon2 i hi), hk]
  unfold ap negTable posOrb
  rw [getElem!_pos _ i (by simp [keys2]; omega), Array.getElem_map, ← getElem!_pos _ i (by simp [keys2]; omega),
    hneg, hidx _ hj, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

end CertificateChecks.KernelSpor.ON2

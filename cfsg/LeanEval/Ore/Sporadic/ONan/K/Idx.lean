module

public import CFSG.Sporadic.ON.Lines
public import Certificates.Kernel.Sporadic.ONC.Lines
public import Certificates.Kernel.Sporadic.ONC.FinalBase

/-!
# O'Nan, class certificate of `L3(7):2`: index-level access to the corpus action

* `wap w x`: the image of the vector index `x` under the word `w` in `ga` (letter `0`) and `gb`
  (letter `≥ 1`), computed with the kernel tables `tab ONW.A`, `tab ONW.B`;
* `lv x`: the line of the vector index `x` (kernel table `r32 LF`).
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.ONK

open CFSG.KC.Enum CFSG.KS CFSG.KS.ON CFSG.KS.PEnum CFSG.KS.TBfs CFSG.KS.PC CFSG.KS.ONC
open CertificateChecks.KernelSpor CertificateChecks.KernelSpor.ONC
open CFSG.Sporadic.ON CFSG.Sporadic.ON.Native CFSG.F3.Native CFSG.Sporadic.Fi23.Native
open CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm.Native

/-- one letter on indices -/
@[expose] noncomputable def stp (l x : ℕ) : ℕ := if l = 0 then tab ONW.A x else tab ONW.B x

/-- a word acts on indices (rightmost letter first) -/
@[expose] noncomputable def wap (w : List ℕ) (x : ℕ) : ℕ := w.foldr stp x

/-- the group element of a word -/
@[expose] noncomputable def gl (l : ℕ) : J := if l = 0 then ga else gb

@[expose] noncomputable def gw (w : List ℕ) : J := (w.map gl).prod

/-- the line (as a number) of a vector index -/
@[expose] noncomputable def lv (x : ℕ) : ℕ := r32 LF x

theorem idx_ga {x : ℕ} (hx : x < nPts) : idx nPts ga x = tab ONW.A x := by
  exact (rep_ga x hx).symm.trans (alpha_ap hx)

theorem idx_gb {x : ℕ} (hx : x < nPts) : idx nPts gb x = tab ONW.B x := by
  exact (rep_gb x hx).symm.trans (beta_ap hx)

theorem idx_gl (l : ℕ) {x : ℕ} (hx : x < nPts) : idx nPts (gl l) x = stp l x ∧ stp l x < nPts := by
  unfold gl stp
  split_ifs
  · exact ⟨idx_ga hx, (tabs_lt hx).1⟩
  · exact ⟨idx_gb hx, (tabs_lt hx).2⟩

theorem idx_gw (w : List ℕ) : ∀ {x : ℕ}, x < nPts → idx nPts (gw w) x = wap w x ∧ wap w x < nPts := by
  induction w with
  | nil => intro x hx; simp [gw, wap, idx_one, hx]
  | cons l w ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih hx
    obtain ⟨h3, h4⟩ := idx_gl l h2
    simp only [gw, List.map_cons, List.prod_cons, wap, List.foldr_cons] at *
    rw [idx_mul, h1, h3]
    exact ⟨rfl, h4⟩

theorem lineF_val (k : Fin nPts) : (lineF k).val = lv k.val := by
  have := (lineT_facts.2 k.val k.isLt)
  exact this

end CFSG.LeanEval.Ore.ONK

module

public import LeanEval.Ore.Sporadic.ONS.Model

public section

namespace CFSG.LeanEval.Ore.ONS

open Equiv CFSG.Sporadic.ON CFSG.Sporadic.ON.Native Matrix CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native

theorem sel_size_four : CFSG.Sporadic.ON.Native.sel.size = 4 := by decide

theorem idx_even_J {j : ℕ} (hj : j < 4) {x : ℕ} (hx : x < nPts) :
    idx nPts (CFSG.Sporadic.ON.gs j) x = CertificateChecks.KernelSpor.ONC.LJ (2 * j) x := by
  have h := CFSG.Sporadic.ON.rep_letters j (by rw [CFSG.Sporadic.ON.letters_size, sel_size_four]; omega) x hx
  have h2 := (CertificateChecks.KernelSpor.ONC.letters_LJ.2 (2 * j) (by omega) x hx)
  exact h.symm.trans h2

open CertificateChecks.KernelSpor.ONC in
theorem idx_odd_J {j : ℕ} (hj : j < 4) {x : ℕ} (hx : x < nPts) :
    idx nPts (CFSG.Sporadic.ON.gs j)⁻¹ x = LJ (2 * j + 1) x := by
  have hy : idx nPts (CFSG.Sporadic.ON.gs j)⁻¹ x < nPts := idx_lt _ hx
  have e : LJ (2 * j) (idx nPts (CFSG.Sporadic.ON.gs j)⁻¹ x) = x := by
    rw [← idx_even_J hj hy, idx_idx_inv]
  have := (inv_pt hj hy).2.2
  rw [e] at this
  exact this.symm

open CertificateChecks.KernelSpor.ONC in
theorem idx_pairG {l : ℕ} (hl : l < 8) {x : ℕ} (hx : x < nPts) :
    idx nPts (pairG CFSG.Sporadic.ON.gs l) x = LJ l x := by
  unfold pairG
  split_ifs with h
  · have := idx_even_J (j := l / 2) (by omega) hx
    rwa [show 2 * (l / 2) = l by omega] at this
  · have := idx_odd_J (j := l / 2) (by omega) hx
    rwa [show 2 * (l / 2) + 1 = l by omega] at this

theorem rho_letter {l : ℕ} (hl : l < 8) (x : ℕ) (hx : x < nPts) :
    (ρ (pairG CFSG.Sporadic.ON.gs l) ⟨x, hx⟩).val = LL l x := by
  rw [ρ_val]
  exact congrArg pi (idx_pairG hl (piInv_lt hx))

end CFSG.LeanEval.Ore.ONS

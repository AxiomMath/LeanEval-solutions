module

public import LeanEval.Ore.Sporadic.ONS.JLevel
public import Certificates.Kernel.SporCovBase.ONGlue

/-!
# O'Nan: words in the generators `ga, gb` evaluated pointwise through the kernel tables
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.ONS

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.ON CFSG.Sporadic.ON.Native
  CFSG.KC.SporCov CFSG.KD.SporCov CFSG.Sporadic.Th CFSG.Perm CFSG.KS.ON CertificateChecks.KernelSpor

/-- letters (the FixKit alphabet): `0 = ga`, `1 = ga⁻¹`, `2 = gb`, `3 = gb⁻¹`, otherwise `1` -/
@[expose] noncomputable def letterW : ℕ → J
  | 0 => ga
  | 1 => ga⁻¹
  | 2 => gb
  | 3 => gb⁻¹
  | _ => 1

@[expose] noncomputable def evalW (w : List ℕ) : J := (w.map letterW).prod

@[expose] noncomputable def repW (U V : List ℕ) : J :=
  evalW U * evalW V * (evalW U)⁻¹ * (evalW V)⁻¹

@[expose] noncomputable def Tf (l y : ℕ) : ℕ :=
  if l = 0 then tab ONW.A y else if l = 1 then tab ONW.U0 y else if l = 2 then tab ONW.B y
  else if l = 3 then tab ONW.U1 y else y

@[expose] noncomputable def Tfi (l y : ℕ) : ℕ :=
  if l = 0 then tab ONW.U0 y else if l = 1 then tab ONW.A y else if l = 2 then tab ONW.U1 y
  else if l = 3 then tab ONW.B y else y

theorem Tf_eq (l : ℕ) {y : ℕ} (hy : y < nPts) : Tf l y = idx nPts (letterW l) y := by
  rcases l with _ | _ | _ | _ | l
  · simp only [Tf, letterW, if_true]; exact CFSG.KD.SporCovBase.ON.hA y hy
  · simp only [Tf, letterW]; simp; exact CFSG.KD.SporCovBase.ON.hAi y hy
  · simp only [Tf, letterW]; simp; exact CFSG.KD.SporCovBase.ON.hB y hy
  · simp only [Tf, letterW]; simp; exact CFSG.KD.SporCovBase.ON.hBi y hy
  · simp only [Tf, letterW]; simp [idx_one]

theorem Tfi_eq (l : ℕ) {y : ℕ} (hy : y < nPts) : Tfi l y = idx nPts (letterW l)⁻¹ y := by
  rcases l with _ | _ | _ | _ | l
  · simp only [Tfi, letterW, if_true]; exact CFSG.KD.SporCovBase.ON.hAi y hy
  · simp only [Tfi, letterW, inv_inv]; simp; exact CFSG.KD.SporCovBase.ON.hA y hy
  · simp only [Tfi, letterW]; simp; exact CFSG.KD.SporCovBase.ON.hBi y hy
  · simp only [Tfi, letterW, inv_inv]; simp; exact CFSG.KD.SporCovBase.ON.hB y hy
  · simp only [Tfi, letterW]; simp [idx_one]

/-- forward application of a word -/
@[expose] noncomputable def wA (w : List ℕ) (y : ℕ) : ℕ := w.foldr (fun l z => Tf l z) y

/-- application of the inverse of a word -/
@[expose] noncomputable def wAi (w : List ℕ) (y : ℕ) : ℕ := w.foldl (fun z l => Tfi l z) y

theorem wA_lt : ∀ (w : List ℕ) {y : ℕ}, y < nPts → wA w y < nPts
  | [], _, hy => hy
  | l :: w, y, hy => by
    show Tf l (wA w y) < nPts
    rw [Tf_eq l (wA_lt w hy)]
    exact idx_lt _ (wA_lt w hy)

theorem idx_evalW : ∀ (w : List ℕ) {y : ℕ}, y < nPts → idx nPts (evalW w) y = wA w y
  | [], y, hy => by simp [evalW, wA, idx_one]
  | l :: w, y, hy => by
    unfold evalW
    rw [List.map_cons, List.prod_cons, idx_mul]
    show idx nPts (letterW l) (idx nPts (evalW w) y) = Tf l (wA w y)
    rw [idx_evalW w hy, Tf_eq l (wA_lt w hy)]

theorem wAi_lt : ∀ (w : List ℕ) {y : ℕ}, y < nPts → wAi w y < nPts
  | [], _, hy => hy
  | l :: w, y, hy => by
    show wAi w (Tfi l y) < nPts
    refine wAi_lt w ?_
    rw [Tfi_eq l hy]; exact idx_lt _ hy

theorem idx_evalW_inv : ∀ (w : List ℕ) {y : ℕ}, y < nPts → idx nPts (evalW w)⁻¹ y = wAi w y
  | [], y, hy => by simp [evalW, wAi, idx_one]
  | l :: w, y, hy => by
    unfold evalW
    rw [List.map_cons, List.prod_cons, mul_inv_rev, idx_mul]
    show idx nPts (List.prod (List.map letterW w))⁻¹ (idx nPts (letterW l)⁻¹ y) = wAi w (Tfi l y)
    rw [← Tfi_eq l hy]
    exact idx_evalW_inv w (by rw [Tfi_eq l hy]; exact idx_lt _ hy)

/-- pointwise application of the representative `repW U V` -/
@[expose] noncomputable def repApp (U V : List ℕ) (y : ℕ) : ℕ :=
  wA U (wA V (wAi U (wAi V y)))

theorem idx_repW (U V : List ℕ) {y : ℕ} (hy : y < nPts) :
    idx nPts (repW U V) y = repApp U V y := by
  unfold repW repApp
  rw [idx_mul, idx_mul, idx_mul, idx_evalW_inv V hy, idx_evalW_inv U (wAi_lt V hy),
    idx_evalW V (wAi_lt U (wAi_lt V hy)), idx_evalW U (wA_lt V (wAi_lt U (wAi_lt V hy)))]

end CFSG.LeanEval.Ore.ONS

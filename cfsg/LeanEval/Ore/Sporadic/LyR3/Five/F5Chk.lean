module

public import LeanEval.Ore.Sporadic.LyR3.Five.F5Def

/-!
# Ly 5A, part (b): the kernel checks (definitions and their group-theoretic meaning)
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.F5

open CFSG.KC.Enum CFSG.KS CFSG.KC.Ord CFSG.KS.SporSch.LyM CFSG.KD.OrdLy
open CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.He.Native CFSG.Sporadic.Ly.Native
open CertificateChecks.KernelSporSch CertificateChecks.KernelSporSch.LyBS
open CertificateChecks.KernelSporSch.LyBSF CertificateChecks.KernelSporSch.LySv
open CertificateChecks.KernelSporSch.LySvF CertificateChecks.KernelSporSch.LyFL
open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier
open CFSG.LeanEval.Ore.LyR3.Kit (pk wd pk_rep invW)

local notation "U" X:max => unpackL 111 12 1332 X

@[expose] def nxBlobs : List Nat := [nxBlob0, nxBlob1, nxBlob2, nxBlob3, nxBlob4, nxBlob5]

/-- index of `Φ k * r_i` -/
@[expose] def nx (i k : ℕ) : ℕ := ((nxBlobs.getD i 0) >>> (14 * k)) % 16384

@[expose] def cv (k : ℕ) : ℕ := (certBlob >>> (20 * k)) % 1048576

@[expose] def ci (k : ℕ) : ℕ := cv k % 64

@[expose] def cw (k : ℕ) : ℕ := cv k / 64

@[expose] noncomputable def tau (i : ℕ) : Nat := pk (tWs.getD i [])

@[expose] noncomputable def tauI (i : ℕ) : Nat := pk (invW (tWs.getD i []))

@[expose] noncomputable def tauJ (i : ℕ) : J := wd (tWs.getD i [])

/-- closure of the table under right multiplication by the root `r_i` -/
@[expose] noncomputable def chkC (i lo n : ℕ) : Bool :=
  (List.range n).all fun d => force (lo + d) fun k =>
    Nat.beq (mul (T k) (R i)) (T (nx i k)) && decide (nx i k < 15625)

/-- `Φ k = [τ_i, Φ w]` -/
@[expose] noncomputable def chkV (lo n : ℕ) : Bool :=
  (List.range n).all fun d => force (lo + d) fun k => force (ci k) fun i => force (cw k) fun w =>
    Nat.beq (mul (mul (tau i) (T w)) (tauI i)) (mul (T k) (T w)) && decide (i < 38) && decide (w < 15625)

/-- fingerprint of a packed matrix: 12-bit fields at the offsets `fpOffs` -/
@[expose] def fpOffs : List Nat := fpOffsData

@[expose] def fpOf (X : Nat) : Nat :=
  (fpOffs.foldr (fun o acc => acc * 5 + (X >>> o) % 4096) 0)

@[expose] def fpTab (k : ℕ) : Nat := (fpBlob >>> (fpBits * k)) % 2 ^ fpBits

/-- the baked fingerprint of `T k` is right -/
@[expose] noncomputable def chkF (lo n : ℕ) : Bool :=
  (List.range n).all fun d => force (lo + d) fun k => Nat.beq (fpOf (T k)) (fpTab k)

@[expose] noncomputable def chkP : Bool :=
  (List.range 6).all fun i => Nat.beq (pw (R i) 5) ONE

end CFSG.LeanEval.Ore.LyR3.F5

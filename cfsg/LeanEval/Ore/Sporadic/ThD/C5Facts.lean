module

public import Certificates.Kernel.ThCent.C5Glue

/-!
# The centraliser `L = C(c5)` of the corpus `5A` element: kernel facts about `u0 = el5 1`

Generated data (`numerics/th-k/c5data2.py`): `centIdx` = the 30 indices of `L` commuting with `u0`,
`repIdx` = 100 indices of `L` with pairwise distinct conjugates `g u0 g⁻¹`.
-/

public section

namespace CertificateChecks.KernelThList

open CFSG.Sporadic.Th CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec CFSG.KC.Th.Spec.FwdRel
  CFSG.KC.ThCent CFSG.KD.ThCent.L CFSG.KD.ThCent.L CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFiveNative CFSG.KD CFSG.KD.ThCent

/-- packed matrix of `el5 i` -/
@[expose] noncomputable def Ew (i : ℕ) : ℕ :=
  wordR ThS.c ThS.rm ThS.ONE V5 ((L5.E.getD i ([], [], 0)).1)

@[expose] def invL (r : ℕ) : ℕ :=
  if r = 19 then 114 else if r = 114 then 19 else if r = 99 then 115 else if r = 115 then 99 else r

/-- packed matrix of the inverse word -/
@[expose] noncomputable def Einv (i : ℕ) : ℕ :=
  wordR ThS.c ThS.rm ThS.ONE V5 (((L5.E.getD i ([], [], 0)).1.reverse).map invL)

@[expose] def centIdx : List ℕ := [0, 1, 2, 87, 106, 125, 144, 163, 182, 183, 250, 267, 330, 346, 404, 2712, 2801, 2884, 2929, 2964, 2982, 2989, 2991, 2992, 2994, 2995, 2996, 2997, 2998, 2999]
@[expose] def repIdx : List ℕ := [0, 3, 4, 5, 6, 7, 8, 11, 17, 23, 28, 29, 30, 34, 35, 36, 42, 43, 44, 48, 49, 50, 56, 57, 58, 62, 63, 64, 77, 82, 83, 90, 115, 120, 121, 128, 153, 158, 159, 166, 190, 191, 192, 199, 200, 204, 206, 219, 231, 234, 235, 243, 244, 275, 281, 285, 287, 312, 315, 324, 353, 359, 363, 365, 389, 392, 400, 432, 465, 487, 494, 495, 520, 525, 600, 628, 647, 654, 655, 679, 684, 756, 783, 802, 809, 810, 831, 836, 922, 943, 949, 977, 1073, 1093, 1123, 1212, 1228, 1360, 1474, 1490]

@[expose] noncomputable def mB (X Y : ℕ) : ℕ := mulB ThS.c ThS.rm X Y

theorem k_order3 : mB (mB (Ew 1) (Ew 1)) (Ew 1) = ThS.ONE ∧ Ew 1 ≠ ThS.ONE := by
  decide +kernel

theorem k_cent : centIdx.Nodup ∧ (∀ i ∈ centIdx, i < 3000) ∧
    ∀ i ∈ centIdx, mB (Ew i) (Ew 1) = mB (Ew 1) (Ew i) := by
  decide +kernel

theorem k_conj : repIdx.Nodup ∧ (∀ i ∈ repIdx, i < 3000) ∧
    (∀ i ∈ repIdx, mB (Ew i) (Einv i) = ThS.ONE) ∧
    (repIdx.map fun i => mB (mB (Ew i) (Ew 1)) (Einv i)).Nodup := by
  decide +kernel

theorem k_c5 : mB (mB (mB (mB C5 C5) C5) C5) C5 = ThS.ONE ∧ C5 ≠ ThS.ONE := by
  decide +kernel

theorem k_Ew0 : Ew 0 = ThS.ONE := by
  decide +kernel

theorem k_inv2 : 2996 ∈ centIdx ∧ mB (Ew 2996) (Ew 2996) = ThS.ONE ∧ Ew 2996 ≠ ThS.ONE := by
  decide +kernel

end CertificateChecks.KernelThList

end

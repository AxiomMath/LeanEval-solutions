module

public import LeanEval.Ore.Sporadic.LyR3.Kit
public import LeanEval.Ore.Sporadic.LyR3.Five.F5Data
public import Certificates.Kernel.SporSch.Ly.FiveLanes

/-!
# Ly 5A, part (b): the table `Φ k = r0^a0 ⋯ r5^a5` of the Sylow-5 subgroup of `K` (packed and as group elements)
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

theorem repM_pow' {X : Mat} {g : J} (hX : RepM X g) (n : ℕ) : RepM (powM 5 111 X n) (g ^ n) := by
  unfold RepM at *
  rw [toMat_powM, hX, mat_pow']

/-- packed root -/
@[expose] noncomputable def R (j : ℕ) : Nat := pk (rWs.getD j [])

/-- group root -/
@[expose] noncomputable def g (j : ℕ) : J := wd (rWs.getD j [])

@[expose] noncomputable def Lo (l : ℕ) : Nat :=
  mul (mul (pw (R 0) (l % 5)) (pw (R 1) (l / 5 % 5))) (pw (R 2) (l / 25))

@[expose] noncomputable def Hi (h : ℕ) : Nat :=
  mul (mul (pw (R 3) (h % 5)) (pw (R 4) (h / 5 % 5))) (pw (R 5) (h / 25))

/-- evaluate the index to a literal before use (call-by-value, so that the kernel shares `Lo l`, `Hi h`) -/
@[expose] def force {α : Type} (y : Nat) (k : Nat → α) : α :=
  match y with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem force_eq {α : Type} (y : Nat) (k : Nat → α) : force y k = k y := by
  cases y <;> rfl

/-- packed `Φ k` -/
@[expose] noncomputable def T (k : ℕ) : Nat :=
  force (k % 125) fun l => force (k / 125) fun h => mul (Lo l) (Hi h)

theorem T_eq (k : ℕ) : T k = mul (Lo (k % 125)) (Hi (k / 125)) := by
  unfold T; rw [force_eq, force_eq]

@[expose] noncomputable def LoJ (l : ℕ) : J := g 0 ^ (l % 5) * g 1 ^ (l / 5 % 5) * g 2 ^ (l / 25)

@[expose] noncomputable def HiJ (h : ℕ) : J := g 3 ^ (h % 5) * g 4 ^ (h / 5 % 5) * g 5 ^ (h / 25)

@[expose] noncomputable def Phi (k : ℕ) : J := LoJ (k % 125) * HiJ (k / 125)

theorem R_rep (j : ℕ) : RepM (U (R j)) (g j) ∧ vld (R j) = true := pk_rep _

theorem pw_rep {X : Nat} {x : J} (h : RepM (U X) x) (v : vld X = true) (n : ℕ) :
    RepM (U (pw X n)) (x ^ n) ∧ vld (pw X n) = true := by
  have h1 := repM_pow' h n
  rw [(powE v n).1] at h1
  exact ⟨h1, (powE v n).2⟩

theorem Lo_rep (l : ℕ) : RepM (U (Lo l)) (LoJ l) ∧ vld (Lo l) = true := by
  obtain ⟨a0, v0⟩ := pw_rep (R_rep 0).1 (R_rep 0).2 (l % 5)
  obtain ⟨a1, v1⟩ := pw_rep (R_rep 1).1 (R_rep 1).2 (l / 5 % 5)
  obtain ⟨a2, v2⟩ := pw_rep (R_rep 2).1 (R_rep 2).2 (l / 25)
  unfold Lo LoJ
  have b01 := RepM.mul a0 a1
  rw [mulE v0 v1] at b01
  have := RepM.mul b01 a2
  rw [mulE (mulV v0 v1) v2] at this
  exact ⟨this, mulV (mulV v0 v1) v2⟩

theorem Hi_rep (h : ℕ) : RepM (U (Hi h)) (HiJ h) ∧ vld (Hi h) = true := by
  obtain ⟨a0, v0⟩ := pw_rep (R_rep 3).1 (R_rep 3).2 (h % 5)
  obtain ⟨a1, v1⟩ := pw_rep (R_rep 4).1 (R_rep 4).2 (h / 5 % 5)
  obtain ⟨a2, v2⟩ := pw_rep (R_rep 5).1 (R_rep 5).2 (h / 25)
  unfold Hi HiJ
  have b01 := RepM.mul a0 a1
  rw [mulE v0 v1] at b01
  have := RepM.mul b01 a2
  rw [mulE (mulV v0 v1) v2] at this
  exact ⟨this, mulV (mulV v0 v1) v2⟩

theorem T_rep (k : ℕ) : RepM (U (T k)) (Phi k) ∧ vld (T k) = true := by
  rw [T_eq]
  obtain ⟨a, va⟩ := Lo_rep (k % 125)
  obtain ⟨b, vb⟩ := Hi_rep (k / 125)
  have := RepM.mul a b
  rw [mulE va vb] at this
  exact ⟨this, mulV va vb⟩

end CFSG.LeanEval.Ore.LyR3.F5

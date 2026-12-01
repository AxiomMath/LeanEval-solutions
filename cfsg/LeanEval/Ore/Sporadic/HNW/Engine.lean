module

public import CFSG.Sporadic.HNSchreier.Faithful
public import CFSG.Sporadic.HNSchreier.Seeds
public import CFSG.Sporadic.HNSchreier.SeedsCheckInputs
public import CFSG.Certificates.Kernel.SporSch.LyMatSound
public import CFSG.Certificates.Kernel.Orders.HN.Checks.K
public import CFSG.Certificates.Kernel.Common.StrChars
public import CFSG.Sporadic.Schreier.LyWords
public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.Ore.Sporadic.HNData.Max

/-!
# HN: kernel-checked commutator witnesses in the 133-dimensional model over `𝔽₅`

Same scheme as `LyR3/EvenWit.lean`: matrices are packed into natural numbers (`mulR`, generic
`constsOK 5 13 1729 133 9`), `PR X g` says that the packed matrix `X` is the matrix of `g ∈ JH`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.KC.Ord CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier
  CFSG.Sporadic.HNSchreier.Native CFSG.Sporadic.LySchreier CFSG.KD.OrdHN

#ks_chars_of CFSG.LeanEval.Ore.HNW.SA CFSG.Sporadic.HN.Native.seedA
#ks_chars_of CFSG.LeanEval.Ore.HNW.SB CFSG.Sporadic.HN.Native.seedB

local notation "U" X:max => unpackL 133 13 1729 X

@[expose] noncomputable def mul (X Y : Nat) : Nat := mulR 5 13 1729 133 9 L H CM RM X Y
@[expose] noncomputable def vld (X : Nat) : Bool := validM 5 (133 * 1729) L H X

/-- packed seeds -/
@[expose] noncomputable def pA : Nat := payRunP 5 133 13 1729 SA.chars 0 0 0
@[expose] noncomputable def pB : Nat := payRunP 5 133 13 1729 SB.chars 0 0 0

theorem rowsA_pack : rowsA = U pA := by
  have := payRunP_eq (p := 5) (d := 133) (w := 13) (S := 1729) SA.chars (by norm_num)
    (by norm_num) (by norm_num)
  rw [pA, ← this]
  unfold rowsA
  rw [← SA.eq]

theorem rowsB_pack : rowsB = U pB := by
  have := payRunP_eq (p := 5) (d := 133) (w := 13) (S := 1729) SB.chars (by norm_num)
    (by norm_num) (by norm_num)
  rw [pB, ← this]
  unfold rowsB
  rw [← SB.eq]

/-- `X` is a valid packed matrix representing `g` -/
@[expose] def PR (X : Nat) (g : JH) : Prop := vld X = true ∧ toMat 5 133 (U X) = matJ g

theorem PR.mul {X Y : Nat} {g h : JH} (hX : PR X g) (hY : PR Y h) : PR (mul X Y) (g * h) := by
  obtain ⟨vX, eX⟩ := hX
  obtain ⟨vY, eY⟩ := hY
  have := mulR_eq (CFSG.KD.OrdHN.consts) vX vY
  refine ⟨this.2, ?_⟩
  change toMat 5 133 (U (mulR 5 13 1729 133 9 L H CM RM X Y)) = _
  rw [← this.1, toMat_mulM, eX, eY]
  exact (rfl : CFSG.Sporadic.F5.mat hnsData (g * h) = CFSG.Sporadic.F5.mat hnsData g * CFSG.Sporadic.F5.mat hnsData h).symm

theorem PR.one : PR ONE 1 := by
  have := idM_eq (CFSG.KD.OrdHN.consts)
  refine ⟨this.2, ?_⟩
  rw [← this.1, toMat_idM]
  exact (rfl : CFSG.Sporadic.F5.mat hnsData (1 : JH) = 1).symm

theorem PR.unique {X : Nat} {g h : JH} (hg : PR X g) (hh : PR X h) : g = h :=
  matJ_injective (hg.2.symm.trans hh.2)

theorem PR.eq {X Y : Nat} {g h : JH} (hg : PR X g) (hh : PR Y h) (e : X = Y) : g = h :=
  PR.unique hg (e ▸ hh)

theorem PR_A : PR pA aJ := by
  have v : vld pA = true := by unfold vld pA; decide +kernel
  refine ⟨v, ?_⟩
  rw [← rowsA_pack, toMat_rowsA, mat_aJ]

theorem PR_B : PR pB bJ := by
  have v : vld pB = true := by unfold vld pB; decide +kernel
  refine ⟨v, ?_⟩
  rw [← rowsB_pack, toMat_rowsB, mat_bJ]

theorem PR_letter {G GI : ℕ → ℕ} {g : ℕ → JH} (hG : ∀ i, PR (G i) (g i))
    (hGI : ∀ i, PR (GI i) (g i)⁻¹) (l : Int) : PR (letterR G GI l) (letterVal g l) := by
  cases l with
  | ofNat k =>
    by_cases hk : k = 0
    · subst hk
      have e1 : letterR G GI (Int.ofNat 0) = GI 0 := rfl
      have e2 : letterVal g (Int.ofNat 0) = (g 0)⁻¹ := by simp [letterVal]
      rw [e1, e2]; exact hGI 0
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have e1 : letterR G GI (Int.ofNat (m + 1)) = G m := rfl
      have e2 : letterVal g (Int.ofNat (m + 1)) = g m := by simp [letterVal]
      rw [e1, e2]; exact hG m
  | negSucc k =>
    have e1 : letterR G GI (Int.negSucc k) = GI k := rfl
    have e2 : letterVal g (Int.negSucc k) = (g k)⁻¹ := by
      simp [letterVal, Int.negSucc_eq]
    rw [e1, e2]; exact hGI k

theorem strictN_val (y : Nat) (k : Nat → Nat) : CFSG.KC.Enum.strictN y k = k y := by
  cases y <;> rfl

theorem PR_wordR {G GI : ℕ → ℕ} {g : ℕ → JH} (hG : ∀ i, PR (G i) (g i))
    (hGI : ∀ i, PR (GI i) (g i)⁻¹) :
    ∀ (w : List Int) {X : Nat} {x : JH}, PR X x →
      PR (wordR 5 13 1729 133 9 L H CM RM G GI X w) (x * evalWord g w)
  | [], X, x, h => by
    have : wordR 5 13 1729 133 9 L H CM RM G GI X [] = X := rfl
    rw [this, evalWord_nil, mul_one]; exact h
  | l :: w, X, x, h => by
    have e : wordR 5 13 1729 133 9 L H CM RM G GI X (l :: w) =
        wordR 5 13 1729 133 9 L H CM RM G GI (mulR 5 13 1729 133 9 L H CM RM X (letterR G GI l)) w :=
      strictN_val _ (fun X => wordR 5 13 1729 133 9 L H CM RM G GI X w)
    rw [e, evalWord_cons, ← mul_assoc]
    exact PR_wordR hG hGI w (h.mul (PR_letter hG hGI l))

/-- packed word over a family of generators -/
@[expose] noncomputable def PW (G GI : ℕ → ℕ) (w : List Int) : Nat :=
  wordR 5 13 1729 133 9 L H CM RM G GI ONE w

theorem PR_PW {G GI : ℕ → ℕ} {g : ℕ → JH} (hG : ∀ i, PR (G i) (g i))
    (hGI : ∀ i, PR (GI i) (g i)⁻¹) (w : List Int) : PR (PW G GI w) (evalWord g w) := by
  have := PR_wordR hG hGI w PR.one
  rwa [one_mul] at this

/-- a successful packed check `x y = t y x` shows `t` is a commutator -/
theorem comm_of_check {T : Nat} {t : JH} (hT : PR T t) {X Y : Nat} {x y : JH}
    (hx : PR X x) (hy : PR Y y) (h : Nat.beq (mul X Y) (mul T (mul Y X)) = true) :
    t ∈ commutatorSet JH := by
  have e := Nat.eq_of_beq_eq_true h
  have h1 : PR (mul X Y) (x * y) := hx.mul hy
  have h2 : PR (mul T (mul Y X)) (t * (y * x)) := hT.mul (hy.mul hx)
  rw [← e] at h2
  have := h1.unique h2
  refine ⟨x, y, ?_⟩
  rw [commutatorElement_def]
  rw [this]; group

theorem PR_inv_of_check {X v : Nat} {g : JH} (hX : PR X g) (hv : vld v = true)
    (e : mul X v = ONE) : PR v g⁻¹ := by
  obtain ⟨vX, eX⟩ := hX
  have h := mulR_eq (CFSG.KD.OrdHN.consts) vX hv
  have h1 : mulM 5 133 (U X) (U v) = idM 133 := by
    rw [h.1]
    have : mulR 5 13 1729 133 9 L H CM RM X v = ONE := e
    rw [this]
    exact ((idM_eq (CFSG.KD.OrdHN.consts)).1).symm
  have h2 : matJ g * toMat 5 133 (U v) = 1 := by
    have := congrArg (toMat 5 133) h1
    rw [toMat_mulM, toMat_idM, eX] at this
    exact this
  refine ⟨hv, ?_⟩
  have h3 : matJ g⁻¹ * matJ g = 1 := by
    have h := congrArg (CFSG.Sporadic.F5.mat hnsData) (inv_mul_cancel g)
    exact h
  calc toMat 5 133 (U v) = (matJ g⁻¹ * matJ g) * toMat 5 133 (U v) := by rw [h3, Matrix.one_mul]
    _ = matJ g⁻¹ * (matJ g * toMat 5 133 (U v)) := Matrix.mul_assoc _ _ _
    _ = matJ g⁻¹ := by rw [h2, Matrix.mul_one]

@[expose] noncomputable def Gab (i : ℕ) : ℕ := if i = 0 then pA else pB
@[expose] noncomputable def GabI (i : ℕ) : ℕ := if i = 0 then pA else mul pB pB

theorem PR_Gab : ∀ i, PR (Gab i) (CFSG.LeanEval.Ore.HNData.abg i) := by
  intro i
  by_cases h : i = 0
  · subst h; exact PR_A
  · have : Gab i = pB := by simp [Gab, h]
    have e : CFSG.LeanEval.Ore.HNData.abg i = bJ := by simp [CFSG.LeanEval.Ore.HNData.abg, h]
    rw [this, e]; exact PR_B

theorem PR_GabI : ∀ i, PR (GabI i) (CFSG.LeanEval.Ore.HNData.abg i)⁻¹ := by
  intro i
  by_cases h : i = 0
  · subst h
    have e : CFSG.LeanEval.Ore.HNData.abg 0 = aJ := by simp [CFSG.LeanEval.Ore.HNData.abg]
    rw [show GabI 0 = pA by simp [GabI], e]
    exact PR_inv_of_check PR_A PR_A.1 (by unfold mul pA; decide +kernel)
  · have e : CFSG.LeanEval.Ore.HNData.abg i = bJ := by simp [CFSG.LeanEval.Ore.HNData.abg, h]
    rw [show GabI i = mul pB pB by simp [GabI, h], e]
    have hb2 : PR (mul pB pB) (bJ * bJ) := PR_B.mul PR_B
    have e3 : mul pB (mul pB pB) = ONE := by unfold mul pB; decide +kernel
    exact PR_inv_of_check PR_B hb2.1 e3

theorem matJ_pow (g : JH) (e : ℕ) : matJ (g ^ e) = matJ g ^ e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [pow_succ, pow_succ, ← ih]; rfl

@[expose] noncomputable def pwr (X e : Nat) : Nat := powR 5 13 1729 133 9 L H CM RM ONE X e

theorem PR_pow {X : Nat} {g : JH} (hX : PR X g) (e : ℕ) : PR (pwr X e) (g ^ e) := by
  obtain ⟨vX, eX⟩ := hX
  have h := powM_eq (CFSG.KD.OrdHN.consts) vX e
  refine ⟨h.2, ?_⟩
  change toMat 5 133 (U (powR 5 13 1729 133 9 L H CM RM ONE X e)) = _
  rw [← h.1, toMat_powM, eX, matJ_pow]

/-- the packed conjugator `E = s⁻¹ (r^k · s z s⁻¹)^m` and its inverse -/
@[expose] noncomputable def Eo (R Zp S SI k m : Nat) : Nat :=
  mul SI (pwr (mul (pwr R k) (mul S (mul Zp SI))) m)

@[expose] noncomputable def EIo (R Zp S SI k m : Nat) : Nat :=
  mul (pwr (mul (mul S (mul Zp SI)) (pwr R k)) m) S

/-- **Conjugation witness.** If `E` (built from `r`, `z`, `s`) is invertible and the conjugate
`E r E⁻¹` is a commutator `[x, y]` (checked on packed matrices), then `r` is a commutator. -/
theorem class_comm {R Zp S SI X Y : Nat} {r z s si x y : JH} (k m : ℕ)
    (hR : PR R r) (hZ : PR Zp z) (hS : PR S s) (hSI : PR SI si) (hX : PR X x) (hY : PR Y y)
    (hE : mul (Eo R Zp S SI k m) (EIo R Zp S SI k m) = ONE)
    (hc : Nat.beq (mul X Y) (mul (mul (Eo R Zp S SI k m) (mul R (EIo R Zp S SI k m))) (mul Y X))
      = true) : r ∈ commutatorSet JH := by
  have hU : PR (pwr R k) (r ^ k) := PR_pow hR k
  have hV : PR (mul S (mul Zp SI)) (s * (z * si)) := hS.mul (hZ.mul hSI)
  have hG := (hU.mul hV)
  have hD := PR_pow hG m
  have hEp : PR (Eo R Zp S SI k m) _ := hSI.mul hD
  have hDI := PR_pow (hV.mul hU) m
  have hEIp : PR (EIo R Zp S SI k m) _ := hDI.mul hS
  have hEI := PR_inv_of_check hEp hEIp.1 hE
  have hT : PR (mul (Eo R Zp S SI k m) (mul R (EIo R Zp S SI k m))) _ :=
    hEp.mul (hR.mul hEIp)
  have key := comm_of_check hT hX hY hc
  obtain ⟨a, b, hab⟩ := key
  have heq := PR.unique hEIp hEI
  rw [heq] at hab
  generalize (si * (r ^ k * (s * (z * si))) ^ m) = e at hab ⊢
  refine ⟨e⁻¹ * a * e, e⁻¹ * b * e, ?_⟩
  rw [commutatorElement_def] at hab ⊢
  have h1 : e⁻¹ * a * e * (e⁻¹ * b * e) * (e⁻¹ * a * e)⁻¹ * (e⁻¹ * b * e)⁻¹ =
      e⁻¹ * (a * b * a⁻¹ * b⁻¹) * e := by group
  rw [h1, hab]; group

end CFSG.LeanEval.Ore.HNW

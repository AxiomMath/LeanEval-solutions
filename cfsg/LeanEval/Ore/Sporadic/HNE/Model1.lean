module

public import LeanEval.Ore.Sporadic.HNE.ActHom
public import LeanEval.Ore.Sporadic.HNE.E4A0
public import LeanEval.Ore.Sporadic.HNE.E4A1
public import LeanEval.Ore.Sporadic.HNE.E4B0
public import LeanEval.Ore.Sporadic.HNE.E4B1
public import LeanEval.Ore.Sporadic.HNE.E4C0
public import LeanEval.Ore.Sporadic.HNE.E4C1
public import LeanEval.Ore.Sporadic.HNE.E4D

set_option maxRecDepth 100000

/-!
# `C(2B)`: the 1920-point model as a permutation representation of `<h1, h2> ≤ JH`
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open Matrix CFSG.LeanEval.Ore.Sporadic CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNW
  CFSG.LeanEval.Ore.HNData

/-- `JH` acts on `𝔽₅^133` through its matrices. -/
noncomputable instance JHact : MulAction JH (Fin 133 → ZMod 5) where
  smul g v := matJ g *ᵥ v
  one_smul v := by
    show matJ 1 *ᵥ v = v
    have : matJ (1 : JH) = 1 := rfl
    rw [this, Matrix.one_mulVec]
  mul_smul g h v := by
    show matJ (g * h) *ᵥ v = matJ g *ᵥ (matJ h *ᵥ v)
    have : matJ (g * h) = matJ g * matJ h := rfl
    rw [this, Matrix.mulVec_mulVec]

theorem smul_def (g : JH) (v : Fin 133 → ZMod 5) : g • v = matJ g *ᵥ v := rfl

/-- the `i`-th vector of the orbit -/
@[expose] def vv (i : Fin 1920) : Fin 133 → ZMod 5 := fun r => ((digit 4096 (Vh VT i) r : ℕ) : ZMod 5)

set_option exponentiation.threshold 2000 in
theorem Vh_lt (X i : ℕ) : Vh X i < 4096 ^ 133 := by
  unfold Vh dg
  have h : (2 : ℕ) ^ 1596 = 4096 ^ 133 := by norm_num
  have h1 : (X >>> (1596 * i)) &&& (2 ^ 1596 - 1) ≤ 2 ^ 1596 - 1 := Nat.and_le_right
  have h2 : 0 < 2 ^ 1596 := by positivity
  omega

theorem cV_vv (i : Fin 1920) : cV 4096 (vv i) = Vh VT i := by
  have h := vec_ok
  unfold vecOK at h
  rw [List.all_eq_true] at h
  have hr : redA 4096 5 133 (Vh VT i) = Vh VT i := beq_iff_eq.1 (h i.1 (List.mem_range.2 i.2))
  exact cV_digits (by norm_num) (by norm_num) _ (Vh_lt VT i) hr

theorem vv_inj : Function.Injective vv := by
  intro i j h
  have hij : Vh VT i = Vh VT j := by rw [← cV_vv, ← cV_vv, h]
  have hd := dist_ok
  unfold distOK at hd
  simp only [Bool.and_eq_true, List.all_eq_true] at hd
  obtain ⟨⟨⟨hmono, hrank⟩, hinv⟩, hbd⟩ := hd
  have hm : ∀ b, b < 1920 → ∀ a, a < b → dg 1596 KT a < dg 1596 KT b := by
    intro b
    induction b with
    | zero => intro _ a ha; omega
    | succ b ih =>
      intro hb a ha
      have hstep := of_decide_eq_true (hmono b (List.mem_range.2 (by omega)))
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h1 | h1
      · exact lt_trans (ih (by omega) a h1) hstep
      · rw [h1]; exact hstep
  have hri : dg 1596 KT (dg 11 RkT i) = Vh VT i := beq_iff_eq.1 (hrank i (List.mem_range.2 i.2))
  have hrj : dg 1596 KT (dg 11 RkT j) = Vh VT j := beq_iff_eq.1 (hrank j (List.mem_range.2 j.2))
  have hbi := of_decide_eq_true (hbd i (List.mem_range.2 i.2))
  have hbj := of_decide_eq_true (hbd j (List.mem_range.2 j.2))
  have hrr : dg 11 RkT i = dg 11 RkT j := by
    rcases lt_trichotomy (dg 11 RkT i) (dg 11 RkT j) with h1 | h1 | h1
    · have := hm _ hbj _ h1; omega
    · exact h1
    · have := hm _ hbi _ h1; omega
  have hsi : dg 11 SkT (dg 11 RkT i) = i := beq_iff_eq.1 (hinv i (List.mem_range.2 i.2))
  have hsj : dg 11 SkT (dg 11 RkT j) = j := beq_iff_eq.1 (hinv j (List.mem_range.2 j.2))
  apply Fin.ext
  rw [← hsi, ← hsj, hrr]

theorem permOK_lt {PT : ℕ} (hp : permOK PT = true) (i : Fin 1920) : dg 11 PT i < 1920 := by
  unfold permOK at hp
  rw [List.all_eq_true] at hp
  exact of_decide_eq_true (hp i.1 (List.mem_range.2 i.2))

theorem act_of_checks {X : ℕ} {Cl : List ℕ} {PT : ℕ} {h : JH} (hX : PR X h)
    (hc : colsOK X Cl = true) (ha : actOK Cl VT PT = true) (hp : permOK PT = true)
    (i : Fin 1920) :
    h • vv i = vv ⟨dg 11 PT i, permOK_lt hp i⟩ := by
  unfold colsOK at hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have hM := cM_matJ_of_PR' hX 4096
  have hcols : codeL (4096 ^ 133) Cl = cM 4096 (matJ h) := (hM.trans h1).symm
  unfold actOK at ha
  rw [List.all_eq_true] at ha
  have hai := beq_iff_eq.1 (ha i.1 (List.mem_range.2 i.2))
  refine cV_inj (p := 5) (D := 4096) (by norm_num) ?_
  rw [smul_def, ← mvrC_spec (by norm_num) (by norm_num) (matJ h) Cl h2 h3 hcols, cV_vv, cV_vv]
  exact hai

theorem act0 (i : Fin 1920) : hGen 4 0 • vv i = vv ⟨dg 11 PT0 i, permOK_lt perm0_ok i⟩ := by
  have hX : PR Eh0 (hGen 4 0) := by
    have := PR_PW PR_Gab PR_GabI (hWord 4 0)
    rw [eng0_ok] at this
    exact this
  exact act_of_checks hX cols0_ok act0_ok perm0_ok i

theorem act1 (i : Fin 1920) : hGen 4 1 • vv i = vv ⟨dg 11 PT1 i, permOK_lt perm1_ok i⟩ := by
  have hX : PR Eh1 (hGen 4 1) := by
    have := PR_PW PR_Gab PR_GabI (hWord 4 1)
    rw [eng1_ok] at this
    exact this
  exact act_of_checks hX cols1_ok act1_ok perm1_ok i

end CFSG.LeanEval.Ore.HNE

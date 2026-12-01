module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverB16
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The cover theorem over `GF16` from a table of matrix-level witnesses

`N = P S P⁻¹ · Q S⁻¹ Q⁻¹` with `P, Q ∈ SL`, for every key class `N`, gives the same for every `A`
outside the excluded classes, with conjugators in `SL`.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL CFSG.LeanEval.Ore.ExcResidue.F16

namespace CFSG.LeanEval.Ore.ExcResidue

/-- `Nstd16` of a key list. -/
@[expose] def NstdL16 (L : List ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) GF16 :=
  if h : ∑ j : Fin L.length, wt16 (L.get j) = n then Nstd16 (fun j => L.get j) n h else 0

lemma keysN16_props {n x : ℕ} {irr : List ℕ} (hn : n ≤ 15) (hirr : IrrOK16 n irr)
    (hx : x ∈ keysN16 irr n) : unpack16 (x / 16) ≠ [] := by
  simp only [keysN16, List.mem_flatMap, List.mem_map, List.mem_range'_1] at hx
  obtain ⟨m, hm, e, ⟨he1, he2⟩, rfl⟩ := hx
  have h16 : (m * 16 + e) / 16 = m := by omega
  rw [h16]
  exact unpack16_ne_nil (hirr.ne m hm)

lemma sum_ofFn_len16 {r n : ℕ} (key : Fin r → ℕ) (h : ∑ j, wt16 (key j) = n) :
    ∑ j : Fin (List.ofFn key).length, wt16 ((List.ofFn key).get j) = n := by
  rw [← h]
  refine Finset.sum_equiv (finCongr List.length_ofFn) (by simp) (fun j _ => ?_)
  simp [List.get_ofFn] <;> rfl

lemma NstdL16_ofFn {r n : ℕ} (key : Fin r → ℕ) (h : ∑ j, wt16 (key j) = n) :
    NstdL16 (List.ofFn key) n = Nstd16 key n h := by
  have aux : ∀ (r' : ℕ) (he : r' = r) (key' : Fin r' → ℕ),
      (∀ j, key' j = key (Fin.cast he j)) →
      ∃ h' : ∑ j, wt16 (key' j) = n, Nstd16 key' n h' = Nstd16 key n h := by
    intro r' he key' hk
    subst he
    have : key' = key := funext fun j => by simpa using hk j
    subst this
    exact ⟨h, rfl⟩
  obtain ⟨h', e⟩ := aux _ List.length_ofFn (fun j => (List.ofFn key).get j)
    (fun j => List.get_ofFn _ _)
  unfold NstdL16
  rw [dif_pos h']
  exact e

lemma core_alg16 {n : ℕ} (U Ui N Pw Pwi Qw Qwi Yw Sm Si c Ci : Matrix (Fin n) (Fin n) GF16)
    (hUUi : U * Ui = 1) (hc1 : c * Ci = 1) (hcS : c * Sm = Sm * c) (hcSi : c * Si = Si * c)
    (hPwi : Pwi * Pw = 1) (hQwi : Qw * Qwi = 1) (hQ : Qw = Pw * Yw)
    (hN : N * Qw = Pw * (Sm * Yw * Si)) :
    (Ui * Pw * c) * Sm * (Ci * Pwi * U) * ((Ui * Qw * c) * Si * (Ci * Qwi * U)) =
      Ui * N * U := by
  have hcSC : c * Sm * Ci = Sm := by rw [hcS, Matrix.mul_assoc, hc1, Matrix.mul_one]
  have hcSiC : c * Si * Ci = Si := by rw [hcSi, Matrix.mul_assoc, hc1, Matrix.mul_one]
  have hY : Pwi * Qw = Yw := by rw [hQ, ← Matrix.mul_assoc, hPwi, Matrix.one_mul]
  calc (Ui * Pw * c) * Sm * (Ci * Pwi * U) * ((Ui * Qw * c) * Si * (Ci * Qwi * U))
      = Ui * Pw * (c * Sm * Ci) * Pwi * (U * Ui) * Qw * (c * Si * Ci) * Qwi * U := by
        simp only [Matrix.mul_assoc]
    _ = Ui * Pw * Sm * (Pwi * Qw) * Si * Qwi * U := by
        rw [hcSC, hcSiC, hUUi]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Ui * (Pw * (Sm * Yw * Si)) * Qwi * U := by
        rw [hY]; simp only [Matrix.mul_assoc]
    _ = Ui * (N * Qw) * Qwi * U := by rw [hN]
    _ = Ui * N * U := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Qw Qwi U, hQwi, Matrix.one_mul]

lemma conj_inv_eq16 {n : ℕ} (M Mi X : Matrix (Fin n) (Fin n) GF16) (h1 : Mi * M = 1)
    (h2 : M * X = 1) : X = Mi := by
  calc X = (Mi * M) * X := by rw [h1, Matrix.one_mul]
    _ = Mi * (M * X) := by rw [Matrix.mul_assoc]
    _ = Mi := by rw [h2, Matrix.mul_one]

/-- Matrix-level witness: `N = P S P⁻¹ · Q T Q⁻¹` with `P, Q ∈ SL`, `Y = P⁻¹ Q`. -/
@[expose] def WitM16 {n : ℕ} (Sm Si N : Matrix (Fin n) (Fin n) GF16) : Prop :=
  ∃ Pw Qw Yw : Matrix (Fin n) (Fin n) GF16, Pw.det = 1 ∧ Qw.det = 1 ∧
    N * Qw = Pw * (Sm * Yw * Si) ∧ Qw = Pw * Yw

/-- The excluded classes: `ω I`, `ω² I` and the transvections. -/
@[expose] def Excl16 {n : ℕ} (w1 w2 : GF16) (M : Matrix (Fin n) (Fin n) GF16) : Prop :=
  M = w1 • 1 ∨ M = w2 • 1 ∨ ((M - 1) * (M - 1) = 0 ∧ M ≠ 1)

instance {n : ℕ} (w1 w2 : GF16) (M : Matrix (Fin n) (Fin n) GF16) : Decidable (Excl16 w1 w2 M) := by
  unfold Excl16; infer_instance

theorem cover_generic16M {n : ℕ} (hn : n ≤ 15) {irr : List ℕ} (hirr : IrrOK16 n irr)
    (Sm Si : Matrix (Fin n) (Fin n) GF16) (w1 w2 : GF16)
    (hcent : ∀ d : GF16, d ≠ 0 → ∃ c Ci : Matrix (Fin n) (Fin n) GF16, c * Ci = 1 ∧ Ci * c = 1 ∧
      c * Sm = Sm * c ∧ c * Si = Si * c ∧ c.det = d)
    (hSS : Sm.det = 1) (hSiS : Si.det = 1)
    (hsound : ∀ L ∈ gen16 irr n, detKey16 L = 1 → (∑ j : Fin L.length, wt16 (L.get j) = n) →
      Excl16 w1 w2 (NstdL16 L n) ∨ WitM16 Sm Si (NstdL16 L n))
    (A : Matrix.SpecialLinearGroup (Fin n) GF16) (hA : ¬ Excl16 w1 w2 (A : Matrix (Fin n) (Fin n) GF16)) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin n) GF16,
      (A : Matrix (Fin n) (Fin n) GF16) =
        (P : Matrix (Fin n) (Fin n) GF16) * Sm * ((P⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF16) :
          Matrix (Fin n) (Fin n) GF16) *
        ((Q : Matrix (Fin n) (Fin n) GF16) * Si *
          ((Q⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF16) : Matrix (Fin n) (Fin n) GF16)) := by
  obtain ⟨r, key, Pm, Pmi, hPP, hPP', hmono, hkeys, h, ρ, hρ⟩ :=
    rcf_keys16 hn hirr _ (by rw [A.2]; exact one_ne_zero)
  obtain ⟨Pr, Pri, hr1, hr2, hr3⟩ := perm_conj ρ (Nstd16 key n h)
  have hL : List.ofFn key ∈ gen16 irr n := by
    have hw : ∀ j, wt16 (key j) = wtc16 (key j) := fun j =>
      wt16_eq_wtc16 _ (keysN16_props hn hirr (hkeys j).1)
    apply gen16_complete
    · exact List.pairwise_ofFn.mpr (fun i j hij => hmono hij.le)
    · intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨(hkeys j).1, by rw [← hw j]; exact (hkeys j).2⟩
    · rw [List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp, ← hw]
      exact h
  have hdN : (Nstd16 key n h).det = 1 := by
    have e1 : (Pm * (A : Matrix (Fin n) (Fin n) GF16) * Pmi).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, A.2, mul_one, ← Matrix.det_mul, hPP, Matrix.det_one]
    rw [hρ] at e1
    rwa [Matrix.det_submatrix_equiv_self ρ] at e1
  have hdK : detKey16 (List.ofFn key) = 1 := by
    unfold detKey16
    rw [List.map_ofFn, List.prod_ofFn]
    rw [det_Nstd16 key h (fun j => (hkeys j).2)] at hdN
    rw [← hdN]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (detc_eq16 _).symm
  set N := Nstd16 key n h with hNdef
  set U := Pri * Pm with hU
  set Ui := Pmi * Pr with hUi
  have hUUi : U * Ui = 1 := by
    calc U * Ui = Pri * (Pm * Pmi) * Pr := by simp only [hU, hUi, Matrix.mul_assoc]
      _ = 1 := by rw [hPP, Matrix.mul_one, hr2]
  have hUiU : Ui * U = 1 := by
    calc Ui * U = Pmi * (Pr * Pri) * Pm := by simp only [hU, hUi, Matrix.mul_assoc]
      _ = 1 := by rw [hr1, Matrix.mul_one, hPP']
  have hAeq : (A : Matrix (Fin n) (Fin n) GF16) = Ui * N * U := by
    have h1 : Pm * (A : Matrix (Fin n) (Fin n) GF16) * Pmi = Pr * N * Pri := by
      rw [hρ, hr3]
    calc (A : Matrix (Fin n) (Fin n) GF16) = Pmi * (Pm * A * Pmi) * Pm := by
          calc (A : Matrix (Fin n) (Fin n) GF16) = (Pmi * Pm) * A * (Pmi * Pm) := by
                rw [hPP', Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = Ui * N * U := by rw [h1]; simp only [hU, hUi, Matrix.mul_assoc]
  have hsmul : ∀ c : GF16, Ui * (c • (1 : Matrix (Fin n) (Fin n) GF16)) * U = c • 1 := fun c => by
    calc Ui * (c • (1 : Matrix (Fin n) (Fin n) GF16)) * U = c • (Ui * U) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = c • 1 := by rw [hUiU]
  rcases hsound _ hL hdK (sum_ofFn_len16 key h) with hex | hw
  · exfalso
    rw [NstdL16_ofFn key h] at hex
    apply hA
    rcases hex with h1 | h1 | ⟨h1, h2⟩
    · left; have h1' : N = w1 • 1 := h1
      rw [hAeq, h1']; exact hsmul w1
    · right; left; have h1' : N = w2 • 1 := h1
      rw [hAeq, h1']; exact hsmul w2
    · right; right
      have h1 : (N - 1) * (N - 1) = 0 := h1
      have h2 : N ≠ 1 := h2
      constructor
      · have : (Ui * N * U - 1) = Ui * (N - 1) * U := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUiU]
        rw [hAeq, this]
        calc Ui * (N - 1) * U * (Ui * (N - 1) * U) = Ui * ((N - 1) * (U * Ui) * (N - 1)) * U := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hUUi, Matrix.mul_one, h1]; simp
      · intro hA1
        apply h2
        have : N = U * (A : Matrix (Fin n) (Fin n) GF16) * Ui := by
          rw [hAeq]
          calc N = (U * Ui) * N * (U * Ui) := by rw [hUUi, Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [this, hA1, Matrix.mul_one, hUUi]
  · obtain ⟨Pw, Qw, Yw, hdP, hdQ, hw1, hw2⟩ := hw
    rw [NstdL16_ofFn key h] at hw1
    have hdUi : Ui.det * U.det = 1 := by rw [← Matrix.det_mul, hUiU, Matrix.det_one]
    have hd0 : U.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdUi; exact zero_ne_one hdUi
    obtain ⟨c, Ci, hc1, hc2, hcS, hcSi, hcd⟩ := hcent U.det hd0
    set Pwi := Matrix.adjugate Pw with hPwi
    set Qwi := Matrix.adjugate Qw with hQwi
    have hPwi2 : Pwi * Pw = 1 := by rw [hPwi, Matrix.adjugate_mul, hdP, one_smul]
    have hQwi1 : Qw * Qwi = 1 := by rw [hQwi, Matrix.mul_adjugate, hdQ, one_smul]
    have hQwi2 : Qwi * Qw = 1 := by rw [hQwi, Matrix.adjugate_mul, hdQ, one_smul]
    have hdetP : (Ui * Pw * c).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, hdP, hcd, mul_one]
      exact hdUi
    have hdetQ : (Ui * Qw * c).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, hdQ, hcd, mul_one]
      exact hdUi
    let p : Matrix.SpecialLinearGroup (Fin n) GF16 := ⟨Ui * Pw * c, hdetP⟩
    let q : Matrix.SpecialLinearGroup (Fin n) GF16 := ⟨Ui * Qw * c, hdetQ⟩
    refine ⟨p, q, ?_⟩
    have hpi : ((p⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF16) : Matrix (Fin n) (Fin n) GF16) =
        Ci * Pwi * U := by
      have hmul : (Ui * Pw * c) * ((p⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF16) :
          Matrix (Fin n) (Fin n) GF16) = 1 := by
        have h0 := congrArg (fun g : Matrix.SpecialLinearGroup (Fin n) GF16 =>
          (g : Matrix (Fin n) (Fin n) GF16)) (mul_inv_cancel p)
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h0
        exact h0
      refine conj_inv_eq16 _ _ _ ?_ hmul
      calc Ci * Pwi * U * (Ui * Pw * c) = Ci * (Pwi * (U * Ui) * Pw) * c := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUUi, Matrix.mul_one, hPwi2, Matrix.mul_one, hc2]
    have hqi : ((q⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF16) : Matrix (Fin n) (Fin n) GF16) =
        Ci * Qwi * U := by
      have hmul : (Ui * Qw * c) * ((q⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF16) :
          Matrix (Fin n) (Fin n) GF16) = 1 := by
        have h0 := congrArg (fun g : Matrix.SpecialLinearGroup (Fin n) GF16 =>
          (g : Matrix (Fin n) (Fin n) GF16)) (mul_inv_cancel q)
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h0
        exact h0
      refine conj_inv_eq16 _ _ _ ?_ hmul
      calc Ci * Qwi * U * (Ui * Qw * c) = Ci * (Qwi * (U * Ui) * Qw) * c := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUUi, Matrix.mul_one, hQwi2, Matrix.mul_one, hc2]
    show (A : Matrix (Fin n) (Fin n) GF16) = (Ui * Pw * c) * Sm *
      ((p⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF16) : Matrix (Fin n) (Fin n) GF16) *
      ((Ui * Qw * c) * Si * ((q⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF16) : Matrix (Fin n) (Fin n) GF16))
    rw [hpi, hqi]
    rw [core_alg16 U Ui N Pw Pwi Qw Qwi Yw Sm Si c Ci hUUi hc1 hcS hcSi hPwi2 hQwi1 hw2 hw1, hAeq]

end CFSG.LeanEval.Ore.ExcResidue

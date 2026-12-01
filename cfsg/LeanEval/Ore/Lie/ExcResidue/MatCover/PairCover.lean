module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.GLCover
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrOK6

/-!
# Pair covers for `L = {(g₃, g₂) ∈ GL₃(4) × GL₂(4) : det g₃ = det g₂}`

Every element of `L` is a product `c · d` with `c` an `L`-conjugate of a source and `d` an
`L`-conjugate of its partner, for a finite table of (source, partner) entries.  Completeness uses
the rational canonical form on each factor; the conjugators are corrected into `L` by a centralizing
element of the `GL₂` part of the source.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.MatCover4

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Rational canonical form data of an invertible matrix. -/
theorem rcf_data {n : ℕ} (hn : n ≤ 15) {irr : List ℕ} (hirr : IrrOK n irr)
    (A : Matrix (Fin n) (Fin n) GF4) (hA : A.det ≠ 0) :
    ∃ (L : List ℕ) (U Ui : Matrix (Fin n) (Fin n) GF4), L ∈ gen4 irr n ∧
      (∑ j : Fin L.length, wt4 (L.get j) = n) ∧ U * Ui = 1 ∧ Ui * U = 1 ∧
      A = Ui * NstdL4 L n * U ∧ detKey L = A.det := by
  obtain ⟨r, key, Pm, Pmi, hPP, hPP', hmono, hkeys, h, ρ, hρ⟩ := rcf_keys4 hn hirr A hA
  obtain ⟨Pr, Pri, hr1, hr2, hr3⟩ := perm_conj ρ (Nstd4 key n h)
  have hL : List.ofFn key ∈ gen4 irr n := by
    have hw : ∀ j, wt4 (key j) = wtc (key j) := fun j => by
      obtain ⟨hp1, hp2⟩ := keysN4_props hn hirr (hkeys j).1
      exact wt4_eq_wtc _ hp1 hp2
    apply gen4_complete
    · exact List.pairwise_ofFn.mpr (fun i j hij => hmono hij.le)
    · intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨(hkeys j).1, by rw [← hw j]; exact (hkeys j).2⟩
    · rw [List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp, ← hw]
      exact h
  have hdN : (Nstd4 key n h).det = A.det := by
    have e1 : (Pm * A * Pmi).det = A.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hPP, Matrix.det_one,
        one_mul]
    rw [hρ] at e1
    rwa [Matrix.det_submatrix_equiv_self ρ] at e1
  have hdK : detKey (List.ofFn key) = A.det := by
    unfold detKey
    rw [List.map_ofFn, List.prod_ofFn]
    rw [det_Nstd4 key h (fun j => (hkeys j).2)] at hdN
    rw [← hdN]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (detc_eq _ (keysN4_props hn hirr (hkeys j).1).1).symm
  set N := Nstd4 key n h with hNdef
  set U := Pri * Pm with hU
  set Ui := Pmi * Pr with hUi
  have hUUi : U * Ui = 1 := by
    calc U * Ui = Pri * (Pm * Pmi) * Pr := by simp only [hU, hUi, Matrix.mul_assoc]
      _ = 1 := by rw [hPP, Matrix.mul_one, hr2]
  have hUiU : Ui * U = 1 := by
    calc Ui * U = Pmi * (Pr * Pri) * Pm := by simp only [hU, hUi, Matrix.mul_assoc]
      _ = 1 := by rw [hr1, Matrix.mul_one, hPP']
  have hAeq : A = Ui * N * U := by
    have h1 : Pm * A * Pmi = Pr * N * Pri := by rw [hρ, hr3]
    calc A = Pmi * (Pm * A * Pmi) * Pm := by
          calc A = (Pmi * Pm) * A * (Pmi * Pm) := by
                rw [hPP', Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = Ui * N * U := by rw [h1]; simp only [hU, hUi, Matrix.mul_assoc]
  refine ⟨List.ofFn key, U, Ui, hL, sum_ofFn_len key h, hUUi, hUiU, ?_, hdK⟩
  rw [NstdL4_ofFn key h]
  exact hAeq

lemma conj_prod {n : ℕ} (U Ui P Pi Q Qi S T : Matrix (Fin n) (Fin n) GF4) (h : U * Ui = 1) :
    Ui * (P * S * Pi * (Q * T * Qi)) * U = (Ui * P) * S * (Pi * U) * ((Ui * Q) * T * (Qi * U)) := by
  calc Ui * (P * S * Pi * (Q * T * Qi)) * U
      = Ui * P * S * Pi * (1 : Matrix (Fin n) (Fin n) GF4) * Q * T * Qi * U := by
        simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = Ui * P * S * Pi * (U * Ui) * Q * T * Qi * U := by rw [h]
    _ = (Ui * P) * S * (Pi * U) * ((Ui * Q) * T * (Qi * U)) := by simp only [Matrix.mul_assoc]

lemma cent_conj2 {n : ℕ} (U Ui P Pi c Ci S : Matrix (Fin n) (Fin n) GF4) (hc : c * Ci = 1)
    (hcS : c * S = S * c) : (Ui * P * c) * S * (Ci * Pi * U) = (Ui * P) * S * (Pi * U) := by
  have : c * S * Ci = S := by rw [hcS, Matrix.mul_assoc, hc, Matrix.mul_one]
  calc (Ui * P * c) * S * (Ci * Pi * U) = Ui * P * (c * S * Ci) * Pi * U := by
        simp only [Matrix.mul_assoc]
    _ = (Ui * P) * S * (Pi * U) := by rw [this]; simp only [Matrix.mul_assoc]

/-- A (source, partner) entry for the pair cover. -/
structure PEntry where
  S3 : Matrix (Fin 3) (Fin 3) GF4
  T3 : Matrix (Fin 3) (Fin 3) GF4
  S2 : Matrix (Fin 2) (Fin 2) GF4
  T2 : Matrix (Fin 2) (Fin 2) GF4

/-- Witness: `N = P S P⁻¹ · Q T Q⁻¹` on both factors with conjugators of matching determinants. -/
@[expose] def PWit (e : PEntry) (N3 : Matrix (Fin 3) (Fin 3) GF4) (N2 : Matrix (Fin 2) (Fin 2) GF4) :
    Prop :=
  ∃ (P3 Pi3 Q3 Qi3 : Matrix (Fin 3) (Fin 3) GF4) (P2 Pi2 Q2 Qi2 : Matrix (Fin 2) (Fin 2) GF4),
    P3 * Pi3 = 1 ∧ Q3 * Qi3 = 1 ∧ N3 = P3 * e.S3 * Pi3 * (Q3 * e.T3 * Qi3) ∧
    P2 * Pi2 = 1 ∧ Q2 * Qi2 = 1 ∧ N2 = P2 * e.S2 * Pi2 * (Q2 * e.T2 * Qi2) ∧
    P3.det = P2.det ∧ Q3.det = Q2.det

/-- The `GL₂` parts of the source and partner have a common centralizing element of every
determinant. -/
@[expose] def CentOK (e : PEntry) : Prop :=
  ∀ d : GF4, d ≠ 0 → ∃ c Ci : Matrix (Fin 2) (Fin 2) GF4, c * Ci = 1 ∧ Ci * c = 1 ∧
    c * e.S2 = e.S2 * c ∧ c * e.T2 = e.T2 * c ∧ c.det = d

theorem pair_cover (entries : List PEntry) (hcent : ∀ e ∈ entries, CentOK e)
    (hsound : ∀ L3 ∈ gen4 irrBits4 3, ∀ L2 ∈ gen4 irrBits4 2, detKey L3 = detKey L2 → detKey L3 ≠ 0 →
      (∑ j : Fin L3.length, wt4 (L3.get j) = 3) → (∑ j : Fin L2.length, wt4 (L2.get j) = 2) →
      ∃ e ∈ entries, PWit e (NstdL4 L3 3) (NstdL4 L2 2))
    (g3 : Matrix (Fin 3) (Fin 3) GF4) (g2 : Matrix (Fin 2) (Fin 2) GF4)
    (h3 : g3.det ≠ 0) (hdet : g3.det = g2.det) :
    ∃ e ∈ entries, ∃ (P3 Pi3 Q3 Qi3 : Matrix (Fin 3) (Fin 3) GF4)
      (P2 Pi2 Q2 Qi2 : Matrix (Fin 2) (Fin 2) GF4),
      P3 * Pi3 = 1 ∧ Pi3 * P3 = 1 ∧ Q3 * Qi3 = 1 ∧ Qi3 * Q3 = 1 ∧
      P2 * Pi2 = 1 ∧ Pi2 * P2 = 1 ∧ Q2 * Qi2 = 1 ∧ Qi2 * Q2 = 1 ∧
      g3 = P3 * e.S3 * Pi3 * (Q3 * e.T3 * Qi3) ∧ g2 = P2 * e.S2 * Pi2 * (Q2 * e.T2 * Qi2) ∧
      P3.det = P2.det ∧ Q3.det = Q2.det := by
  have h2 : g2.det ≠ 0 := hdet ▸ h3
  obtain ⟨L3, U3, Ui3, hL3, hs3, hU3, hU3', hg3, hd3⟩ := rcf_data (n := 3) (by norm_num) irrOK3 g3 h3
  obtain ⟨L2, U2, Ui2, hL2, hs2, hU2, hU2', hg2, hd2⟩ := rcf_data (n := 2) (by norm_num) irrOK2 g2 h2
  obtain ⟨e, he, P3, Pi3, Q3, Qi3, P2, Pi2, Q2, Qi2, hP3, hQ3, hN3, hP2, hQ2, hN2, hdP, hdQ⟩ :=
    hsound L3 hL3 L2 hL2 (by rw [hd3, hd2, hdet]) (by rw [hd3]; exact h3) hs3 hs2
  -- determinant bookkeeping
  have hdU3 : Ui3.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hU3'; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hdU2 : Ui2.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hU2'; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  obtain ⟨c, Ci, hc1, hc2, hcS, hcT, hcd⟩ := hcent e he (Ui3.det / Ui2.det)
    (div_ne_zero hdU3 hdU2)
  have hP3' : P3.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hP3; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hP2' : P2.det ≠ 0 := hdP ▸ hP3'
  have hQ3' : Q3.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hQ3; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hQ2' : Q2.det ≠ 0 := hdQ ▸ hQ3'
  refine ⟨e, he, Ui3 * P3, Pi3 * U3, Ui3 * Q3, Qi3 * U3, Ui2 * P2 * c, Ci * Pi2 * U2,
    Ui2 * Q2 * c, Ci * Qi2 * U2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc Ui3 * P3 * (Pi3 * U3) = Ui3 * (P3 * Pi3) * U3 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP3, Matrix.mul_one, hU3']
  · have hP3c : Pi3 * P3 = 1 := mul_eq_one_comm.mp hP3
    calc Pi3 * U3 * (Ui3 * P3) = Pi3 * (U3 * Ui3) * P3 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU3, Matrix.mul_one, hP3c]
  · calc Ui3 * Q3 * (Qi3 * U3) = Ui3 * (Q3 * Qi3) * U3 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ3, Matrix.mul_one, hU3']
  · have hQ3c : Qi3 * Q3 = 1 := mul_eq_one_comm.mp hQ3
    calc Qi3 * U3 * (Ui3 * Q3) = Qi3 * (U3 * Ui3) * Q3 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU3, Matrix.mul_one, hQ3c]
  · calc Ui2 * P2 * c * (Ci * Pi2 * U2) = Ui2 * P2 * (c * Ci) * Pi2 * U2 := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hc1, Matrix.mul_one]
          calc Ui2 * P2 * Pi2 * U2 = Ui2 * (P2 * Pi2) * U2 := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hP2, Matrix.mul_one, hU2']
  · have hP2c : Pi2 * P2 = 1 := mul_eq_one_comm.mp hP2
    calc Ci * Pi2 * U2 * (Ui2 * P2 * c) = Ci * Pi2 * (U2 * Ui2) * P2 * c := by
          simp only [Matrix.mul_assoc]
      _ = Ci * (Pi2 * P2) * c := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP2c, Matrix.mul_one, hc2]
  · calc Ui2 * Q2 * c * (Ci * Qi2 * U2) = Ui2 * Q2 * (c * Ci) * Qi2 * U2 := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hc1, Matrix.mul_one]
          calc Ui2 * Q2 * Qi2 * U2 = Ui2 * (Q2 * Qi2) * U2 := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hQ2, Matrix.mul_one, hU2']
  · have hQ2c : Qi2 * Q2 = 1 := mul_eq_one_comm.mp hQ2
    calc Ci * Qi2 * U2 * (Ui2 * Q2 * c) = Ci * Qi2 * (U2 * Ui2) * Q2 * c := by
          simp only [Matrix.mul_assoc]
      _ = Ci * (Qi2 * Q2) * c := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ2c, Matrix.mul_one, hc2]
  · rw [hg3, hN3, conj_prod U3 Ui3 P3 Pi3 Q3 Qi3 e.S3 e.T3 hU3]
  · rw [hg2, hN2, conj_prod U2 Ui2 P2 Pi2 Q2 Qi2 e.S2 e.T2 hU2]
    rw [cent_conj2 U2 Ui2 P2 Pi2 c Ci e.S2 hc1 hcS, cent_conj2 U2 Ui2 Q2 Qi2 c Ci e.T2 hc1 hcT]
  · simp only [Matrix.det_mul]
    rw [hcd, hdP]
    field_simp
  · simp only [Matrix.det_mul]
    rw [hcd, hdQ]
    field_simp

end CFSG.LeanEval.Ore.ExcResidue

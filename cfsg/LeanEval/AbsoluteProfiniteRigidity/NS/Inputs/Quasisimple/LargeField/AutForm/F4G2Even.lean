module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.Chevalley
public import CFSG.LieType.Chevalley.EvenF4AutomorphismNormalForm
public import CFSG.LieType.Chevalley.G2FieldFourEvenSimplePairs

/-!
# Aut-forms for `F4(2^f)` and `G2(2^f)` (node `lf-autform`)

Odd characteristic is `af_oddF4G2_std_form` (and `G2(3^f)`: `af_G2three_std_form`).
* `F4(2^f)`: corpus `even_F4_exact_automorphism_normal_form` (graph·field powers of the exceptional
  automorphism `ReeTag.F4.finiteExceptionalAut`, `φ² =` Frobenius).
* `G2(2^f)` (`f ≥ 2`): there is no graph automorphism; `even_G2_opposite_Sylow_stabilizer_fixes_simple_pairs`
  gives `π = 1`, then the common field parameter lemma.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

/-- Standard automorphisms of `F4(2^f)`: powers of the exceptional (graph·field) automorphism. -/
@[expose] def chevStdF4two (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Set (MulAut (adjointGroup ReeTag.F4.tag K)) :=
  {γ | ∃ k : ℕ, γ = ReeTag.F4.finiteExceptionalAut K ^ k}

theorem af_F4two_std_form {f : ℕ} (hf : 1 ≤ f) (K : Type) [Field K] [Finite K]
    [CharP K ReeTag.F4.prime] (hK : Nat.card K = 2 ^ f)
    (α : MulAut (adjointGroup ReeTag.F4.tag K)) :
    ∃ γ ∈ chevStdF4two K, ∃ g : adjointGroup ReeTag.F4.tag K, α = MulAut.conj g * γ := by
  obtain ⟨-, hex, -⟩ := even_F4_exact_automorphism_normal_form hf K hK
  obtain ⟨⟨g, k⟩, hgk, -⟩ := hex α
  exact ⟨_, ⟨k, rfl⟩, g, hgk⟩

theorem af_G2two_std_form {f : ℕ} (hf : 2 ≤ f) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = 2 ^ f) (α : MulAut (adjointGroup Tag.G2 K)) :
    ∃ γ ∈ chevStdField Tag.G2 K, ∃ g : adjointGroup Tag.G2 K, α = MulAut.conj g * γ := by
  have hc : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two (by omega) hK
  have h4 : 4 ≤ Nat.card K := by
    rw [hK]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  obtain ⟨c, β, hβ, rfl⟩ := af_chev_pair_form Tag.G2 K α
  have hroot : β ∈ rootPairAut Tag.G2 K := mem_rootPairAut.2 fun i =>
    ⟨(even_G2_opposite_Sylow_stabilizer_fixes_simple_pairs K h4 hβ i).1,
     (even_G2_opposite_Sylow_stabilizer_fixes_simple_pairs K h4 hβ i).2⟩
  obtain ⟨p, hp, -⟩ := (ordinary_Chevalley_root_pair_common_field_parameter Tag.G2 K).1 β hroot
  have hβN : β = exactNormalAut Tag.G2 K p.1 p.2 0 :=
    mulAut_ext_adjX_adjY (fun i c => by rw [(hp i).1, exactNormalAut_zero_adjX])
      fun i c => by rw [(hp i).2.1, exactNormalAut_zero_adjY]
  have hdC : rootDiagUnit Tag.G2 p.1 ∈ adjointGroup Tag.G2 K := by
    obtain ⟨⟨B, hB, -⟩, hrest⟩ := G2_F4_root_character_diagonals_inner Tag.G2 (Or.inl rfl) K
    exact (hrest B hB p.1).2.2.1
  have hN : exactNormalAut Tag.G2 K p.1 p.2 0 =
      MulAut.conj (⟨rootDiagUnit Tag.G2 p.1, hdC⟩ : adjointGroup Tag.G2 K) *
        exactNormalAut Tag.G2 K 1 p.2 0 := by
    calc exactNormalAut Tag.G2 K p.1 p.2 0 = exactNormalAut Tag.G2 K (p.1 * 1) p.2 0 := by
          rw [mul_one]
      _ = exactNormalAut Tag.G2 K p.1 1 0 * exactNormalAut Tag.G2 K 1 p.2 0 :=
          (exactNormalAut_diag_mul _ _ _ _).symm
      _ = _ := by rw [exactNormalAut_diag_eq_conj _ hdC]
  refine ⟨exactNormalAut Tag.G2 K 1 p.2 0, ?_, c * ⟨rootDiagUnit Tag.G2 p.1, hdC⟩, ?_⟩
  · simp only [chevStdField, Set.mem_setOf_eq]
    exact ⟨p.2, rfl⟩
  · rw [hβN, hN, map_mul]
    simp only [mul_assoc]

end NikolovSegal.Quasisimple.LargeField.AutForm

module

public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.CharacterTable.Completeness
public import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Clifford-type zeta inequality for subgroups of index two

If `H ≤ G` has index `2`, then `Σ_{ψ ∈ Irr H} ψ(1)^(-s) ≤ 2 · 2^s · Σ_{χ ∈ Irr G} χ(1)^(-s)`.

Every `ψ ∈ Irr H` occurs in `Res χ` for some `χ ∈ Irr G` with `χ(1) ≤ 2 ψ(1)` (a constituent of
`Ind ψ`, Frobenius reciprocity), and `Res χ = Σ m_ψ ψ` with `Σ m_ψ² = ⟨Res χ, Res χ⟩_H ≤ [G:H]`,
so a given `χ` serves at most two `ψ`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), leaf `AltZeta`.

Reference: Clifford theory for index-two subgroups, e.g. Isaacs, *Character theory of finite groups*, Cor. 6.2 and Thm. 6.5.
-/

@[expose] public section

open TauCeti TauCeti.ClassFunction

namespace NikolovSegal.KeyThm.T1

section General

variable {K : Type} [Group K] [Fintype K]

private noncomputable instance : Invertible (Nat.card K : ℂ) :=
  invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')

/-- Pairing of the `i`-th irreducible character with a class function, the `i`-th Fourier
coefficient. -/
private noncomputable def coeff (i : Fin (Nat.card (ConjClasses K))) (f : ClassFunction ℂ K) : ℂ :=
  characterPairing (ofCharacter (irreducibleRepresentation ℂ i)) f

private theorem sum_coeff_smul (f : ClassFunction ℂ K) :
    ∑ i, coeff i f • ofCharacter (irreducibleRepresentation ℂ i) = f := by
  exact sum_characterPairing_smul_ofCharacter (fun i => irreducibleRepresentation ℂ i)
    (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (by simp) f

private theorem apply_one_eq_sum_coeff (f : ClassFunction ℂ K) :
    f.1 1 = ∑ i, coeff i f * (characterDegree ℂ i : ℂ) := by
  have := apply_eq_sum_characterPairing_mul_character
    (fun i => irreducibleRepresentation ℂ i) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
    (by simp) f 1
  simpa [coeff] using this

private theorem pairing_self_eq_sum (f : ClassFunction ℂ K) :
    characterPairing f f = ∑ i, coeff i f ^ 2 := by
  nth_rewrite 1 [← sum_coeff_smul f]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

private theorem pairing_self_eq_normSq (f : ClassFunction ℂ K)
    (hf : ∀ g, f.1 g⁻¹ = (starRingEnd ℂ) (f.1 g)) :
    characterPairing f f = (((Nat.card K : ℝ)⁻¹ * ∑ g, Complex.normSq (f.1 g) : ℝ) : ℂ) := by
  rw [characterPairing_apply]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hf, Complex.mul_conj]

private theorem pairing_irr_self (j : Fin (Nat.card (ConjClasses K))) :
    (Nat.card K : ℝ)⁻¹ * ∑ g, Complex.normSq (irreducibleCharacter ℂ j g) = 1 := by
  have h := pairing_self_eq_normSq (K := K) (ofCharacter (irreducibleRepresentation ℂ j))
    (fun g => by simp [ofCharacter_apply])
  rw [characterPairing_ofCharacter_self] at h
  simp only [ofCharacter_apply, character_irreducibleRepresentation] at h
  exact_mod_cast h.symm

end General

section IndexTwo

open CategoryTheory
open scoped Classical

variable {G : Type} [Group G] [Fintype G] (H : Subgroup G)

/-- The irreducible representation of `K` affording the `i`-th irreducible character, as an
`FDRep`. -/
private noncomputable abbrev irrFDRep (K : Type) [Group K] [Finite K] (i : Fin (Nat.card (ConjClasses K))) :
    FDRep ℂ K :=
  FDRep.of (irreducibleRepresentation ℂ i)

/-- Multiplicity of the `i`-th irreducible representation of `H` in the restriction of the
`j`-th irreducible representation of `G`. -/
private noncomputable def mult (j : Fin (Nat.card (ConjClasses G)))
    (i : Fin (Nat.card (ConjClasses H))) : ℕ :=
  Module.finrank ℂ (H.resFDRep (irrFDRep G j) ⟶ irrFDRep H i)

private theorem ofFDRep_irrFDRep (K : Type) [Group K] [Fintype K]
    (i : Fin (Nat.card (ConjClasses K))) :
    ofFDRep (irrFDRep K i) = ofCharacter (irreducibleRepresentation ℂ i) :=
  by rw [ofFDRep_eq_ofCharacter]; rfl

private theorem coeff_comap (j : Fin (Nat.card (ConjClasses G)))
    (i : Fin (Nat.card (ConjClasses H))) :
    coeff i (comap H.subtype (ofCharacter (irreducibleRepresentation ℂ j))) =
      (mult H j i : ℂ) := by
  rw [← ofFDRep_irrFDRep, Subgroup.comap_subtype_ofFDRep, coeff, ← ofFDRep_irrFDRep,
    characterPairing_ofFDRep_eq_finrank]
  rfl

private theorem coeff_ind [H.FiniteIndex] (j : Fin (Nat.card (ConjClasses G)))
    (i : Fin (Nat.card (ConjClasses H))) :
    coeff j (ofFDRep (indFDRep (irrFDRep H i))) = (mult H j i : ℂ) := by
  have hG : IsUnit (Nat.card G : ℂ) := isUnit_iff_ne_zero.2 (by exact_mod_cast Nat.card_pos.ne')
  rw [coeff, ← ofFDRep_irrFDRep, ← characterPairing_resFDRep hG, characterPairing_symm,
    characterPairing_ofFDRep_eq_finrank]
  rfl

private theorem exists_constituent [H.FiniteIndex] (hH : H.index = 2)
    (i : Fin (Nat.card (ConjClasses H))) :
    ∃ j, 1 ≤ mult H j i ∧ characterDegree ℂ j ≤ 2 * characterDegree ℂ i := by
  have h := apply_one_eq_sum_coeff (ofFDRep (indFDRep (irrFDRep H i)))
  simp only [coeff_ind, ofFDRep_apply, FDRep.char_one, finrank_indFDRep, hH] at h
  have hfin : Module.finrank ℂ (irrFDRep H i) = characterDegree ℂ i := by simp
  rw [hfin] at h
  have h' : 2 * characterDegree ℂ i = ∑ j, mult H j i * characterDegree ℂ j := by
    exact_mod_cast h
  have hpos := characterDegree_pos ℂ i
  have hne : ∑ j, mult H j i * characterDegree ℂ j ≠ 0 := by omega
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hm : 1 ≤ mult H j i := Nat.pos_of_ne_zero fun h0 => hj (by simp [h0])
  refine ⟨j, hm, ?_⟩
  calc characterDegree ℂ j ≤ mult H j i * characterDegree ℂ j := Nat.le_mul_of_pos_left _ hm
    _ ≤ ∑ j, mult H j i * characterDegree ℂ j :=
        Finset.single_le_sum (f := fun j => mult H j i * characterDegree ℂ j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ = 2 * characterDegree ℂ i := h'.symm

private theorem sum_mult_sq_le (hH : H.index = 2) (j : Fin (Nat.card (ConjClasses G))) :
    ∑ i, mult H j i ^ 2 ≤ 2 := by
  set f := comap H.subtype (ofCharacter (irreducibleRepresentation ℂ j)) with hf
  have h1 : characterPairing f f = ((∑ i, mult H j i ^ 2 : ℕ) : ℂ) := by
    rw [pairing_self_eq_sum]
    push_cast
    simp [coeff_comap, hf]
  have h2 := pairing_self_eq_normSq f (fun g => by
    simp [hf, comap_apply, ofCharacter_apply])
  rw [h1] at h2
  simp only [hf, comap_apply, ofCharacter_apply, character_irreducibleRepresentation] at h2
  have h3 : ((∑ i, mult H j i ^ 2 : ℕ) : ℝ) =
      (Nat.card H : ℝ)⁻¹ * ∑ g : H, Complex.normSq (irreducibleCharacter ℂ j g) := by
    exact_mod_cast h2
  have hG := pairing_irr_self (K := G) j
  have hle : ∑ g : H, Complex.normSq (irreducibleCharacter ℂ j g) ≤
      ∑ g : G, Complex.normSq (irreducibleCharacter ℂ j g) := by
    calc ∑ g : H, Complex.normSq (irreducibleCharacter ℂ j g)
        = ∑ g ∈ Finset.univ.map ⟨Subtype.val, Subtype.val_injective⟩,
            Complex.normSq (irreducibleCharacter ℂ j g) := by rw [Finset.sum_map]; rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Complex.normSq_nonneg _)
  have hcard : (Nat.card G : ℝ) = 2 * Nat.card H := by
    have := Subgroup.card_mul_index H
    rw [hH] at this
    rw [← this]; push_cast; ring
  have hHpos : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hGpos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hGsum : ∑ g : G, Complex.normSq (irreducibleCharacter ℂ j g) = Nat.card G := by
    field_simp at hG; linarith
  have : ((∑ i, mult H j i ^ 2 : ℕ) : ℝ) ≤ 2 := by
    rw [h3, inv_mul_le_iff₀ hHpos]
    nlinarith
  exact_mod_cast this

/-- A constituent of the restriction of `χ_j` has degree at most `χ_j(1)`. -/
private theorem degree_le_of_mult (j : Fin (Nat.card (ConjClasses G)))
    (i : Fin (Nat.card (ConjClasses H))) (hm : 1 ≤ mult H j i) :
    characterDegree ℂ i ≤ characterDegree ℂ j := by
  have h := apply_one_eq_sum_coeff (comap H.subtype (ofCharacter (irreducibleRepresentation ℂ j)))
  simp only [coeff_comap, comap_apply, ofCharacter_apply, character_irreducibleRepresentation,
    irreducibleCharacter_one, map_one] at h
  have h' : characterDegree ℂ j = ∑ i, mult H j i * characterDegree ℂ i := by
    exact_mod_cast h
  calc characterDegree ℂ i ≤ mult H j i * characterDegree ℂ i := Nat.le_mul_of_pos_left _ hm
    _ ≤ ∑ i, mult H j i * characterDegree ℂ i :=
        Finset.single_le_sum (f := fun i => mult H j i * characterDegree ℂ i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = _ := h'.symm

end IndexTwo

/-- **Clifford-type zeta inequality for an index-two subgroup, restricted to large degrees**:
for `H ≤ G` of index `2` and an upward closed predicate `P` on degrees,
`Σ_{ψ ∈ Irr H, P ψ(1)} ψ(1)^(-s) ≤ 2 · 2^s · Σ_{χ ∈ Irr G, P χ(1)} χ(1)^(-s)`. -/
theorem sum_filter_inv_pow_characterDegree_le_of_index_two {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (hH : H.index = 2) (s : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ a b, a ≤ b → P a → P b) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Nat.card (ConjClasses H)) => P (characterDegree ℂ i)),
        (((characterDegree ℂ i : ℕ) : ℝ) ^ s)⁻¹ ≤
      2 * 2 ^ s * ∑ j ∈ Finset.univ.filter
          (fun j : Fin (Nat.card (ConjClasses G)) => P (characterDegree ℂ j)),
        (((characterDegree ℂ j : ℕ) : ℝ) ^ s)⁻¹ := by
  classical
  letI := Fintype.ofFinite G
  haveI : H.FiniteIndex := ⟨by omega⟩
  choose f hf1 hf2 using exists_constituent H hH
  set A := Finset.univ.filter (fun i : Fin (Nat.card (ConjClasses H)) => P (characterDegree ℂ i))
    with hA
  set B := Finset.univ.filter (fun j : Fin (Nat.card (ConjClasses G)) => P (characterDegree ℂ j))
    with hB
  have hmapsto : ∀ i ∈ A, f i ∈ B := by
    intro i hi
    simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hP _ _ (degree_le_of_mult H (f i) i (hf1 i)) hi
  have hfib : ∀ j, (A.filter fun i => f i = j).card ≤ 2 := by
    intro j
    calc (A.filter fun i => f i = j).card
        = ∑ i ∈ A.filter (fun i => f i = j), 1 := by simp
      _ ≤ ∑ i ∈ A.filter (fun i => f i = j), mult H j i ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := hf1 i
          rw [(Finset.mem_filter.1 hi).2] at this
          exact Nat.one_le_pow _ _ (by omega)
      _ ≤ ∑ i, mult H j i ^ 2 :=
          Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.subset_univ _))
      _ ≤ 2 := sum_mult_sq_le H hH j
  have hterm : ∀ i, (((characterDegree ℂ i : ℕ) : ℝ) ^ s)⁻¹ ≤
      2 ^ s * (((characterDegree ℂ (f i) : ℕ) : ℝ) ^ s)⁻¹ := by
    intro i
    have h1 : (0 : ℝ) < characterDegree ℂ i := by exact_mod_cast characterDegree_pos ℂ i
    have h2 : (0 : ℝ) < characterDegree ℂ (f i) := by exact_mod_cast characterDegree_pos ℂ (f i)
    have h3 : (characterDegree ℂ (f i) : ℝ) ≤ 2 * characterDegree ℂ i := by
      exact_mod_cast hf2 i
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1 : ℝ) * (characterDegree ℂ (f i) : ℝ) ^ s
        ≤ (2 * characterDegree ℂ i : ℝ) ^ s := by
          rw [one_mul]; exact pow_le_pow_left₀ h2.le h3 s
      _ = _ := by rw [mul_pow]
  calc ∑ i ∈ A, (((characterDegree ℂ i : ℕ) : ℝ) ^ s)⁻¹
      ≤ ∑ i ∈ A, 2 ^ s * (((characterDegree ℂ (f i) : ℕ) : ℝ) ^ s)⁻¹ :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ j ∈ B, ∑ i ∈ A.filter (fun i => f i = j),
          2 ^ s * (((characterDegree ℂ (f i) : ℕ) : ℝ) ^ s)⁻¹ :=
        (Finset.sum_fiberwise_of_maps_to hmapsto _).symm
    _ = ∑ j ∈ B, ((A.filter (fun i => f i = j)).card : ℝ) *
          (2 ^ s * (((characterDegree ℂ j : ℕ) : ℝ) ^ s)⁻¹) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => 2 ^ s * (((characterDegree ℂ j : ℕ) : ℝ) ^ s)⁻¹)
          fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ B, 2 * (2 ^ s * (((characterDegree ℂ j : ℕ) : ℝ) ^ s)⁻¹) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have : ((A.filter (fun i => f i = j)).card : ℝ) ≤ 2 := by exact_mod_cast hfib j
        have : (0 : ℝ) ≤ 2 ^ s * (((characterDegree ℂ j : ℕ) : ℝ) ^ s)⁻¹ := by positivity
        nlinarith
    _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring

/-- **Clifford-type zeta inequality for an index-two subgroup**: for `H ≤ G` of index `2`,
`Σ_{ψ ∈ Irr H} ψ(1)^(-s) ≤ 2 · 2^s · Σ_{χ ∈ Irr G} χ(1)^(-s)`. -/
theorem sum_inv_pow_characterDegree_le_of_index_two {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (hH : H.index = 2) (s : ℕ) :
    ∑ i : Fin (Nat.card (ConjClasses H)), (((characterDegree ℂ i : ℕ) : ℝ) ^ s)⁻¹ ≤
      2 * 2 ^ s * ∑ j : Fin (Nat.card (ConjClasses G)),
        (((characterDegree ℂ j : ℕ) : ℝ) ^ s)⁻¹ := by
  have := sum_filter_inv_pow_characterDegree_le_of_index_two H hH s (fun _ => True)
    (fun _ _ _ h => h)
  simpa using this

end NikolovSegal.KeyThm.T1

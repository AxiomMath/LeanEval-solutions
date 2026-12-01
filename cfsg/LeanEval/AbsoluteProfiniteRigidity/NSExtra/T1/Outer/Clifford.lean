module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Character
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Zeta
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.CharacterTable.Completeness
public import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Clifford-type collision inequality

For `H ≤ G` finite, `Σ_{χ ∈ Irr G} χ(1)^(-s) ≤ |G : H| Σ_{ψ ∈ Irr H} ψ(1)^(-s)`, and its form for
`prodCommCollisions`. Each `χ` has a constituent `ψ` of `Res χ` with `ψ(1) ≤ χ(1)`, and the
fibre over `ψ` has at most `|G:H|` elements since `Σ_χ ⟨Res χ, ψ⟩ χ(1) = |G:H| ψ(1)`.

Blueprint node: `Outer/Clifford`, "Outer route for Lie type" in `BLUEPRINT.md`.
Main results: the Clifford-theory collision inequality for a subgroup `H ≤ G`, and its
`prodCommCollisions` form.
Reference: Clifford theory (Isaacs, *Character Theory of Finite Groups*), as used in Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv:1102.3037).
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

private theorem sum_mult_deg [H.FiniteIndex] (i : Fin (Nat.card (ConjClasses H))) :
    ∑ j, mult H j i * characterDegree ℂ j = H.index * characterDegree ℂ i := by
  have h := apply_one_eq_sum_coeff (ofFDRep (indFDRep (irrFDRep H i)))
  simp only [coeff_ind, ofFDRep_apply, FDRep.char_one, finrank_indFDRep] at h
  have hfin : Module.finrank ℂ (irrFDRep H i) = characterDegree ℂ i := by simp
  rw [hfin] at h
  exact_mod_cast h.symm

private theorem exists_constituent (j : Fin (Nat.card (ConjClasses G))) :
    ∃ i, 1 ≤ mult H j i ∧ characterDegree ℂ i ≤ characterDegree ℂ j := by
  have h := apply_one_eq_sum_coeff (comap H.subtype (ofCharacter (irreducibleRepresentation ℂ j)))
  simp only [coeff_comap, comap_apply, ofCharacter_apply, character_irreducibleRepresentation,
    map_one] at h
  have h' : (characterDegree ℂ j : ℂ) = ∑ i, (mult H j i * characterDegree ℂ i : ℕ) := by
    rw [← irreducibleCharacter_one, h]; simp
  have h'' : characterDegree ℂ j = ∑ i, mult H j i * characterDegree ℂ i := by
    exact_mod_cast h'
  have hpos := characterDegree_pos ℂ j
  have hne : ∑ i, mult H j i * characterDegree ℂ i ≠ 0 := by omega
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hm : 1 ≤ mult H j i := Nat.pos_of_ne_zero fun h0 => hi (by simp [h0])
  refine ⟨i, hm, ?_⟩
  calc characterDegree ℂ i ≤ mult H j i * characterDegree ℂ i := Nat.le_mul_of_pos_left _ hm
    _ ≤ _ := Finset.single_le_sum (f := fun i => mult H j i * characterDegree ℂ i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = _ := h''.symm

end IndexTwo

/-- **Clifford-type zeta inequality**: for `H ≤ G`,
`Σ_{χ ∈ Irr G} χ(1)^(-s) ≤ |G : H| Σ_{ψ ∈ Irr H} ψ(1)^(-s)`. -/
theorem sum_inv_pow_characterDegree_le_index_mul {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (s : ℕ) :
    ∑ j : Fin (Nat.card (ConjClasses G)), (((characterDegree ℂ j : ℕ) : ℝ) ^ s)⁻¹ ≤
      H.index * ∑ i : Fin (Nat.card (ConjClasses H)),
        (((characterDegree ℂ i : ℕ) : ℝ) ^ s)⁻¹ := by
  classical
  letI := Fintype.ofFinite G
  haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite
  choose f hf1 hf2 using exists_constituent H
  have hfib : ∀ i, (Finset.univ.filter fun j => f j = i).card ≤ H.index := by
    intro i
    have hdi : 0 < characterDegree ℂ i := characterDegree_pos ℂ i
    have : (Finset.univ.filter fun j => f j = i).card * characterDegree ℂ i ≤
        H.index * characterDegree ℂ i := by
      calc (Finset.univ.filter fun j => f j = i).card * characterDegree ℂ i
          = ∑ j ∈ Finset.univ.filter (fun j => f j = i), characterDegree ℂ i := by simp
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j => f j = i), mult H j i * characterDegree ℂ j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have h1 := hf1 j
            have h2 := hf2 j
            rw [(Finset.mem_filter.1 hj).2] at h1 h2
            calc characterDegree ℂ i ≤ characterDegree ℂ j := h2
              _ ≤ _ := Nat.le_mul_of_pos_left _ h1
        _ ≤ ∑ j, mult H j i * characterDegree ℂ j :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = _ := sum_mult_deg H i
    exact Nat.le_of_mul_le_mul_right this hdi
  have hterm : ∀ j, (((characterDegree ℂ j : ℕ) : ℝ) ^ s)⁻¹ ≤
      (((characterDegree ℂ (f j) : ℕ) : ℝ) ^ s)⁻¹ := by
    intro j
    have h2 : (0 : ℝ) < characterDegree ℂ (f j) := by exact_mod_cast characterDegree_pos ℂ (f j)
    have h3 : (characterDegree ℂ (f j) : ℝ) ≤ characterDegree ℂ j := by exact_mod_cast hf2 j
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h2.le h3 s)
  calc ∑ j, (((characterDegree ℂ j : ℕ) : ℝ) ^ s)⁻¹
      ≤ ∑ j, (((characterDegree ℂ (f j) : ℕ) : ℝ) ^ s)⁻¹ :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => f j = i),
          (((characterDegree ℂ (f j) : ℕ) : ℝ) ^ s)⁻¹ :=
        (Finset.sum_fiberwise Finset.univ f _).symm
    _ = ∑ i, ((Finset.univ.filter (fun j => f j = i)).card : ℝ) *
          (((characterDegree ℂ i : ℕ) : ℝ) ^ s)⁻¹ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => (((characterDegree ℂ i : ℕ) : ℝ) ^ s)⁻¹)
          fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i, (H.index : ℝ) * (((characterDegree ℂ i : ℕ) : ℝ) ^ s)⁻¹ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have : ((Finset.univ.filter (fun j => f j = i)).card : ℝ) ≤ H.index := by
          exact_mod_cast hfib i
        have : (0 : ℝ) ≤ (((characterDegree ℂ i : ℕ) : ℝ) ^ s)⁻¹ := by positivity
        nlinarith
    _ = _ := by rw [Finset.mul_sum]

/-- Collision form of the Clifford inequality in `Type` (the universe of TauCeti's inductions). -/
private theorem prodCommCollisions_le_index_mul_zero {G : Type} [Group G] [Finite G]
    (H : Subgroup G) {D : ℕ} (hD : 1 ≤ D) :
    (prodCommCollisions G D : ℝ) / (Nat.card G : ℝ) ^ (4 * D - 1) ≤
      H.index * ((prodCommCollisions H D : ℝ) / (Nat.card H : ℝ) ^ (4 * D - 1)) := by
  have hG : (0 : ℝ) < (Nat.card G : ℝ) ^ (4 * D - 1) := by
    have : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
    positivity
  have hH : (0 : ℝ) < (Nat.card H : ℝ) ^ (4 * D - 1) := by
    have : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
    positivity
  rw [prodCommCollisions_eq_sum_characterDegree hD, prodCommCollisions_eq_sum_characterDegree hD,
    mul_div_cancel_left₀ _ hG.ne', mul_div_cancel_left₀ _ hH.ne']
  exact sum_inv_pow_characterDegree_le_index_mul H (4 * D - 2)

universe u

/-- **Clifford-type collision inequality.** For a subgroup `H` of a finite group `G`,
`Σ_{χ ∈ Irr G} χ(1)^(-s) ≤ |G : H| Σ_{ψ ∈ Irr H} ψ(1)^(-s)`; in collision form
(`prodCommCollisions G D = |G|^(4D-1) Σ_χ χ(1)^(2-4D)`). -/
theorem prodCommCollisions_le_index_mul {G : Type u} [Group G] [Finite G] (H : Subgroup G)
    {D : ℕ} (hD : 1 ≤ D) :
    (prodCommCollisions G D : ℝ) / (Nat.card G : ℝ) ^ (4 * D - 1) ≤
      H.index * ((prodCommCollisions H D : ℝ) / (Nat.card H : ℝ) ^ (4 * D - 1)) := by
  haveI : Small.{0} G := inferInstance
  let e : G ≃* Shrink.{0} G :=
    { equivShrink G with
      map_mul' := fun x y => by
        apply (equivShrink G).symm.injective
        simp [equivShrink_symm_mul] }
  haveI : Finite (Shrink.{0} G) := Finite.of_equiv G e.toEquiv
  let H' : Subgroup (Shrink.{0} G) := H.map e.toMonoidHom
  have hi : H'.index = H.index := Subgroup.index_map_equiv H e
  have hc1 : Nat.card (Shrink.{0} G) = Nat.card G := (Nat.card_congr e.toEquiv).symm
  have e2 : H ≃* H' := H.equivMapOfInjective e.toMonoidHom e.injective
  have hc2 : Nat.card H' = Nat.card H := (Nat.card_congr e2.toEquiv).symm
  have := prodCommCollisions_le_index_mul_zero H' hD
  have h3 : prodCommCollisions H' D = prodCommCollisions H D := (prodCommCollisions_congr e2.symm D)
  have h4 : prodCommCollisions (Shrink.{0} G) D = prodCommCollisions G D := (prodCommCollisions_congr e.symm D)
  rwa [h3, h4, hi, hc1, hc2] at this

end NikolovSegal.KeyThm.T1

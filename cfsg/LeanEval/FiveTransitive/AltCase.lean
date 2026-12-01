module

public import LeanEval.FiveTransitive.Hyp
public import LeanEval.FiveTransitive.AltPrim
public import LeanEval.FiveTransitive.AltNumeric
public import CFSG.ThirdParty.OddOrder.Isaacs.PermutationGroups.Bochert

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

private lemma two_trans_exists {G X : Type*} [Group G] [MulAction G X]
    [IsMultiplyPretransitive G X 2] (x y z : X) (hy : y ≠ x) (hz : z ≠ x) :
    ∃ g : G, g • x = x ∧ g • y = z := by
  let e1 : Fin 2 ↪ X := ⟨![x, y], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  let e2 : Fin 2 ↪ X := ⟨![x, z], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  obtain ⟨g, hg⟩ := exists_smul_eq G e1 e2
  refine ⟨g, ?_, ?_⟩
  · have := congrArg (fun f : Fin 2 ↪ X => f 0) hg
    exact this
  · have := congrArg (fun f : Fin 2 ↪ X => f 1) hg
    exact this

/-- **Node ALT.** The 4-transitive simple socle of a 5-transitive group of degree `≥ 81` not
containing `Alt(X)` is not an alternating group. -/
theorem SocleSetup.not_alternating {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (m : ℕ) (hm : 5 ≤ m) (e : N ≃* alternatingGroup (Fin m)) : False := by
  classical
  have h81 := h.card_ge
  have hX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := hX
  have hnontriv : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  -- cardinalities
  have hNcard : Nat.card N * 2 = m.factorial := by
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    exact Nat.div_mul_cancel (Nat.dvd_factorial (by norm_num) (by omega))
  haveI h4' : IsMultiplyPretransitive N X 4 := h.four
  haveI h2' : IsMultiplyPretransitive N X 2 :=
    isMultiplyPretransitive_of_le (n := 4) (by norm_num) (by rw [Nat.card_eq_fintype_card]; omega)
  haveI : IsPretransitive N X := isPretransitive_of_is_two_pretransitive
  have h4 : 2 * (Fintype.card X).descFactorial 4 ≤ m.factorial := by
    obtain ⟨a⟩ : Nonempty (Fin 4 ↪ X) := Function.Embedding.nonempty_of_card_le (by simp; omega)
    have hsurj : Function.Surjective (fun g : N => g • a) := surjective_smul N a
    have := Nat.card_le_card_of_surjective _ hsurj
    rw [Nat.card_eq_fintype_card (α := Fin 4 ↪ X), Fintype.card_embedding_eq] at this
    simp only [Fintype.card_fin] at this
    omega
  have hm12 : 12 ≤ m := alt_twelve_le m _ h81 h4
  -- the case n = m
  have hnm : Fintype.card X ≠ m := by
    intro hnm
    let Q : Subgroup (Perm X) := N.map P.subtype
    have hQcard : Nat.card Q = Nat.card N := Subgroup.card_map_of_injective P.subtype_injective
    have hQ : Nat.card Q * 2 = Nat.card (Perm X) := by
      rw [hQcard, Nat.card_perm, hNcard, Nat.card_eq_fintype_card, hnm]
    have hidx : Q.index = 2 := by
      have h1 := Q.card_mul_index
      have hpos : 0 < Nat.card Q := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_left hpos
      omega
    have hQalt : Q = alternatingGroup X := Perm.eq_alternatingGroup_of_index_eq_two hidx
    apply h.notAlt
    rw [← hQalt]
    rintro _ ⟨a, -, rfl⟩
    exact a.2
  -- the point stabiliser
  let H : Subgroup N := stabilizer N x
  let f : N →* Perm (Fin m) := (alternatingGroup (Fin m)).subtype.comp e.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let K : Subgroup (Perm (Fin m)) := H.map f
  have hKA : K ≤ alternatingGroup (Fin m) := by
    rintro _ ⟨a, -, rfl⟩
    exact (e a).2
  have hKcard : Nat.card K = Nat.card H := Subgroup.card_map_of_injective hf
  have hNH : Nat.card H * Fintype.card X = Nat.card N := by
    have h1 := H.card_mul_index
    rw [index_stabilizer_of_transitive N x, Nat.card_eq_fintype_card (α := X)] at h1
    exact h1
  have hDC : AltDC K := by
    intro g₁ hg₁ g₂ hg₂ hn₁ hn₂
    let a₁ : N := e.symm ⟨g₁, hg₁⟩
    let a₂ : N := e.symm ⟨g₂, hg₂⟩
    have hfa₁ : f a₁ = g₁ := by simp [f, a₁]
    have hfa₂ : f a₂ = g₂ := by simp [f, a₂]
    have ha₁ : a₁ • x ≠ x := fun hh => hn₁ ⟨a₁, hh, hfa₁⟩
    have ha₂ : a₂ • x ≠ x := fun hh => hn₂ ⟨a₂, hh, hfa₂⟩
    obtain ⟨t, ht1, ht2⟩ := two_trans_exists (G := N) x (a₁ • x) (a₂ • x) ha₁ ha₂
    have hth : t ∈ H := ht1
    have ha₃ : a₁⁻¹ * t⁻¹ * a₂ ∈ H := by
      show (a₁⁻¹ * t⁻¹ * a₂) • x = x
      rw [mul_smul, mul_smul, ← ht2]
      simp
    refine ⟨f t, ⟨t, hth, rfl⟩, f (a₁⁻¹ * t⁻¹ * a₂), ⟨_, ha₃, rfl⟩, ?_⟩
    rw [← hfa₂, ← hfa₁, ← map_mul, ← map_mul]
    congr 1
    group
  have hKidx : Nat.card K * K.index = m.factorial := by
    rw [K.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hKpos : 0 < Nat.card K := Nat.card_pos
  have hKn : Nat.card K * Fintype.card X * 2 = m.factorial := by
    rw [hKcard, hNH]; exact hNcard
  rcases AltDC.fixed_or_preprimitive hm12 hKA hDC with ⟨p, hp⟩ | hprim
  · -- K is a point stabiliser: n = m
    have := AltDC.card_of_fixed hm12 hKA hDC p hp
    have h1 : Nat.card K * m = Nat.card N := by rw [Nat.card_congr e.toEquiv]; exact this
    have h2 : Nat.card K * Fintype.card X = Nat.card N := by rw [hKcard]; exact hNH
    exact hnm (Nat.eq_of_mul_eq_mul_left hKpos (h2.trans h1.symm))
  · -- K is preprimitive: Bochert
    have hnotalt : ¬ alternatingGroup (Fin m) ≤ K := by
      intro hle
      have hKeq : K = alternatingGroup (Fin m) := le_antisymm hKA hle
      have h1 : Nat.card K = Nat.card N := by
        rw [Nat.card_congr e.toEquiv, hKeq]
      have h2 : Nat.card K * Fintype.card X = Nat.card K * 1 := by
        rw [hKcard, hNH, ← hKcard, h1, mul_one]
      have := Nat.eq_of_mul_eq_mul_left hKpos h2
      omega
    have hB := CFSG.FiveTransitive.OddOrder.Isaacs.Ch08.factorial_le_index_of_isPreprimitive
      hprim hnotalt
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hB
    have hidx : K.index = 2 * Fintype.card X := by
      apply Nat.eq_of_mul_eq_mul_left hKpos
      rw [hKidx, ← hKn]; ring
    rw [hidx] at hB
    exact alt_bochert_false m _ hm12 h81 hB h4

end CFSG.Applications.LeanEval.FiveTransitive

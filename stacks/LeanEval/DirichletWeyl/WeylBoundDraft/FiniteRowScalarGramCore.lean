module
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowCharacterProjection

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteRowScalarGram
open Classical Complex
open scoped ComplexConjugate

/-- Counting-measure inner product on literal finite residue rows. -/
def value {q : ℕ} [NeZero q] (K L : ZMod q→ZMod q→ℂ) : ℂ :=
  ∑ c : ZMod q, ∑ d : ZMod q, conj (K c d)*L c d

lemma reindex {q : ℕ} [NeZero q] (K L : ZMod q→ZMod q→ℂ) (u : (ZMod q)ˣ) :
    value (fun c d=>K ((u:ZMod q)*c) ((u:ZMod q)*d))
      (fun c d=>L ((u:ZMod q)*c) ((u:ZMod q)*d))=value K L := by
  unfold value
  have hd (c : ZMod q) := (u.mulLeft_bijective).sum_comp
    (fun d : ZMod q=>conj (K ((u:ZMod q)*c) d)*L ((u:ZMod q)*c) d)
  simp_rw [hd]
  exact (u.mulLeft_bijective).sum_comp
    (fun c : ZMod q=>∑ d : ZMod q, conj (K c d)*L c d)

lemma scalar {q : ℕ} [NeZero q] (K L : ZMod q→ZMod q→ℂ)
    (ψ φ : DirichletCharacter ℂ q)
    (hK : ∀ (u : (ZMod q)ˣ) c d, K ((u:ZMod q)*c) ((u:ZMod q)*d)=ψ u*K c d)
    (hL : ∀ (u : (ZMod q)ˣ) c d, L ((u:ZMod q)*c) ((u:ZMod q)*d)=φ u*L c d)
    (u : (ZMod q)ˣ) :
    value K L=conj (ψ u)*φ u*value K L := by
  rw [←reindex K L u]
  conv_lhs => simp only [hK,hL]
  -- The unchanged Gram on the right is recovered before expanding finite sums.
  rw [reindex K L u]
  simp only [value,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Unequal scalar characters give orthogonality in residue space only. -/
lemma orthogonal {q : ℕ} [NeZero q] (K L : ZMod q→ZMod q→ℂ)
    (ψ φ : DirichletCharacter ℂ q)
    (hK : ∀ (u : (ZMod q)ˣ) c d, K ((u:ZMod q)*c) ((u:ZMod q)*d)=ψ u*K c d)
    (hL : ∀ (u : (ZMod q)ˣ) c d, L ((u:ZMod q)*c) ((u:ZMod q)*d)=φ u*L c d)
    (hne : ψ≠φ) : value K L=0 := by
  obtain ⟨u,hu⟩ : ∃ u : (ZMod q)ˣ, ψ u≠φ u := by
    by_contra! h
    exact hne (MulChar.ext h)
  have hi : conj (ψ u)*ψ u=1 := by
    change star (ψ (u:ZMod q))*ψ (u:ZMod q)=1
    rw [MulChar.star_apply',←MulChar.mul_apply,inv_mul_cancel, MulChar.one_apply_coe]
  have he := scalar K L ψ φ hK hL u
  have hfactor : conj (ψ u)*φ u≠1 := by
    intro h
    apply hu
    calc
      ψ u=ψ u*(conj (ψ u)*φ u) := by rw [h,mul_one]
      _=(conj (ψ u)*ψ u)*φ u := by ring
      _=φ u := by rw [hi,one_mul]
  exact eq_zero_of_mul_eq_self_left hfactor he.symm

lemma projections {q : ℕ+} (K L : ZMod q→ZMod q→ℂ)
    (ψ φ : DirichletCharacter ℂ q) (hne : ψ≠φ) :
    value (FiniteRowCharacterProjection.project q K ψ)
      (FiniteRowCharacterProjection.project q L φ)=0 :=
  orthogonal _ _ ψ φ (FiniteRowCharacterProjection.project_unit q K ψ)
    (FiniteRowCharacterProjection.project_unit q L φ) hne

/-- Support separation works even when the two scalar characters coincide. -/
lemma support_separated {q : ℕ} [NeZero q] (K L : ZMod q→ZMod q→ℂ)
    (h : ∀ c d, K c d=0 ∨ L c d=0) : value K L=0 := by
  apply Finset.sum_eq_zero
  intro c _
  apply Finset.sum_eq_zero
  intro d _
  rcases h c d with h|h <;> simp [h]

lemma character_square {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) (d : ZMod q) :
    conj (κ d)*κ d=(1:DirichletCharacter ℂ q) d := by
  change star (κ d)*κ d=_
  rw [MulChar.star_apply',←MulChar.mul_apply,inv_mul_cancel]

lemma character_square_sum {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) :
    (∑ d : ZMod q,conj (κ d)*κ d)=(q.totient:ℂ) := by
  simp only [character_square,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]

lemma unit_indicator_sum {q : ℕ} [NeZero q] :
    (∑ d : ZMod q,if IsUnit d then (1:ℂ) else 0)=(q.totient:ℂ) := by
  have he (d : ZMod q) : (if IsUnit d then (1:ℂ) else 0)=(1:DirichletCharacter ℂ q) d := by
    by_cases hd : IsUnit d
    · rw [ite_eq_left hd,MulChar.one_apply hd]
    · rw [ite_eq_right hd,MulChar.map_nonunit _ hd]
  simp only [he,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]

end DirichletWeylBound.FiniteRowScalarGram

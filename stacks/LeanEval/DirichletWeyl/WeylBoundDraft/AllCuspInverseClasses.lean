module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveClass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspInverseClasses
open Complex AllCuspLogPackets AllCuspDoubleCosets AllCuspDoubleTransport AllCuspOrbitTransport
open AllCuspStabilizer HyperbolicQuotient
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma linked_inv_iff (i j : SingularCusp χ) (a : effectiveGamma0 q) :
    Linked χ j i a⁻¹ ↔ Linked χ i j a := by
  rw [linked_iff,linked_iff]
  constructor
  · rintro ⟨hij,ha⟩
    subst j
    exact ⟨rfl,(Subgroup.inv_mem_iff _).mp ha⟩
  · rintro ⟨hij,ha⟩
    subst j
    exact ⟨rfl,(stabilizer χ i).inv_mem ha⟩

/-- Inverse of the literal effective off-cusp transporter. -/
def offInv (i j : SingularCusp χ) (a : Off χ i j) : Off χ j i :=
  ⟨a.val⁻¹,fun h=>a.property ((linked_inv_iff χ i j a.val).mp h)⟩

lemma offInv_inv (i j : SingularCusp χ) (a : Off χ i j) :
    offInv χ j i (offInv χ i j a)=a := by apply Subtype.ext; exact inv_inv a.val

lemma translation_neg (i : SingularCusp χ) (n : ℤ) :
    translation χ i (-n)=(translation χ i n)⁻¹ := by simp [translation]

lemma offInv_act (i j : SingularCusp χ) (a : Off χ i j) (p : ℤ×ℤ) :
    offInv χ i j (act χ i j a p)=act χ j i (offInv χ i j a) (-p.2,-p.1) := by
  apply Subtype.ext
  simp only [offInv,act,translated,translation_neg]
  group

/-- Inversion exchanges the actual two cusp double-coset sets. -/
def inverse (i j : SingularCusp χ) : Classes χ i j ≃ Classes χ j i where
  toFun := Quotient.map (offInv χ i j) (by
    rintro a b ⟨p,hp⟩
    refine ⟨(-p.2,-p.1),?_⟩
    rw [←offInv_act,hp])
  invFun := Quotient.map (offInv χ j i) (by
    rintro a b ⟨p,hp⟩
    refine ⟨(-p.2,-p.1),?_⟩
    rw [←offInv_act,hp])
  left_inv := by intro d; refine Quotient.inductionOn d ?_; intro a; exact congrArg (Quotient.mk _) (offInv_inv χ i j a)
  right_inv := by intro d; refine Quotient.inductionOn d ?_; intro a; exact congrArg (Quotient.mk _) (offInv_inv χ j i a)

lemma inverse_mk (i j : SingularCusp χ) (a : Off χ i j) :
    inverse χ i j (Quotient.mk (relation χ i j) a)=Quotient.mk (relation χ j i) (offInv χ i j a) := rfl

lemma representative_relation (i j : SingularCusp χ) (d : Classes χ i j) :
    relation χ j i (representative χ j i (inverse χ i j d)) (offInv χ i j (representative χ i j d)) := by
  apply Quotient.exact
  exact (Quotient.out_eq (inverse χ i j d)).trans
    ((congrArg (inverse χ i j) (Quotient.out_eq d)).symm)

lemma character_inverse (i j : SingularCusp χ) (d : Classes χ i j) :
    EffectiveNebentypus.character χ (representative χ j i (inverse χ i j d)).val=
      conj (EffectiveNebentypus.character χ (representative χ i j d).val) := by
  obtain ⟨p,hp⟩ := representative_relation χ i j d
  have he := congrArg (fun a : Off χ j i=>EffectiveNebentypus.character χ a.val) hp
  simp only [act,translated,map_mul,character_translation,one_mul,mul_one,offInv,map_inv] at he
  exact he.trans (Complex.inv_eq_conj (EffectiveNebentypus.norm_character χ _))

end DirichletWeylBound.AllCuspInverseClasses

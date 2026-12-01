module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspDoubleTransport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspDoubleCosets
open AllCuspLogPackets AllCuspStabilizer AllCuspDoubleTransport HyperbolicQuotient AllCuspOrbitTransport
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma translation_zero (i : SingularCusp χ) : translation χ i 0=1 := by simp [translation]

lemma translation_add (i : SingularCusp χ) (n m : ℤ) :
    translation χ i (n+m)=translation χ i n*translation χ i m := by
  simp only [translation,zpow_add,map_mul]

lemma translation_comm (i : SingularCusp χ) (n m : ℤ) :
    translation χ i n*translation χ i m=translation χ i m*translation χ i n := by
  rw [←translation_add,←translation_add,add_comm]

lemma translated_zero (i j : SingularCusp χ) (a : effectiveGamma0 q) :
    translated χ i j a 0=a := by simp [translated,translation_zero]

lemma translated_add (i j : SingularCusp χ) (a : effectiveGamma0 q) (p s : ℤ × ℤ) :
    translated χ i j (translated χ i j a p) s=translated χ i j a (p+s) := by
  simp only [translated,Prod.fst_add,Prod.snd_add,translation_add]
  rw [show translation χ j s.2 * (translation χ j p.2*a*translation χ i p.1) * translation χ i s.1 =
    (translation χ j s.2 * translation χ j p.2)*a*(translation χ i p.1*translation χ i s.1) by group,
    translation_comm χ j s.2 p.2]

/-- Actual nonlinked transporters; the center has already been removed by the effective group. -/
abbrev Off (i j : SingularCusp χ) := {a : effectiveGamma0 q // ¬Linked χ i j a}

/-- Both exact cusp stabilizers acting on a genuine off transporter. -/
def act (i j : SingularCusp χ) (a : Off χ i j) (p : ℤ × ℤ) : Off χ i j :=
  ⟨translated χ i j a.val p, translated_off χ i j a.val a.property p⟩

lemma act_zero (i j : SingularCusp χ) (a : Off χ i j) : act χ i j a 0=a :=
  Subtype.ext (translated_zero χ i j a.val)

lemma act_add (i j : SingularCusp χ) (a : Off χ i j) (p s : ℤ × ℤ) :
    act χ i j (act χ i j a p) s=act χ i j a (p+s) :=
  Subtype.ext (translated_add χ i j a.val p s)

lemma act_injective (i j : SingularCusp χ) (a : Off χ i j) : Function.Injective (act χ i j a) := by
  obtain ⟨b,hb⟩ := gamma0Projection_surjective q a.val
  intro p s h
  have ha : ¬Linked χ i j (gamma0Projection q b) := hb ▸ a.property
  apply translated_injective χ i j b ha
  have hval : translated χ i j a.val p=translated χ i j a.val s := congrArg Subtype.val h
  simpa only [hb] using hval

/-- Genuine double-coset equivalence under the full effective cusp stabilizers. -/
def relation (i j : SingularCusp χ) : Setoid (Off χ i j) where
  r a b := ∃ p : ℤ × ℤ, act χ i j a p=b
  iseqv := {
    refl := fun a => ⟨0,act_zero χ i j a⟩
    symm := by
      rintro a b ⟨p,rfl⟩
      refine ⟨-p,?_⟩
      rw [act_add,add_neg_cancel,act_zero]
    trans := by
      rintro a b c ⟨p,rfl⟩ ⟨s,rfl⟩
      exact ⟨p+s,(act_add χ i j a p s).symm⟩ }

/-- The actual off double-coset index between the two fixed cusp representatives. -/
def Classes (i j : SingularCusp χ) := Quotient (relation χ i j)

/-- A chosen true transporter, not a postulated scattering coefficient. -/
def representative (i j : SingularCusp χ) (d : Classes χ i j) : Off χ i j := Quotient.out d

/-- Parametrization of each genuine double coset by the two integer translations. -/
def flatten (i j : SingularCusp χ) (v : Classes χ i j × (ℤ × ℤ)) : Off χ i j :=
  act χ i j (representative χ i j v.1) v.2

lemma class_flatten (i j : SingularCusp χ) (v : Classes χ i j × (ℤ × ℤ)) :
    Quotient.mk (relation χ i j) (flatten χ i j v)=v.1 := by
  have h : Quotient.mk (relation χ i j) (representative χ i j v.1)=
      Quotient.mk (relation χ i j) (flatten χ i j v) := Quotient.sound ⟨v.2,rfl⟩
  exact h.symm.trans (Quotient.out_eq v.1)

lemma flatten_bijective (i j : SingularCusp χ) : Function.Bijective (flatten χ i j) := by
  constructor
  · rintro ⟨d,p⟩ ⟨e,s⟩ h
    have he : d=e := (class_flatten χ i j (d,p)).symm.trans
      ((congrArg (Quotient.mk (relation χ i j)) h).trans (class_flatten χ i j (e,s)))
    subst e
    have hp : p=s := act_injective χ i j (representative χ i j d) h
    exact Prod.ext rfl hp
  · intro a
    let d : Classes χ i j := Quotient.mk (relation χ i j) a
    have h : relation χ i j (representative χ i j d) a := Quotient.exact (Quotient.out_eq d)
    obtain ⟨p,hp⟩ := h
    exact ⟨(d,p),hp⟩

/-- No central or stabilizer multiplicity remains in the full off transporter sum. -/
def equivalence (i j : SingularCusp χ) : (Classes χ i j × (ℤ × ℤ)) ≃ Off χ i j :=
  Equiv.ofBijective (flatten χ i j) (flatten_bijective χ i j)

end DirichletWeylBound.AllCuspDoubleCosets

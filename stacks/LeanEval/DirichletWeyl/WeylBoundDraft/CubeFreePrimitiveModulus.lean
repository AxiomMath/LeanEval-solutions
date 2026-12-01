module

public import LeanEval.DirichletWeyl.WeylBoundDraft.Arithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterCRT

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CubeFreePrimitiveModulus
open Complex

lemma character_two (χ : DirichletCharacter ℂ 2) : χ=1 := by
  apply MulChar.ext
  intro u
  have hu : ∀ v : (ZMod 2)ˣ,v=1 := by decide
  simp only [hu u,Units.val_one,map_one]

lemma not_primitive_two (χ : DirichletCharacter ℂ 2) : ¬χ.IsPrimitive := by
  intro h
  rw [DirichletCharacter.isPrimitive_def,character_two χ,DirichletCharacter.conductor_one] at h
  norm_num at h

/-- A primitive character cannot have conductor twice an odd number. -/
lemma not_primitive_twice_odd {m : ℕ} [NeZero m] (hm : Odd m)
    (χ : DirichletCharacter ℂ (2*m)) : ¬χ.IsPrimitive := by
  intro hχ
  have h := (CharacterCRT.factors_isPrimitive (Nat.coprime_two_left.mpr hm) χ hχ).1
  exact not_primitive_two _ h

/-- Exact modulus cases for the immutable cube-free primitive benchmark. -/
theorem cases {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    Odd q ∨ ∃ m : ℕ,Odd m ∧ m.IsCubeFree' ∧ q=4*m ∧ (4:ℕ).Coprime m := by
  by_cases ho : Odd q
  · exact Or.inl ho
  right
  obtain ⟨n,hn⟩ := Nat.not_odd_iff_even.mp ho
  have he : q=2*n := by omega
  clear hn
  by_cases hon : Odd n
  · subst q
    have : NeZero n := ⟨fun hz=>NeZero.ne (2*n) (by rw [hz,mul_zero])⟩
    exact (not_primitive_twice_odd hon χ hχ).elim
  obtain ⟨m,hm⟩ := Nat.not_odd_iff_even.mp hon
  have hq4 : q=4*m := by omega
  have hom : Odd m := by
    by_contra h
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
    have hd : (2:ℕ)^3∣q := ⟨k,by omega⟩
    exact hq.prime_cube_not_dvd Nat.prime_two hd
  refine ⟨m,hom,hq.of_dvd ⟨4,by omega⟩,hq4,?_⟩
  simpa using (Nat.coprime_two_left.mpr hom).pow_left 2

end DirichletWeylBound.CubeFreePrimitiveModulus

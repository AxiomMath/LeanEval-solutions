module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterSumCRT

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound
namespace CharacterCRT

variable {m n : ℕ}

/-- Restriction along the first factor of a ring-product equivalence. -/
noncomputable def leftFactor (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (χ : DirichletCharacter ℂ (m*n)) : DirichletCharacter ℂ m where
  toFun a := χ (e.symm (a,1))
  map_one' := by
    change χ (e.symm 1) = 1
    rw [map_one, map_one]
  map_mul' a b := by
    have he : (a*b, (1 : ZMod n)) = (a,1)*(b,1) := by ext <;> simp
    rw [he, map_mul, map_mul]
  map_nonunit' a ha := by
    apply χ.map_nonunit
    intro hu
    apply ha
    have h := (hu.map e).map (RingHom.fst (ZMod m) (ZMod n))
    simpa using h

/-- Restriction along the second factor of a ring-product equivalence. -/
noncomputable def rightFactor (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (χ : DirichletCharacter ℂ (m*n)) : DirichletCharacter ℂ n where
  toFun b := χ (e.symm (1,b))
  map_one' := by
    change χ (e.symm 1) = 1
    rw [map_one, map_one]
  map_mul' a b := by
    have he : ((1 : ZMod m), a*b) = (1,a)*(1,b) := by ext <;> simp
    rw [he, map_mul, map_mul]
  map_nonunit' b hb := by
    apply χ.map_nonunit
    intro hu
    apply hb
    have h := (hu.map e).map (RingHom.snd (ZMod m) (ZMod n))
    simpa using h

/-- Pointwise character factorization, including nonunits. -/
theorem factorization (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (χ : DirichletCharacter ℂ (m*n)) (z : ZMod (m*n)) :
    χ z = leftFactor e χ (e z).1 * rightFactor e χ (e z).2 := by
  change χ z = χ (e.symm ((e z).1,1)) * χ (e.symm (1,(e z).2))
  rw [← map_mul, ← map_mul]
  have he : (((e z).1, (1 : ZMod n)) * (1,(e z).2)) = e z := by ext <;> simp
  rw [he, e.symm_apply_apply]

lemma crt_fst (h : m.Coprime n) (z : ZMod (m*n)) :
    (ZMod.chineseRemainder h z).1 = ZMod.cast z := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast, ZMod.cast_intCast (m.dvd_mul_right n)]
  rfl

lemma crt_snd (h : m.Coprime n) (z : ZMod (m*n)) :
    (ZMod.chineseRemainder h z).2 = ZMod.cast z := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast, ZMod.cast_intCast (n.dvd_mul_left m)]
  rfl

/-- The pointwise splitting is the product of the two change-of-level characters. -/
theorem eq_changeLevel_mul (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n)) :
    χ = DirichletCharacter.changeLevel (m.dvd_mul_right n) (leftFactor (ZMod.chineseRemainder h) χ) *
      DirichletCharacter.changeLevel (n.dvd_mul_left m) (rightFactor (ZMod.chineseRemainder h) χ) := by
  apply MulChar.ext
  intro u
  rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd, ← crt_fst h, ← crt_snd h]
  exact factorization (ZMod.chineseRemainder h) χ u

variable [NeZero m] [NeZero n]

/-- Both CRT factors of a primitive character are primitive. -/
theorem factors_isPrimitive (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n))
    (hχ : χ.IsPrimitive) :
    (leftFactor (ZMod.chineseRemainder h) χ).IsPrimitive ∧
      (rightFactor (ZMod.chineseRemainder h) χ).IsPrimitive := by
  let χm := leftFactor (ZMod.chineseRemainder h) χ
  let χn := rightFactor (ZMod.chineseRemainder h) χ
  have hc : m*n ∣ χm.conductor * χn.conductor := by
    have hh := DirichletCharacter.conductor_mul_dvd_lcm_conductor
      (DirichletCharacter.changeLevel (m.dvd_mul_right n) χm)
      (DirichletCharacter.changeLevel (n.dvd_mul_left m) χn)
    rw [← eq_changeLevel_mul h χ, hχ, DirichletCharacter.conductor_changeLevel,
      DirichletCharacter.conductor_changeLevel] at hh
    exact hh.trans (Nat.lcm_dvd_mul _ _)
  have hm : m ∣ χm.conductor :=
    (Nat.Coprime.of_dvd_right χn.conductor_dvd_level h).dvd_mul_right.mp
      ((m.dvd_mul_right n).trans hc)
  have hn : n ∣ χn.conductor :=
    (Nat.Coprime.of_dvd_right χm.conductor_dvd_level h.symm).dvd_mul_left.mp
      ((n.dvd_mul_left m).trans hc)
  exact ⟨Nat.dvd_antisymm χm.conductor_dvd_level hm,
    Nat.dvd_antisymm χn.conductor_dvd_level hn⟩

/-- Existence of the two primitive character factors, without factorization hypotheses. -/
theorem exists_primitive_factors (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n))
    (hχ : χ.IsPrimitive) :
    ∃ χm : DirichletCharacter ℂ m, ∃ χn : DirichletCharacter ℂ n,
      χm.IsPrimitive ∧ χn.IsPrimitive ∧
        ∀ z, χ z = χm (ZMod.chineseRemainder h z).1 * χn (ZMod.chineseRemainder h z).2 := by
  obtain ⟨hm,hn⟩ := factors_isPrimitive h χ hχ
  exact ⟨_,_,hm,hn,factorization (ZMod.chineseRemainder h) χ⟩

/-- Unconditional CRT multiplicativity using the constructed character factors. -/
theorem localCharacterSum_mul (h : m.Coprime n) (χ ψ : DirichletCharacter ℂ (m*n)) :
    localCharacterSum χ ψ =
      localCharacterSum (leftFactor (ZMod.chineseRemainder h) χ) (leftFactor (ZMod.chineseRemainder h) ψ) *
      localCharacterSum (rightFactor (ZMod.chineseRemainder h) χ) (rightFactor (ZMod.chineseRemainder h) ψ) :=
  localCharacterSum_mul_of_factors h χ ψ _ _ _ _
    (factorization (ZMod.chineseRemainder h) χ) (factorization (ZMod.chineseRemainder h) ψ)

end CharacterCRT
end DirichletWeylBound

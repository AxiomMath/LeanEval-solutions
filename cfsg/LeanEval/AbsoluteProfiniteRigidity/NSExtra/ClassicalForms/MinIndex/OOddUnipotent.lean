module

public import Mathlib
public import CFSG.Open.StatedDefs

/-!
# Eichler (Siegel) transformations in the odd-dimensional orthogonal group

For the quadratic form `Q = StatedQuadOdd n K` on `K^{(n+n+1)}` we define the polar form `bil`,
the Eichler transformations `E a b : v ↦ v + B(v,a) b - B(v,b) a - Q(b) B(v,a) a`
(`a` isotropic, `b ⊥ a`) as elements of `GL`, prove that they are isometries, form an elementary
abelian family `E a b · E a b' = E a (b + b')`, are conjugated by isometries `g` to `E (g a) (g b)`,
and (in odd characteristic) lie in the group `Ω = StatedOmega Q` whenever a sign-change
isometry negates `a` and fixes `b`.
-/

@[expose] public section

namespace RandomGeneration
namespace OOdd

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- The index set of the odd-dimensional orthogonal model. -/
abbrev Idx (n : ℕ) := Fin n ⊕ Fin n ⊕ Unit

/-- The quadratic form. -/
abbrev Qf (v : Idx n → K) : K := StatedQuadOdd n K v

/-- The polar form of `Qf`. -/
def bil (v w : Idx n → K) : K :=
  ∑ i, (v (.inl i) * w (.inr (.inl i)) + w (.inl i) * v (.inr (.inl i))) +
    2 * (v (.inr (.inr ())) * w (.inr (.inr ())))

theorem Qf_add (v w : Idx n → K) : Qf (v + w) = Qf v + Qf w + bil v w := by
  simp only [Qf, StatedQuadOdd, bil, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem Qf_smul (c : K) (v : Idx n → K) : Qf (c • v) = c ^ 2 * Qf v := by
  simp only [Qf, StatedQuadOdd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

theorem bil_comm (v w : Idx n → K) : bil v w = bil w v := by
  simp only [bil]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

theorem bil_add_left (u v w : Idx n → K) : bil (u + v) w = bil u w + bil v w := by
  simp only [bil, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem bil_smul_left (c : K) (v w : Idx n → K) : bil (c • v) w = c * bil v w := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

theorem bil_neg_left (v w : Idx n → K) : bil (-v) w = - bil v w := by
  have := bil_smul_left (-1) v w
  simpa using this

theorem bil_add_right (u v w : Idx n → K) : bil u (v + w) = bil u v + bil u w := by
  rw [bil_comm, bil_add_left, bil_comm v, bil_comm w]

theorem bil_smul_right (c : K) (v w : Idx n → K) : bil v (c • w) = c * bil v w := by
  rw [bil_comm, bil_smul_left, bil_comm]

theorem bil_zero_left (w : Idx n → K) : bil 0 w = 0 := by
  simpa using bil_smul_left 0 (0 : Idx n → K) w

theorem bil_zero_right (w : Idx n → K) : bil w 0 = 0 := by
  rw [bil_comm, bil_zero_left]

theorem bil_self (v : Idx n → K) : bil v v = 2 * Qf v := by
  have := Qf_add v v
  rw [← two_smul K v] at this
  have h2 := Qf_smul (2 : K) v
  rw [h2] at this
  linear_combination (-1 : K) * this

/-- The action of a matrix in `GL` on vectors. -/
def act (A : GL (Idx n) K) (v : Idx n → K) : Idx n → K :=
  (A : Matrix (Idx n) (Idx n) K).mulVec v

@[simp] theorem act_mul (A B : GL (Idx n) K) (v : Idx n → K) : act (A * B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

@[simp] theorem act_one (v : Idx n → K) : act (1 : GL (Idx n) K) v = v := by
  simp [act]

theorem act_add (A : GL (Idx n) K) (v w : Idx n → K) : act A (v + w) = act A v + act A w :=
  Matrix.mulVec_add _ _ _

theorem act_smul (A : GL (Idx n) K) (c : K) (v : Idx n → K) : act A (c • v) = c • act A v :=
  Matrix.mulVec_smul _ _ _

theorem act_neg (A : GL (Idx n) K) (v : Idx n → K) : act A (-v) = - act A v :=
  Matrix.mulVec_neg _ _

theorem act_inv_act (A : GL (Idx n) K) (v : Idx n → K) : act A⁻¹ (act A v) = v := by
  rw [← act_mul]; simp

theorem act_act_inv (A : GL (Idx n) K) (v : Idx n → K) : act A (act A⁻¹ v) = v := by
  rw [← act_mul]; simp

theorem eq_of_act {A B : GL (Idx n) K} (h : ∀ v, act A v = act B v) : A = B := by
  apply Units.ext
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [act, Matrix.mulVec_single_one] using this

/-- Construct an element of `GL` from a linear endomorphism with a two-sided inverse. -/
noncomputable def mkGL (f g : (Idx n → K) →ₗ[K] (Idx n → K)) (h1 : f ∘ₗ g = LinearMap.id)
    (h2 : g ∘ₗ f = LinearMap.id) : GL (Idx n) K :=
  Matrix.GeneralLinearGroup.toLin.symm ⟨f, g, h1, h2⟩

theorem act_mkGL (f g : (Idx n → K) →ₗ[K] (Idx n → K)) (h1 : f ∘ₗ g = LinearMap.id)
    (h2 : g ∘ₗ f = LinearMap.id) (v : Idx n → K) : act (mkGL f g h1 h2) v = f v := by
  have := Matrix.GeneralLinearGroup.coe_toLin (Matrix.GeneralLinearGroup.toLin.symm
    (⟨f, g, h1, h2⟩ : LinearMap.GeneralLinearGroup K (Idx n → K)))
  simp only [MulEquiv.apply_symm_apply] at this
  have h := congrArg (fun F => F v) this
  simpa [act, mkGL] using h.symm

theorem Qf_zero : Qf (0 : Idx n → K) = 0 := by simp [Qf, StatedQuadOdd]

theorem bil_neg_right (v w : Idx n → K) : bil v (-w) = - bil v w := by
  rw [bil_comm, bil_neg_left, bil_comm]

theorem bil_self_zero {a : Idx n → K} (h : Qf a = 0) : bil a a = 0 := by
  rw [bil_self, h, mul_zero]

/-- The Eichler map `v ↦ v + B(v,a) b - (B(v,b) + Q(b) B(v,a)) a`. -/
def eichFun (a b v : Idx n → K) : Idx n → K :=
  v + (bil v a • b + (-(bil v b + Qf b * bil v a)) • a)

/-- The Eichler map as a linear map. -/
def eichLin (a b : Idx n → K) : (Idx n → K) →ₗ[K] (Idx n → K) where
  toFun := eichFun a b
  map_add' u v := by
    simp only [eichFun, bil_add_left, bil_add_right, mul_add, add_smul, neg_add, smul_add]
    abel
  map_smul' c v := by
    simp only [eichFun, bil_smul_left, mul_add, smul_add, RingHom.id_apply, smul_smul]
    module

theorem eichLin_apply (a b v : Idx n → K) : eichLin a b v = eichFun a b v := rfl

theorem eichFun_zero_right (a v : Idx n → K) : eichFun a 0 v = v := by
  simp [eichFun, bil_zero_right, Qf_zero]

/-- Composition law. -/
theorem eichFun_comp {a b b' : Idx n → K} (hQ : Qf a = 0) (hb : bil a b = 0)
    (hb' : bil a b' = 0) (v : Idx n → K) :
    eichFun a b (eichFun a b' v) = eichFun a (b + b') v := by
  have haa : bil a a = 0 := bil_self_zero hQ
  have h1 : bil b a = 0 := by rw [bil_comm]; exact hb
  have h1' : bil b' a = 0 := by rw [bil_comm]; exact hb'
  have hQb : Qf (b + b') = Qf b + Qf b' + bil b b' := Qf_add b b'
  simp only [eichFun, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, haa, h1, h1',
    hb, hb', hQb, mul_zero, add_zero, bil_neg_left, bil_comm b' b, neg_mul, zero_add,
    Pi.add_apply]
  module

theorem eichLin_comp_neg {a b : Idx n → K} (hQ : Qf a = 0) (hab : bil a b = 0) :
    eichLin a b ∘ₗ eichLin a (-b) = LinearMap.id := by
  have : bil a (-b) = 0 := by rw [bil_neg_right, hab, neg_zero]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, eichLin_apply, LinearMap.id_apply]
  rw [eichFun_comp hQ hab this, add_neg_cancel, eichFun_zero_right]

theorem eichLin_neg_comp {a b : Idx n → K} (hQ : Qf a = 0) (hab : bil a b = 0) :
    eichLin a (-b) ∘ₗ eichLin a b = LinearMap.id := by
  have : bil a (-b) = 0 := by rw [bil_neg_right, hab, neg_zero]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, eichLin_apply, LinearMap.id_apply]
  rw [eichFun_comp hQ this hab, neg_add_cancel, eichFun_zero_right]

/-- An Eichler transformation as an element of `GL`. -/
noncomputable def E (a b : Idx n → K) (hQ : Qf a = 0) (hab : bil a b = 0) : GL (Idx n) K :=
  mkGL (eichLin a b) (eichLin a (-b)) (eichLin_comp_neg hQ hab) (eichLin_neg_comp hQ hab)

theorem act_E {a b : Idx n → K} (hQ : Qf a = 0) (hab : bil a b = 0) (v : Idx n → K) :
    act (E a b hQ hab) v = eichFun a b v := by
  simp [E, act_mkGL, eichLin_apply]

theorem E_mul {a b b' : Idx n → K} (hQ : Qf a = 0) (hb : bil a b = 0) (hb' : bil a b' = 0)
    (hbb : bil a (b + b') = 0) :
    E a b hQ hb * E a b' hQ hb' = E a (b + b') hQ hbb := by
  apply eq_of_act
  intro v
  rw [act_mul, act_E, act_E, act_E, eichFun_comp hQ hb hb']

theorem E_zero (a : Idx n → K) (hQ : Qf a = 0) (h0 : bil a 0 = 0) : E a 0 hQ h0 = 1 := by
  apply eq_of_act
  intro v
  rw [act_E, act_one, eichFun_zero_right]

theorem E_inv {a b : Idx n → K} (hQ : Qf a = 0) (hb : bil a b = 0) (hb' : bil a (-b) = 0) :
    (E a b hQ hb)⁻¹ = E a (-b) hQ hb' := by
  apply inv_eq_of_mul_eq_one_right
  rw [E_mul hQ hb hb' (by rw [add_neg_cancel]; exact bil_zero_right _)]
  convert E_zero a hQ (bil_zero_right _) using 2
  exact add_neg_cancel b

/-- `Qf (E · v) = Qf v`. -/
theorem Qf_act_E {a b : Idx n → K} (hQ : Qf a = 0) (hab : bil a b = 0) (v : Idx n → K) :
    Qf (act (E a b hQ hab) v) = Qf v := by
  rw [act_E]
  have h1 : bil b a = 0 := by rw [bil_comm]; exact hab
  simp only [eichFun]
  set α := bil v a
  set β := bil v b
  set γ := -(β + Qf b * α)
  have e1 : Qf (v + (α • b + γ • a)) = Qf v + Qf (α • b + γ • a) + bil v (α • b + γ • a) :=
    Qf_add _ _
  have e2 : Qf (α • b + γ • a) = α ^ 2 * Qf b + γ ^ 2 * Qf a + bil (α • b) (γ • a) := by
    rw [Qf_add, Qf_smul, Qf_smul]
  have e3 : bil (α • b) (γ • a) = α * γ * bil b a := by
    rw [bil_smul_left, bil_smul_right]; ring
  have e4 : bil v (α • b + γ • a) = α * β + γ * α := by
    rw [bil_add_right, bil_smul_right, bil_smul_right]
  rw [e1, e2, e3, e4, hQ, h1]
  simp only [γ]
  ring

/-- `g` preserves `Qf`. -/
def IsoPred (g : GL (Idx n) K) : Prop := ∀ v, Qf (act g v) = Qf v

theorem IsoPred.mul {g h : GL (Idx n) K} (hg : IsoPred g) (hh : IsoPred h) : IsoPred (g * h) := by
  intro v; rw [act_mul, hg, hh]

theorem IsoPred.inv {g : GL (Idx n) K} (hg : IsoPred g) : IsoPred g⁻¹ := by
  intro v; rw [← hg (act g⁻¹ v), act_act_inv]

theorem isoPred_E {a b : Idx n → K} (hQ : Qf a = 0) (hab : bil a b = 0) :
    IsoPred (E a b hQ hab) := fun v => Qf_act_E hQ hab v

theorem IsoPred.bil_act {g : GL (Idx n) K} (hg : IsoPred g) (v w : Idx n → K) :
    bil (act g v) (act g w) = bil v w := by
  have h1 := Qf_add v w
  have h2 := Qf_add (act g v) (act g w)
  rw [← act_add, hg, hg, hg] at h2
  linear_combination h2.symm - h1.symm

theorem IsoPred.Qf_act {g : GL (Idx n) K} (hg : IsoPred g) (v : Idx n → K) :
    Qf (act g v) = Qf v := hg v

/-- Conjugating an Eichler transformation by an isometry. -/
theorem conj_E {g : GL (Idx n) K} (hg : IsoPred g) {a b : Idx n → K} (hQ : Qf a = 0)
    (hab : bil a b = 0) (hQ' : Qf (act g a) = 0) (hab' : bil (act g a) (act g b) = 0) :
    g * E a b hQ hab * g⁻¹ = E (act g a) (act g b) hQ' hab' := by
  apply eq_of_act
  intro v
  rw [act_mul, act_mul, act_E, act_E]
  have h1 : bil (act g⁻¹ v) a = bil v (act g a) := by
    have := hg.bil_act (act g⁻¹ v) a
    rw [act_act_inv] at this
    exact this.symm
  have h2 : bil (act g⁻¹ v) b = bil v (act g b) := by
    have := hg.bil_act (act g⁻¹ v) b
    rw [act_act_inv] at this
    exact this.symm
  simp only [eichFun, act_add, act_smul, act_act_inv, h1, h2, hg.Qf_act]

theorem E_congr {a a' b b' : Idx n → K} (ha : a = a') (hb : b = b') (hQ : Qf a = 0)
    (hab : bil a b = 0) (hQ' : Qf a' = 0) (hab' : bil a' b' = 0) :
    E a b hQ hab = E a' b' hQ' hab' := by
  subst ha; subst hb; rfl

theorem E_neg_left {a b : Idx n → K} (hQ : Qf (-a) = 0) (hab : bil (-a) b = 0)
    (hQ' : Qf a = 0) (hab' : bil a (-b) = 0) : E (-a) b hQ hab = E a (-b) hQ' hab' := by
  apply eq_of_act
  intro v
  rw [act_E, act_E]
  have : Qf (-b) = Qf b := by
    have := Qf_smul (-1) b
    simpa using this
  simp only [eichFun, bil_neg_left, bil_neg_right, this]
  module

/-- The sign change of the `i`-th hyperbolic pair. -/
def signv (i : Fin n) (x : Idx n) : K := if x = .inl i ∨ x = .inr (.inl i) then -1 else 1

/-- The sign change as a linear map. -/
def negLin (i : Fin n) : (Idx n → K) →ₗ[K] (Idx n → K) where
  toFun v := fun x => signv i x * v x
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c v := by ext x; simp [mul_left_comm]

theorem signv_mul_self (i : Fin n) (x : Idx n) : signv (K := K) i x * signv i x = 1 := by
  unfold signv; split_ifs <;> simp

theorem negLin_comp (i : Fin n) : negLin (K := K) i ∘ₗ negLin i = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  ext x
  simp only [LinearMap.comp_apply, negLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  rw [← mul_assoc, signv_mul_self, one_mul]

/-- The sign change as an element of `GL`. -/
noncomputable def negAt (i : Fin n) : GL (Idx n) K := mkGL (negLin i) (negLin i) (negLin_comp i) (negLin_comp i)

theorem act_negAt (i : Fin n) (v : Idx n → K) (x : Idx n) : act (negAt i) v x = signv i x * v x := by
  simp [negAt, act_mkGL, negLin]

theorem isoPred_negAt (i : Fin n) : IsoPred (negAt (n := n) (K := K) i) := by
  intro v
  simp only [Qf, StatedQuadOdd, act_negAt]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [signv]
    · simp [signv, hj]
  · simp [signv]

theorem Qf_neg (v : Idx n → K) : Qf (-v) = Qf v := by
  have := Qf_smul (-1) v
  simpa using this

theorem commutator_mem_omega {g h : GL (Idx n) K} (hg : IsoPred g) (hh : IsoPred h) :
    g * h * g⁻¹ * h⁻¹ ∈ StatedOmega (StatedQuadOdd n K) := by
  unfold StatedOmega
  have h1 : g ∈ {A : GL (Idx n) K | ∀ v, StatedQuadOdd n K (Matrix.mulVec (A : Matrix (Idx n) (Idx n) K) v) = StatedQuadOdd n K v} := hg
  have h2 : h ∈ {A : GL (Idx n) K | ∀ v, StatedQuadOdd n K (Matrix.mulVec (A : Matrix (Idx n) (Idx n) K) v) = StatedQuadOdd n K v} := hh
  exact Subgroup.commutator_mem_commutator (Subgroup.subset_closure h1) (Subgroup.subset_closure h2)

/-- In odd characteristic an Eichler transformation negated by a sign change lies in `Ω`. -/
theorem E_mem_omega (h2 : (2 : K) ≠ 0) (i : Fin n) {a b : Idx n → K} (hQ : Qf a = 0)
    (hab : bil a b = 0) (ha : act (negAt i) a = -a) (hb : act (negAt i) b = b) :
    E a b hQ hab ∈ StatedOmega (StatedQuadOdd n K) := by
  set b' : Idx n → K := (-(2 : K)⁻¹) • b with hb'def
  have hab1 : bil a b' = 0 := by rw [hb'def, bil_smul_right, hab, mul_zero]
  have hab2 : bil a (-b') = 0 := by rw [bil_neg_right, hab1, neg_zero]
  have hbb' : act (negAt i) b' = b' := by rw [hb'def, act_smul, hb]
  have hQ1 : Qf (act (negAt i) a) = 0 := by rw [ha, Qf_neg]; exact hQ
  have hab1' : bil (act (negAt i) a) (act (negAt i) b') = 0 := by
    rw [ha, hbb', bil_neg_left, hab1, neg_zero]
  have hQneg : Qf (-a) = 0 := by rw [Qf_neg]; exact hQ
  have hneg : bil (-a) b' = 0 := by rw [bil_neg_left, hab1, neg_zero]
  have c1 := conj_E (isoPred_negAt i) hQ hab1 hQ1 hab1'
  have c2 : E (act (negAt i) a) (act (negAt i) b') hQ1 hab1' = E a (-b') hQ hab2 :=
    (E_congr ha hbb' hQ1 hab1' hQneg hneg).trans (E_neg_left hQneg hneg hQ hab2)
  have c3 : (E a b' hQ hab1)⁻¹ = E a (-b') hQ hab2 := E_inv hQ hab1 hab2
  have hsum : bil a (-b' + -b') = 0 := by rw [bil_add_right, hab2, add_zero]
  have key : negAt i * E a b' hQ hab1 * (negAt i)⁻¹ * (E a b' hQ hab1)⁻¹ = E a b hQ hab := by
    rw [c1, c2, c3, E_mul hQ hab2 hab2 hsum]
    apply E_congr rfl _
    rw [hb'def]
    simp only [neg_smul, neg_neg]
    rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
  rw [← key]
  exact commutator_mem_omega (isoPred_negAt i) (isoPred_E hQ hab1)

section Coordinates

variable {n : ℕ}

/-- A vector supported on the first half of the hyperbolic coordinates. -/
def vX (u : Fin n → K) : Idx n → K := Sum.elim u (fun _ => 0)

/-- A vector supported on the second half of the hyperbolic coordinates. -/
def vY (u : Fin n → K) : Idx n → K := Sum.elim (fun _ => 0) (Sum.elim u (fun _ => 0))

@[simp] theorem vX_inl (u : Fin n → K) (i : Fin n) : vX u (.inl i) = u i := rfl
@[simp] theorem vX_inr (u : Fin n → K) (i : Fin n ⊕ Unit) : vX u (.inr i) = 0 := rfl
@[simp] theorem vY_inl (u : Fin n → K) (i : Fin n) : vY u (.inl i) = 0 := rfl
@[simp] theorem vY_inr_inl (u : Fin n → K) (i : Fin n) : vY u (.inr (.inl i)) = u i := rfl
@[simp] theorem vY_inr_inr (u : Fin n → K) (i : Unit) : vY u (.inr (.inr i)) = 0 := rfl

theorem vX_add (u u' : Fin n → K) : vX (u + u') = vX u + vX u' := by
  funext x; rcases x with i | i | i <;> simp
theorem vX_sub (u u' : Fin n → K) : vX (u - u') = vX u - vX u' := by
  funext x; rcases x with i | i | i <;> simp
theorem vX_smul (c : K) (u : Fin n → K) : vX (c • u) = c • vX u := by
  funext x; rcases x with i | i | i <;> simp
theorem vX_zero : vX (0 : Fin n → K) = 0 := by
  funext x; rcases x with i | i | i <;> simp

theorem Qf_vX (u : Fin n → K) : Qf (vX u) = 0 := by simp [Qf, StatedQuadOdd]
theorem Qf_vY (u : Fin n → K) : Qf (vY u) = 0 := by simp [Qf, StatedQuadOdd]

theorem bil_vY_vX (u' u : Fin n → K) : bil (vY u') (vX u) = ∑ i, u' i * u i := by
  simp [bil, mul_comm]
theorem bil_vX_vY (u u' : Fin n → K) : bil (vX u) (vY u') = ∑ i, u i * u' i := by
  simp [bil]
theorem bil_vX_vX (u u' : Fin n → K) : bil (vX u) (vX u') = 0 := by simp [bil]
theorem bil_vY_vY (u u' : Fin n → K) : bil (vY u) (vY u') = 0 := by simp [bil]

theorem negAt_vX_of_zero (i : Fin n) (u : Fin n → K) (hu : u i = 0) :
    act (negAt i) (vX u) = vX u := by
  funext x
  rw [act_negAt]
  rcases x with j | j | j
  · by_cases hj : j = i
    · subst hj; simp [hu]
    · simp [signv, hj]
  · simp
  · simp

theorem negAt_vY_of_zero (i : Fin n) (u : Fin n → K) (hu : u i = 0) :
    act (negAt i) (vY u) = vY u := by
  funext x
  rw [act_negAt]
  rcases x with j | j | j
  · simp
  · by_cases hj : j = i
    · subst hj; simp [hu]
    · simp [signv, hj]
  · simp

theorem negAt_vX_single (i : Fin n) :
    act (negAt i) (vX (Pi.single i (1 : K))) = - vX (Pi.single i 1) := by
  funext x
  rw [act_negAt]
  rcases x with j | j | j
  · by_cases hj : j = i
    · subst hj; simp [signv]
    · simp [signv, hj]
  · simp
  · simp

theorem negAt_vY_single (i : Fin n) :
    act (negAt i) (vY (Pi.single i (1 : K))) = - vY (Pi.single i 1) := by
  funext x
  rw [act_negAt]
  rcases x with j | j | j
  · simp
  · by_cases hj : j = i
    · subst hj; simp [signv]
    · simp [signv, hj]
  · simp

end Coordinates

section Specific

variable {m : ℕ}

/-- The isotropic vector `a₀` (the `y`-basis vector of the first hyperbolic pair). -/
def a0 : Idx (m + 1) → K := vY (Pi.single 0 1)

/-- The vector with `x`-coordinates `(0, w)`. -/
def wv (w : Fin m → K) : Idx (m + 1) → K := vX (Fin.cons 0 w)

theorem Qf_a0 : Qf (a0 : Idx (m + 1) → K) = 0 := Qf_vY _

theorem bil_a0_wv (w : Fin m → K) : bil (a0 : Idx (m + 1) → K) (wv w) = 0 := by
  simp [a0, wv, bil_vY_vX, Pi.single_apply, Fin.sum_univ_succ]

theorem wv_add (w w' : Fin m → K) : wv (w + w') = wv w + wv w' := by
  rw [wv, wv, wv, ← vX_add]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem wv_zero : wv (0 : Fin m → K) = 0 := by
  rw [wv, ← vX_zero]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem bil_a0_wv_add (w w' : Fin m → K) : bil (a0 : Idx (m + 1) → K) (wv w + wv w') = 0 := by
  rw [bil_add_right, bil_a0_wv, bil_a0_wv, add_zero]

theorem act_negAt_a0 : act (negAt (0 : Fin (m + 1))) (a0 : Idx (m + 1) → K) = -a0 :=
  negAt_vY_single 0

theorem act_negAt_wv (w : Fin m → K) : act (negAt (0 : Fin (m + 1))) (wv w) = wv w :=
  negAt_vX_of_zero 0 _ (by simp)

/-- The Eichler group element attached to `w ∈ K^m`. -/
noncomputable def epsEl (w : Fin m → K) : GL (Idx (m + 1)) K := E a0 (wv w) Qf_a0 (bil_a0_wv w)

theorem epsEl_mul (w w' : Fin m → K) : epsEl w * epsEl w' = (epsEl (w + w') : GL (Idx (m + 1)) K) := by
  unfold epsEl
  rw [E_mul Qf_a0 (bil_a0_wv w) (bil_a0_wv w') (bil_a0_wv_add w w')]
  exact E_congr rfl (wv_add w w').symm _ _ _ _

theorem epsEl_zero : (epsEl (0 : Fin m → K) : GL (Idx (m + 1)) K) = 1 := by
  unfold epsEl
  rw [E_congr rfl wv_zero Qf_a0 (bil_a0_wv 0) Qf_a0 (bil_zero_right _)]
  exact E_zero _ _ _

theorem epsEl_mem_omega (h2 : (2 : K) ≠ 0) (w : Fin m → K) :
    (epsEl w : GL (Idx (m + 1)) K) ∈ StatedOmega (StatedQuadOdd (m + 1) K) :=
  E_mem_omega h2 0 _ _ act_negAt_a0 (act_negAt_wv w)

/-- The generator of the Levi part: shear `k` by `c`. -/
noncomputable def gamEl (k : Fin m) (c : Fin m → K) (hc : c k = 0) : GL (Idx (m + 1)) K :=
  E (vX (Pi.single k.succ 1)) (vY (Fin.cons 0 c)) (Qf_vX _)
    (by simp [bil_vX_vY, Pi.single_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hc])

theorem gamEl_mem_omega (h2 : (2 : K) ≠ 0) (k : Fin m) (c : Fin m → K) (hc : c k = 0) :
    (gamEl k c hc : GL (Idx (m + 1)) K) ∈ StatedOmega (StatedQuadOdd (m + 1) K) :=
  E_mem_omega h2 k.succ _ _ (negAt_vX_single _) (negAt_vY_of_zero _ _ (by simpa using hc))

theorem act_gamEl_a0 (k : Fin m) (c : Fin m → K) (hc : c k = 0) :
    act (gamEl k c hc) (a0 : Idx (m + 1) → K) = a0 := by
  rw [gamEl, act_E]
  simp [eichFun, a0, bil_vY_vX, bil_vY_vY, Pi.single_apply, Fin.sum_univ_succ, Fin.succ_ne_zero,
    Qf_vY]

theorem act_gamEl_wv (k : Fin m) (c : Fin m → K) (hc : c k = 0) (w : Fin m → K) :
    act (gamEl k c hc) (wv w) = wv (w - (∑ j, c j * w j) • Pi.single k 1) := by
  rw [gamEl, act_E]
  have h1 : bil (wv w) (vY (Fin.cons 0 c : Fin (m + 1) → K)) = ∑ j, c j * w j := by
    simp [wv, bil_vX_vY, Fin.sum_univ_succ, mul_comm]
  simp only [eichFun, wv, bil_vX_vX, bil_vX_vY, Qf_vY] at *
  rw [h1, zero_smul, zero_add, mul_zero, add_zero, ← vX_smul, ← vX_add]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · by_cases hj : j = k
    · subst hj; simp [Pi.single_apply, sub_eq_add_neg]
    · simp [Pi.single_apply, hj, Fin.succ_inj]

/-- Conjugating `ε w` by the Levi generator `γ k c` acts by the shear. -/
theorem gamEl_conj_epsEl (k : Fin m) (c : Fin m → K) (hc : c k = 0) (w : Fin m → K) :
    gamEl k c hc * epsEl w * (gamEl k c hc)⁻¹ =
      epsEl (w - (∑ j, c j * w j) • Pi.single k 1) := by
  have hQ' : Qf (act (gamEl k c hc) (a0 : Idx (m + 1) → K)) = 0 := by
    rw [act_gamEl_a0]; exact Qf_a0
  have hab' : bil (act (gamEl k c hc) (a0 : Idx (m + 1) → K))
      (act (gamEl k c hc) (wv w)) = 0 := by
    rw [act_gamEl_a0, act_gamEl_wv]; exact bil_a0_wv _
  have hI : IsoPred (gamEl k c hc : GL (Idx (m + 1)) K) := isoPred_E _ _
  rw [epsEl, conj_E hI Qf_a0 (bil_a0_wv w) hQ' hab']
  exact E_congr (act_gamEl_a0 k c hc) (act_gamEl_wv k c hc w) _ _ _ _

theorem act_scalar (s : Kˣ) (v : Idx (m + 1) → K) :
    act (Matrix.GeneralLinearGroup.scalar (Idx (m + 1)) s) v = (s : K) • v := by
  simp [act, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

theorem eq_zero_of_scalar_eq (w : Fin m → K) (s : Kˣ)
    (h : Matrix.GeneralLinearGroup.scalar (Idx (m + 1)) s = epsEl w) : w = 0 := by
  have h1 := congrArg (fun A => act A (vX (Pi.single 0 1 : Fin (m + 1) → K))) h
  simp only [act_scalar, epsEl, act_E, eichFun] at h1
  have hb1 : bil (vX (Pi.single 0 1 : Fin (m + 1) → K)) a0 = 1 := by
    simp [a0, bil_vX_vY, Pi.single_apply]
  have hb2 : bil (vX (Pi.single 0 1 : Fin (m + 1) → K)) (wv w) = 0 := bil_vX_vX _ _
  rw [hb1, hb2, wv, Qf_vX] at h1
  funext j
  have h3 := congrFun h1 (.inl j.succ)
  simp [a0, Pi.single_apply, Fin.succ_ne_zero] at h3
  simpa using h3.symm

/-- The Eichler group `Z`, as a homomorphism from `K^m` to the projective group. -/
noncomputable def epsHom (h2 : (2 : K) ≠ 0) :
    Multiplicative (Fin m → K) →* StatedProj (StatedOmega (StatedQuadOdd (m + 1) K)) :=
  (QuotientGroup.mk' ((StatedScalars (Idx (m + 1)) K).subgroupOf
      (StatedOmega (StatedQuadOdd (m + 1) K)))).comp
    (MonoidHom.codRestrict
      ({ toFun := fun w => epsEl (Multiplicative.toAdd w)
         map_one' := epsEl_zero
         map_mul' := fun a b => (epsEl_mul _ _).symm } :
        Multiplicative (Fin m → K) →* GL (Idx (m + 1)) K)
      (StatedOmega (StatedQuadOdd (m + 1) K)) (fun w => epsEl_mem_omega h2 _))

theorem epsHom_apply (h2 : (2 : K) ≠ 0) (w : Fin m → K) :
    epsHom h2 (Multiplicative.ofAdd w) =
      QuotientGroup.mk (⟨epsEl w, epsEl_mem_omega h2 w⟩ :
        StatedOmega (StatedQuadOdd (m + 1) K)) := rfl

theorem epsHom_injective (h2 : (2 : K) ≠ 0) : Function.Injective (epsHom (m := m) h2) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  induction w using Multiplicative.rec with
  | ofAdd w =>
    rw [epsHom_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hw
    obtain ⟨s, hs⟩ := hw
    have := eq_zero_of_scalar_eq w s hs
    rw [this]; rfl

end Specific

end OOdd
end RandomGeneration

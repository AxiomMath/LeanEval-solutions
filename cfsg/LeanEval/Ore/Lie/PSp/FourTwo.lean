module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.PSp.Borel

/-!
# `PSp_4(2) ≅ S₆` is not simple (over `ZMod 2`)

`Sp_4(2)` acts on the six odd quadratic forms `Q_a = Q₀ + ω(a,·)` (`Q₀(a) = 1`) polarizing to `ω`.
The sign of this permutation action is a homomorphism `Sp_4(2) → ±1`; a transvection acts as a transposition.
-/

public section

namespace CFSG.LeanEval.Ore.PSpFour

open CFSG.Open Matrix CFSG.LeanEval.Ore.PSpTorus

/-- The field `𝔽₂`. -/
abbrev F2 := ZMod 2
/-- The standard symplectic space `𝔽₂⁴`. -/
abbrev V := Fin 2 ⊕ Fin 2 → F2

/-- the symplectic form -/
def om (x y : V) : F2 := x ⬝ᵥ (Jm 2 F2) *ᵥ y

/-- the hyperbolic quadratic form -/
def Q0 (x : V) : F2 := x (Sum.inl 0) * x (Sum.inr 0) + x (Sum.inl 1) * x (Sum.inr 1)

lemma om_formula : ∀ x y : V, om x y =
    x (Sum.inl 0) * y (Sum.inr 0) + x (Sum.inr 0) * y (Sum.inl 0) +
    x (Sum.inl 1) * y (Sum.inr 1) + x (Sum.inr 1) * y (Sum.inl 1) := by
  decide


lemma om_mulVec {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2} (hM : IsSp M) (x y : V) :
    om (M *ᵥ x) (M *ᵥ y) = om x y := by
  unfold om
  have h1 : (M *ᵥ x) ⬝ᵥ (Jm 2 F2 *ᵥ (M *ᵥ y)) = x ⬝ᵥ (Mᵀ *ᵥ (Jm 2 F2 *ᵥ (M *ᵥ y))) := by
    rw [dotProduct_comm (M *ᵥ x), Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]
  rw [h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have : Mᵀ * Jm 2 F2 * M = Jm 2 F2 := hM
  rw [this]


/-- The group `Sp₄(𝔽₂)`. -/
abbrev G2 := StatedSp 2 F2

/-- the matrix of a group element -/
@[expose] def gm (g : G2) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2 :=
  ((g : GL (Fin 2 ⊕ Fin 2) F2) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2)

lemma gm_mul (g h : G2) : gm (g * h) = gm g * gm h := rfl

lemma gm_one : gm (1 : G2) = 1 := rfl

lemma gm_inv_mul (g : G2) : gm g⁻¹ * gm g = 1 := by
  rw [← gm_mul, inv_mul_cancel, gm_one]

lemma gm_mul_inv (g : G2) : gm g * gm g⁻¹ = 1 := by
  rw [← gm_mul, mul_inv_cancel, gm_one]

lemma isSp_gm (g : G2) : IsSp (gm g) := isSp_of_mem g

/-- quadratic forms with polar form `om` -/
def IsQ (Q : V → F2) : Prop := ∀ x y, Q (x + y) = Q x + Q y + om x y

/-- number of zeros -/
def zc (Q : V → F2) : ℕ := (Finset.univ.filter fun x : V => Q x = 0).card

lemma zc_comp (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) (h1 : B * A = 1) (h2 : A * B = 1)
    (Q : V → F2) : zc (fun x => Q (A *ᵥ x)) = zc Q := by
  classical
  unfold zc
  apply Finset.card_bij' (fun x _ => A *ᵥ x) (fun y _ => B *ᵥ y)
  · intro x hx; simpa using hx
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]; exact hy
  · intro x _; rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  · intro y _; rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]

/-- the set of odd forms -/
abbrev Fset := {Q : V → F2 // IsQ Q ∧ zc Q = 6}

noncomputable instance : Fintype Fset := by classical exact Fintype.ofFinite _

lemma isQ_comp {A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2} (hA : IsSp A) {Q : V → F2}
    (hQ : IsQ Q) : IsQ (fun x => Q (A *ᵥ x)) := by
  intro x y
  simp only [Matrix.mulVec_add]
  rw [hQ, om_mulVec hA]


lemma zc_gm (g : G2) (Q : V → F2) : zc (fun x => Q (gm g⁻¹ *ᵥ x)) = zc Q :=
  zc_comp _ _ (gm_mul_inv g) (gm_inv_mul g) Q

lemma zc_gm' (g : G2) (Q : V → F2) : zc (fun x => Q (gm g *ᵥ x)) = zc Q :=
  zc_comp _ _ (gm_inv_mul g) (gm_mul_inv g) Q

/-- the permutation of the odd forms induced by `g` -/
@[expose] noncomputable def actEquiv (g : G2) : Equiv.Perm Fset where
  toFun Q := ⟨fun x => Q.1 (gm g⁻¹ *ᵥ x), isQ_comp (isSp_gm g⁻¹) Q.2.1, by rw [zc_gm]; exact Q.2.2⟩
  invFun Q := ⟨fun x => Q.1 (gm g *ᵥ x), isQ_comp (isSp_gm g) Q.2.1, by rw [zc_gm']; exact Q.2.2⟩
  left_inv Q := by
    apply Subtype.ext; funext x
    show Q.1 (gm g⁻¹ *ᵥ (gm g *ᵥ x)) = Q.1 x
    rw [Matrix.mulVec_mulVec, gm_inv_mul, Matrix.one_mulVec]
  right_inv Q := by
    apply Subtype.ext; funext x
    show Q.1 (gm g *ᵥ (gm g⁻¹ *ᵥ x)) = Q.1 x
    rw [Matrix.mulVec_mulVec, gm_mul_inv, Matrix.one_mulVec]

lemma actEquiv_apply (g : G2) (Q : Fset) (x : V) : (actEquiv g Q).1 x = Q.1 (gm g⁻¹ *ᵥ x) := rfl

/-- the action homomorphism -/
noncomputable def actHom : G2 →* Equiv.Perm Fset where
  toFun := actEquiv
  map_one' := by
    ext Q x
    rw [actEquiv_apply]
    show Q.1 (gm (1 : G2)⁻¹ *ᵥ x) = Q.1 x
    rw [inv_one, gm_one, Matrix.one_mulVec]
  map_mul' g h := by
    ext Q x
    rw [actEquiv_apply, Equiv.Perm.mul_apply, actEquiv_apply, actEquiv_apply, _root_.mul_inv_rev, gm_mul,
      Matrix.mulVec_mulVec]


/-- the odd form attached to `a` -/
def Qa (a : V) (x : V) : F2 := Q0 x + om a x

lemma isQ_Qa (a : V) : IsQ (Qa a) := by
  have : ∀ a x y : V, Qa a (x + y) = Qa a x + Qa a y + om x y := by decide
  exact this a

lemma Qa_inj : ∀ a b : V, (∀ x, Qa a x = Qa b x) → a = b := by
  decide

lemma zc_Qa : ∀ a : V, (zc (Qa a) = 6 ↔ Q0 a = 1) := by
  decide


lemma Q0_add : ∀ x y : V, Q0 (x + y) = Q0 x + Q0 y + om x y := by decide

lemma f2_dbl : ∀ z : F2, z + z = 0 := by decide

lemma exists_Qa (Q : V → F2) (hQ : IsQ Q) : ∃ a : V, ∀ x, Q x = Qa a x := by
  set D : V → F2 := fun x => Q x + Q0 x with hD
  have hadd : ∀ x y, D (x + y) = D x + D y := by
    intro x y
    simp only [hD, hQ x y, Q0_add]
    have := f2_dbl (om x y)
    linear_combination this
  have hD0 : D 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    have h2 : D 0 + D 0 = 0 := f2_dbl _
    linear_combination this + h2
  have hsmul : ∀ (c : F2) (v : V), D (c • v) = c * D v := by
    intro c v
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · simp [hD0]
    · simp
  let e : Fin 2 ⊕ Fin 2 → V := fun j => Pi.single j 1
  refine ⟨Sum.elim (fun i => D (e (Sum.inr i))) (fun i => D (e (Sum.inl i))), fun x => ?_⟩
  have hx : x = x (Sum.inl 0) • e (Sum.inl 0) + x (Sum.inl 1) • e (Sum.inl 1) +
      x (Sum.inr 0) • e (Sum.inr 0) + x (Sum.inr 1) • e (Sum.inr 1) := by
    ext j
    rcases j with i | i <;> fin_cases i <;> simp [e, Pi.single_apply]
  have hDx : D x = x (Sum.inl 0) * D (e (Sum.inl 0)) + x (Sum.inl 1) * D (e (Sum.inl 1)) +
      x (Sum.inr 0) * D (e (Sum.inr 0)) + x (Sum.inr 1) * D (e (Sum.inr 1)) := by
    conv_lhs => rw [hx]
    rw [hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul]
  have hQx : Q x = D x + Q0 x := by
    show Q x = (Q x + Q0 x) + Q0 x
    rw [add_assoc, f2_dbl, add_zero]
  rw [hQx, hDx, Qa, om_formula]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring


/-- the transvection `x ↦ x + x_{r0} e_{l0}` -/
def tM : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2 := 1 + Matrix.single (Sum.inl 0) (Sum.inr 0) 1

lemma tM_sq : tM * tM = 1 := by decide

lemma tM_sp : IsSp tM := by
  unfold IsSp; decide

/-- the transvection as a group element -/
@[expose] noncomputable def tG : G2 := spGL tM tM_sp

lemma tG_inv : (tG)⁻¹ = tG := spGL_inv tM_sp tM_sp tM_sq

lemma gm_tG : gm tG = tM := rfl

/-- the two odd forms swapped by `tG` -/
def a1 : V := Sum.elim ![0, 1] ![0, 1]
def a2 : V := Sum.elim ![1, 1] ![0, 1]
def evec : V := Pi.single (Sum.inl 0) 1

/-- the action of `tG` on indices -/
def tau (a : V) : V := if a (Sum.inr 0) = 1 then a else a + evec

lemma tau_spec : ∀ a : V, Q0 a = 1 → ∀ x : V, Qa a (tM *ᵥ x) = Qa (tau a) x := by
  decide

lemma tau_cases : ∀ a : V, Q0 a = 1 → (a = a1 ∨ a = a2 ∨ tau a = a) := by
  decide

lemma tau_a1 : tau a1 = a2 := by decide
lemma tau_a2 : tau a2 = a1 := by decide
lemma a1_ne : a1 ≠ a2 := by decide
lemma Q0_a1 : Q0 a1 = 1 := by decide
lemma Q0_a2 : Q0 a2 = 1 := by decide


/-- the two forms -/
def Qf1 : Fset := ⟨Qa a1, isQ_Qa _, (zc_Qa a1).2 Q0_a1⟩
def Qf2 : Fset := ⟨Qa a2, isQ_Qa _, (zc_Qa a2).2 Q0_a2⟩

lemma Qf_ne : Qf1 ≠ Qf2 := by
  intro h
  exact a1_ne (Qa_inj _ _ (fun x => congrFun (congrArg Subtype.val h) x))

lemma Q0_of_Fset (Q : Fset) {a : V} (ha : ∀ x, Q.1 x = Qa a x) : Q0 a = 1 := by
  have h1 : Q.1 = Qa a := funext ha
  have := Q.2.2
  rw [h1] at this
  exact (zc_Qa a).1 this

lemma actEquiv_tG : actEquiv tG = Equiv.swap Qf1 Qf2 := by
  ext Q : 1
  obtain ⟨a, ha⟩ := exists_Qa Q.1 Q.2.1
  have hQ0 := Q0_of_Fset Q ha
  have hact : ∀ x, (actEquiv tG Q).1 x = Qa (tau a) x := by
    intro x
    rw [actEquiv_apply, tG_inv, gm_tG, ha, tau_spec a hQ0]
  have hQ : Q.1 = Qa a := funext ha
  have e1 : Q = Qf1 ↔ a = a1 := by
    constructor
    · intro h
      exact Qa_inj _ _ (fun x => by rw [← ha, h]; rfl)
    · rintro rfl; exact Subtype.ext hQ
  have e2 : Q = Qf2 ↔ a = a2 := by
    constructor
    · intro h
      exact Qa_inj _ _ (fun x => by rw [← ha, h]; rfl)
    · rintro rfl; exact Subtype.ext hQ
  rw [Equiv.swap_apply_def]
  rcases tau_cases a hQ0 with h | h | h
  · subst h
    rw [if_pos (e1.2 rfl)]
    apply Subtype.ext; funext x
    rw [hact, tau_a1]; rfl
  · subst h
    have : ¬ Q = Qf1 := fun h' => a1_ne ((e1.1 h').symm)
    rw [if_neg this, if_pos (e2.2 rfl)]
    apply Subtype.ext; funext x
    rw [hact, tau_a2]; rfl
  · by_cases h1 : a = a1
    · subst h1; rw [tau_a1] at h; exact absurd h.symm a1_ne
    · by_cases h2 : a = a2
      · subst h2; rw [tau_a2] at h; exact absurd h a1_ne
      · rw [if_neg (fun h' => h1 (e1.1 h')), if_neg (fun h' => h2 (e2.1 h'))]
        apply Subtype.ext; funext x
        rw [hact, h, ha]

/-- the sign character -/
noncomputable def psi : G2 →* ℤˣ := Equiv.Perm.sign.comp actHom

lemma psi_tG : psi tG = -1 := by
  show Equiv.Perm.sign (actHom tG) = -1
  show Equiv.Perm.sign (actEquiv tG) = -1
  rw [actEquiv_tG]
  exact Equiv.Perm.sign_swap Qf_ne


lemma scalar_trivial {g : G2}
    (hg : (g : GL (Fin 2 ⊕ Fin 2) F2) ∈ StatedScalars (Fin 2 ⊕ Fin 2) F2) : g = 1 := by
  obtain ⟨u, hu⟩ := hg
  have hu1 : u = 1 := by clear hu; revert u; decide
  subst hu1
  apply Subtype.ext
  rw [← hu]; simp

def tM2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2 := 1 + Matrix.single (Sum.inr 0) (Sum.inl 0) 1

lemma tM2_sp : IsSp tM2 := by
  unfold IsSp; decide

lemma tM2_sq : tM2 * tM2 = 1 := by decide

@[expose] noncomputable def tG2 : G2 := spGL tM2 tM2_sp

lemma tG_tG2_ne : tG * tG2 ≠ tG2 * tG := by
  intro h
  have := congrArg gm h
  rw [gm_mul, gm_mul] at this
  have h2 : tM * tM2 = tM2 * tM := this
  revert h2; decide

theorem not_simple_zmod2 : ¬ IsSimpleGroup (StatedProj (StatedSp 2 F2)) := by
  intro hs
  have hker : (StatedScalars (Fin 2 ⊕ Fin 2) F2).subgroupOf (StatedSp 2 F2) ≤ psi.ker := by
    intro x hx
    rw [MonoidHom.mem_ker, scalar_trivial (Subgroup.mem_subgroupOf.1 hx), map_one]
  let pb : StatedProj (StatedSp 2 F2) →* ℤˣ := QuotientGroup.lift _ psi hker
  have hpb : ∀ g : G2, pb (QuotientGroup.mk g) = psi g := fun g => rfl
  rcases hs.eq_bot_or_eq_top_of_normal pb.ker with h | h
  · -- injective, hence commutative
    have hinj : Function.Injective pb := (MonoidHom.ker_eq_bot_iff pb).1 h
    have hcomm : (QuotientGroup.mk tG : StatedProj (StatedSp 2 F2)) * QuotientGroup.mk tG2 =
        QuotientGroup.mk tG2 * QuotientGroup.mk tG := by
      apply hinj
      rw [map_mul, map_mul, mul_comm]
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at hcomm
    have hz := scalar_trivial (Subgroup.mem_subgroupOf.1 hcomm)
    apply tG_tG2_ne
    have : (tG * tG2)⁻¹ * (tG2 * tG) = 1 := hz
    exact inv_mul_eq_one.1 this
  · have : pb (QuotientGroup.mk tG) = 1 := by
      have : (QuotientGroup.mk tG : StatedProj (StatedSp 2 F2)) ∈ pb.ker := by rw [h]; trivial
      exact this
    rw [hpb, psi_tG] at this
    exact absurd this (by decide)

end CFSG.LeanEval.Ore.PSpFour

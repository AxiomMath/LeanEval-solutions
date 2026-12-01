module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.QS.TwQ
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.QS.E67
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.QS.TransferF
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.TwE.Bridge
public import CFSG.LieType.Steinberg.CentralExt.GriessTwistedE6
public import CFSG.LieType.Steinberg.CentralExt.TwistedE6Coprime
public import CFSG.LieType.Steinberg.CentralExt.TwistedE6Center
public import CFSG.LieType.Steinberg.CentralExt.TwistedE6PosLift

/-!
# Node `lf-QS-twE6`: the context `TwQCtx` for `²E6sc = fixedGroup K θ`
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.QS

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.Isogeny
  CFSG.LieType.Steinberg.CentralExt.TwistedE6Closed CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.CentralExt CFSG.LieType.Steinberg.CentralExt.MinusculeClosed
  CFSG.LieType.Steinberg.CentralExt.AdjointClosed
  CFSG.LieType.Steinberg.Minuscule.MinData.Valid

namespace TwE6

variable {K : Type} [Field K] [Finite K] (θ : K →+* K)

/-- Root `SL₂` for an orbit of size two. -/
@[expose] def swapHom (hθ : ∀ c, θ (θ c) = c) (F : Subfield K) {a b : Fin (Tag.rank .E6)}
    (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5)) :
    Matrix.SpecialLinearGroup (Fin 2) F →* fixedGroup K θ :=
  (slOrbitHom θ hθ hab).comp (Matrix.SpecialLinearGroup.map F.subtype)

/-- Root `SL₂` for a fixed node. -/
@[expose] def fixHom (F : Subfield K) (hF : F ≤ fixedSubfield θ) {a : Fin (Tag.rank .E6)}
    (ha : rhoPerm a = a) : Matrix.SpecialLinearGroup (Fin 2) F →* fixedGroup K θ :=
  ((slFixedNodeE θ a).comp (Matrix.SpecialLinearGroup.map (Subfield.inclusion hF))).codRestrict
    (fixedGroup K θ) fun M => by
      rw [mem_fixedGroup]
      exact DFunLike.congr_fun (sigma_comp_slFixedNodeE θ ha) _

theorem swapHom_upper (hθ : ∀ c, θ (θ c) = c) (F : Subfield K) {a b : Fin (Tag.rank .E6)}
    (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5)) (c : F) :
    (swapHom θ hθ F hab (sl2Upper c) : e6Data_valid.minGroup K) =
      e6Data_valid.xm K (Pi.single a 1) c * e6Data_valid.xm K (Pi.single b 1) (θ c) := by
  have e : Matrix.SpecialLinearGroup.map F.subtype (sl2Upper c) = MinData.Valid.slUpper K (c : K) :=
    Subtype.ext (by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [coe_sl2Upper, slUpper_val])
  change (slOrbitHom θ hθ hab (Matrix.SpecialLinearGroup.map F.subtype (sl2Upper c)) :
    e6Data_valid.minGroup K) = _
  rw [e, slOrbitHom_upper]

theorem swapHom_lower (hθ : ∀ c, θ (θ c) = c) (F : Subfield K) {a b : Fin (Tag.rank .E6)}
    (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5)) (c : F) :
    (swapHom θ hθ F hab (sl2Lower c) : e6Data_valid.minGroup K) =
      e6Data_valid.xm K (-Pi.single a 1) c * e6Data_valid.xm K (-Pi.single b 1) (θ c) := by
  have e : Matrix.SpecialLinearGroup.map F.subtype (sl2Lower c) = MinData.Valid.slLower K (c : K) :=
    Subtype.ext (by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [coe_sl2Lower, slLower_val])
  change (slOrbitHom θ hθ hab (Matrix.SpecialLinearGroup.map F.subtype (sl2Lower c)) :
    e6Data_valid.minGroup K) = _
  rw [e, slOrbitHom_slLower]

theorem fixHom_upper (F : Subfield K) (hF : F ≤ fixedSubfield θ) {a : Fin (Tag.rank .E6)}
    (ha : rhoPerm a = a) (c : F) :
    (fixHom θ F hF ha (sl2Upper c) : e6Data_valid.minGroup K) =
      e6Data_valid.xm K (Pi.single a 1) c := by
  have e : Matrix.SpecialLinearGroup.map (Subfield.inclusion hF) (sl2Upper c) =
      sl2Upper (Subfield.inclusion hF c) :=
    Subtype.ext (by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [coe_sl2Upper])
  change slFixedNodeE θ a (Matrix.SpecialLinearGroup.map (Subfield.inclusion hF)
    (sl2Upper c)) = _
  rw [e, slFixedNodeE_upper]
  rfl

theorem fixHom_lower (F : Subfield K) (hF : F ≤ fixedSubfield θ) {a : Fin (Tag.rank .E6)}
    (ha : rhoPerm a = a) (c : F) :
    (fixHom θ F hF ha (sl2Lower c) : e6Data_valid.minGroup K) =
      e6Data_valid.xm K (-Pi.single a 1) c := by
  have e : Matrix.SpecialLinearGroup.map (Subfield.inclusion hF) (sl2Lower c) =
      sl2Lower (Subfield.inclusion hF c) :=
    Subtype.ext (by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [coe_sl2Lower])
  change slFixedNodeE θ a (Matrix.SpecialLinearGroup.map (Subfield.inclusion hF)
    (sl2Lower c)) = _
  rw [e, slFixedNodeE_lower]
  rfl

variable (σ : K ≃+* K)

theorem orbitField_le_fixed (a : Fin TwistTag.E6.foldedTag.rank)
    (h : (TwistTag.E6.orbit a).card = 1) :
    orbitField TwistTag.E6 K θ a ≤ fixedSubfield θ := by
  intro c hc
  have := (mem_orbitField (t := TwistTag.E6) (σ := θ) (a := a)).1 hc
  rw [h, pow_one] at this
  exact this

theorem card_orbit_two : (TwistTag.E6.orbit (⟨2, by decide⟩ : Fin TwistTag.E6.foldedTag.rank)).card
    = 1 := by
  decide

theorem card_orbit_three : (TwistTag.E6.orbit (⟨3, by decide⟩ : Fin
    TwistTag.E6.foldedTag.rank)).card = 1 := by
  decide

/-- The root `SL₂` for the relative root `a`. -/
@[expose] def rootHom (hθ : ∀ c, θ (θ c) = c) (a : Fin TwistTag.E6.foldedTag.rank) :
    Matrix.SpecialLinearGroup (Fin 2) (orbitField TwistTag.E6 K θ a) →* fixedGroup K θ :=
  match a with
  | ⟨0, _⟩ => swapHom θ hθ _ (Or.inr ⟨rfl, rfl⟩)
  | ⟨1, _⟩ => swapHom θ hθ _ (Or.inl ⟨rfl, rfl⟩)
  | ⟨2, h⟩ => fixHom θ _ (orbitField_le_fixed θ ⟨2, h⟩ card_orbit_two) (a := nd 3) rfl
  | ⟨3, h⟩ => fixHom θ _ (orbitField_le_fixed θ ⟨3, h⟩ card_orbit_three) (a := nd 1) rfl

variable {p f : ℕ}

theorem theta_inv (hK : Nat.card K = (p ^ f) ^ 2) (hσ : ∀ c, σ c = c ^ (p ^ f)) :
    ∀ c, σ.toRingHom (σ.toRingHom c) = c :=
  theta_theta_of_card hK (fun c => hσ c)

theorem card_ge4 (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 2) : 4 ≤ Nat.card K := by
  rw [hK]
  have h2 : 2 ≤ p ^ f := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  nlinarith

/-- The covering map `²E6sc → TwC`. -/
@[expose] def iota (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 2)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) :
    fixedGroup K σ.toRingHom →* NikolovSegal.Quasisimple.LargeField.TwE.TwC TwistTag.E6 K σ :=
  (MulEquiv.subgroupCongr (finite_fixed_root_group_perfect TwistTag.E6 hp hf K
    hK σ.toRingHom hσ).2.2.1).toMonoidHom.comp
    (CFSG.LieType.Simplicity.twistedIsogeny σ.toRingHom (theta_inv σ hK hσ) (card_ge4 hp hf hK))

theorem coe_iota (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 2)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) (g : fixedGroup K σ.toRingHom) :
    ((iota σ hp hf hK hσ g : NikolovSegal.Quasisimple.LargeField.TwE.TwC TwistTag.E6 K σ) :
      ModGL TwistTag.E6.tag K) = e6IsogenyFixed σ.toRingHom g := rfl

/-- The relative simple root elements of `²E6sc`. -/
@[expose] def qE (hθ : ∀ c, θ (θ c) = c) (sg : Bool) (a : Fin TwistTag.E6.foldedTag.rank)
    (c : orbitField TwistTag.E6 K θ a) : fixedGroup K θ :=
  rootHom θ hθ a (if sg then sl2Lower c else sl2Upper c)

theorem iota_q (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 2)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) (sg : Bool) (a : Fin TwistTag.E6.foldedTag.rank)
    (c : orbitField TwistTag.E6 K σ.toRingHom a) :
    iota σ hp hf hK hσ (qE σ.toRingHom (theta_inv σ hK hσ) sg a c) =
      NikolovSegal.Quasisimple.LargeField.TwE.twRoot TwistTag.E6 K σ sg a c := by
  apply Subtype.ext
  rw [coe_iota]
  fin_cases a <;> cases sg
  · simp only [qE, rootHom, Bool.false_eq_true, if_false]
    rw [e6IsogenyFixed_apply]
    have h1 := swapHom_upper σ.toRingHom (theta_inv σ hK hσ)
      (orbitField TwistTag.E6 K σ.toRingHom ⟨0, by decide⟩) (a := nd 0) (b := nd 5)
      (Or.inr ⟨rfl, rfl⟩) c
    rw [h1, map_mul]
    change Subtype.val (e6Isogeny K (e6Data_valid.xm K (Pi.single (nd 0 (by decide)) 1) c) *
      e6Isogeny K (e6Data_valid.xm K (Pi.single (nd 5 (by decide)) 1) (σ.toRingHom c))) = _
    rw [e6Isogeny_xm_single, e6Isogeny_xm_single, eltElement_simpleRoot_E6,
      eltElement_simpleRoot_E6]
    change _ = Subtype.val (orbitX TwistTag.E6 K σ.toRingHom ⟨0, by decide⟩ c)
    rw [coe_orbitX]
    have hc : (TwistTag.E6.orbit (⟨0, by decide⟩ : Fin TwistTag.E6.foldedTag.rank)).card = 2 := by
      decide
    have e0 : TwistTag.E6.orbitMin (⟨0, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) =
        nd 0 (by decide) := Fin.ext (by decide)
    rw [hc, e0]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_zero, List.singleton_append, pow_one]
    rfl
  · simp only [qE, rootHom, if_true]
    rw [e6IsogenyFixed_apply]
    have h1 := swapHom_lower σ.toRingHom (theta_inv σ hK hσ)
      (orbitField TwistTag.E6 K σ.toRingHom ⟨0, by decide⟩) (a := nd 0) (b := nd 5)
      (Or.inr ⟨rfl, rfl⟩) c
    rw [h1, map_mul]
    change Subtype.val (e6Isogeny K (e6Data_valid.xm K (-Pi.single (nd 0 (by decide)) 1) c) *
      e6Isogeny K (e6Data_valid.xm K (-Pi.single (nd 5 (by decide)) 1) (σ.toRingHom c))) = _
    rw [e6Isogeny_xm_neg_single, e6Isogeny_xm_neg_single, eltElement_neg_simpleRoot_E6,
      eltElement_neg_simpleRoot_E6]
    change _ = Subtype.val (orbitY TwistTag.E6 K σ.toRingHom ⟨0, by decide⟩ c)
    rw [coe_orbitY]
    have hc : (TwistTag.E6.orbit (⟨0, by decide⟩ : Fin TwistTag.E6.foldedTag.rank)).card = 2 := by
      decide
    have e0 : TwistTag.E6.orbitMin (⟨0, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) =
        nd 0 (by decide) := Fin.ext (by decide)
    rw [hc, e0]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_zero, List.singleton_append, pow_one]
    rfl
  · simp only [qE, rootHom, Bool.false_eq_true, if_false]
    rw [e6IsogenyFixed_apply]
    have h1 := swapHom_upper σ.toRingHom (theta_inv σ hK hσ)
      (orbitField TwistTag.E6 K σ.toRingHom ⟨1, by decide⟩) (a := nd 2) (b := nd 4)
      (Or.inl ⟨rfl, rfl⟩) c
    rw [h1, map_mul]
    change Subtype.val (e6Isogeny K (e6Data_valid.xm K (Pi.single (nd 2 (by decide)) 1) c) *
      e6Isogeny K (e6Data_valid.xm K (Pi.single (nd 4 (by decide)) 1) (σ.toRingHom c))) = _
    rw [e6Isogeny_xm_single, e6Isogeny_xm_single, eltElement_simpleRoot_E6,
      eltElement_simpleRoot_E6]
    change _ = Subtype.val (orbitX TwistTag.E6 K σ.toRingHom ⟨1, by decide⟩ c)
    rw [coe_orbitX]
    have hc : (TwistTag.E6.orbit (⟨1, by decide⟩ : Fin TwistTag.E6.foldedTag.rank)).card = 2 := by
      decide
    have e0 : TwistTag.E6.orbitMin (⟨1, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) =
        nd 2 (by decide) := Fin.ext (by decide)
    rw [hc, e0]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_zero, List.singleton_append, pow_one]
    rfl
  · simp only [qE, rootHom, if_true]
    rw [e6IsogenyFixed_apply]
    have h1 := swapHom_lower σ.toRingHom (theta_inv σ hK hσ)
      (orbitField TwistTag.E6 K σ.toRingHom ⟨1, by decide⟩) (a := nd 2) (b := nd 4)
      (Or.inl ⟨rfl, rfl⟩) c
    rw [h1, map_mul]
    change Subtype.val (e6Isogeny K (e6Data_valid.xm K (-Pi.single (nd 2 (by decide)) 1) c) *
      e6Isogeny K (e6Data_valid.xm K (-Pi.single (nd 4 (by decide)) 1) (σ.toRingHom c))) = _
    rw [e6Isogeny_xm_neg_single, e6Isogeny_xm_neg_single, eltElement_neg_simpleRoot_E6,
      eltElement_neg_simpleRoot_E6]
    change _ = Subtype.val (orbitY TwistTag.E6 K σ.toRingHom ⟨1, by decide⟩ c)
    rw [coe_orbitY]
    have hc : (TwistTag.E6.orbit (⟨1, by decide⟩ : Fin TwistTag.E6.foldedTag.rank)).card = 2 := by
      decide
    have e0 : TwistTag.E6.orbitMin (⟨1, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) =
        nd 2 (by decide) := Fin.ext (by decide)
    rw [hc, e0]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_zero, List.singleton_append, pow_one]
    rfl
  · simp only [qE, rootHom, Bool.false_eq_true, if_false]
    rw [e6IsogenyFixed_apply]
    have h1 := fixHom_upper σ.toRingHom _ (orbitField_le_fixed _ ⟨2, by decide⟩ card_orbit_two) (a
        := nd 3 (by decide)) rfl c
    rw [h1]
    change Subtype.val (e6Isogeny K (e6Data_valid.xm K (Pi.single (nd 3 (by decide)) 1) c)) = _
    rw [e6Isogeny_xm_single, eltElement_simpleRoot_E6]
    change _ = Subtype.val (orbitX TwistTag.E6 K σ.toRingHom ⟨2, by decide⟩ c)
    rw [coe_orbitX]
    have hc : (TwistTag.E6.orbit (⟨2, by decide⟩ : Fin TwistTag.E6.foldedTag.rank)).card = 1 := by
      decide
    have e0 : TwistTag.E6.orbitMin (⟨2, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) =
        nd 3 (by decide) := Fin.ext (by decide)
    rw [hc, e0]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_zero, List.singleton_append, pow_one]
    rfl
  · simp only [qE, rootHom, if_true]
    rw [e6IsogenyFixed_apply]
    have h1 := fixHom_lower σ.toRingHom _ (orbitField_le_fixed _ ⟨2, by decide⟩ card_orbit_two) (a
        := nd 3 (by decide)) rfl c
    rw [h1]
    change Subtype.val (e6Isogeny K (e6Data_valid.xm K (-Pi.single (nd 3 (by decide)) 1) c)) = _
    rw [e6Isogeny_xm_neg_single, eltElement_neg_simpleRoot_E6]
    change _ = Subtype.val (orbitY TwistTag.E6 K σ.toRingHom ⟨2, by decide⟩ c)
    rw [coe_orbitY]
    have hc : (TwistTag.E6.orbit (⟨2, by decide⟩ : Fin TwistTag.E6.foldedTag.rank)).card = 1 := by
      decide
    have e0 : TwistTag.E6.orbitMin (⟨2, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) =
        nd 3 (by decide) := Fin.ext (by decide)
    rw [hc, e0]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_zero, List.singleton_append, pow_one]
    rfl
  · simp only [qE, rootHom, Bool.false_eq_true, if_false]
    rw [e6IsogenyFixed_apply]
    have h1 := fixHom_upper σ.toRingHom _ (orbitField_le_fixed _ ⟨3, by decide⟩ card_orbit_three) (a
        := nd 1 (by decide)) rfl c
    rw [h1]
    change Subtype.val (e6Isogeny K (e6Data_valid.xm K (Pi.single (nd 1 (by decide)) 1) c)) = _
    rw [e6Isogeny_xm_single, eltElement_simpleRoot_E6]
    change _ = Subtype.val (orbitX TwistTag.E6 K σ.toRingHom ⟨3, by decide⟩ c)
    rw [coe_orbitX]
    have hc : (TwistTag.E6.orbit (⟨3, by decide⟩ : Fin TwistTag.E6.foldedTag.rank)).card = 1 := by
      decide
    have e0 : TwistTag.E6.orbitMin (⟨3, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) =
        nd 1 (by decide) := Fin.ext (by decide)
    rw [hc, e0]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_zero, List.singleton_append, pow_one]
    rfl
  · simp only [qE, rootHom, if_true]
    rw [e6IsogenyFixed_apply]
    have h1 := fixHom_lower σ.toRingHom _ (orbitField_le_fixed _ ⟨3, by decide⟩ card_orbit_three) (a
        := nd 1 (by decide)) rfl c
    rw [h1]
    change Subtype.val (e6Isogeny K (e6Data_valid.xm K (-Pi.single (nd 1 (by decide)) 1) c)) = _
    rw [e6Isogeny_xm_neg_single, eltElement_neg_simpleRoot_E6]
    change _ = Subtype.val (orbitY TwistTag.E6 K σ.toRingHom ⟨3, by decide⟩ c)
    rw [coe_orbitY]
    have hc : (TwistTag.E6.orbit (⟨3, by decide⟩ : Fin TwistTag.E6.foldedTag.rank)).card = 1 := by
      decide
    have e0 : TwistTag.E6.orbitMin (⟨3, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) =
        nd 1 (by decide) := Fin.ext (by decide)
    rw [hc, e0]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_zero, List.singleton_append, pow_one]
    rfl

theorem sl2U_add {F : Type} [Field F] (s c : F) : sl2Upper (s + c) = sl2Upper s * sl2Upper c :=
  Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [coe_sl2Upper]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)

theorem sl2L_add {F : Type} [Field F] (s c : F) : sl2Lower (s + c) = sl2Lower s * sl2Lower c :=
  Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [coe_sl2Lower]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)

theorem sl2U_zero {F : Type} [Field F] : sl2Upper (0 : F) = 1 :=
  Subtype.ext (by
    simp only [coe_sl2Upper]
    ext i j
    fin_cases i <;> fin_cases j <;> simp)

theorem sl2L_zero {F : Type} [Field F] : sl2Lower (0 : F) = 1 :=
  Subtype.ext (by
    simp only [coe_sl2Lower]
    ext i j
    fin_cases i <;> fin_cases j <;> simp)

theorem qE_add (hθ : ∀ c, θ (θ c) = c) (sg : Bool) (a : Fin TwistTag.E6.foldedTag.rank)
    (s c : orbitField TwistTag.E6 K θ a) :
    qE θ hθ sg a (s + c) = qE θ hθ sg a s * qE θ hθ sg a c := by
  unfold qE
  cases sg
  · simp only [Bool.false_eq_true, if_false]; rw [sl2U_add, map_mul]
  · simp only [if_true]; rw [sl2L_add, map_mul]

theorem qE_zero (hθ : ∀ c, θ (θ c) = c) (sg : Bool) (a : Fin TwistTag.E6.foldedTag.rank) :
    qE θ hθ sg a 0 = 1 := by
  unfold qE
  cases sg
  · simp only [Bool.false_eq_true, if_false]; rw [sl2U_zero, map_one]
  · simp only [if_true]; rw [sl2L_zero, map_one]

theorem ringChar_eq (hp : p.Prime) (hK : Nat.card K = (p ^ f) ^ 2) : ringChar K = p := by
  haveI := ringChar.charP K
  letI := Fintype.ofFinite K
  obtain ⟨n, hpr, hn⟩ := FiniteField.card K (ringChar K)
  rw [Nat.card_eq_fintype_card] at hK
  have h1 : ringChar K ∣ p ^ (f * 2) := by
    rw [pow_mul, ← hK, hn]
    exact dvd_pow_self _ n.ne_zero
  exact (Nat.prime_dvd_prime_iff_eq hpr hp).1 (hpr.dvd_of_dvd_pow h1)

theorem ker_iota (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 2)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) :
    (iota σ hp hf hK hσ).ker = Subgroup.center (fixedGroup K σ.toRingHom) := by
  rw [← ker_twistedIsogeny_eq_center (theta_inv σ hK hσ) (card_ge4 hp hf hK)]
  ext g
  simp only [MonoidHom.mem_ker, iota, MonoidHom.comp_apply]
  exact map_eq_one_iff _ (MulEquiv.injective _)

theorem iota_surj (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 2)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) : Function.Surjective (iota σ hp hf hK hσ) := by
  intro y
  obtain ⟨x, hx⟩ := CFSG.LieType.Simplicity.twistedIsogeny_surjective σ.toRingHom
    (theta_inv σ hK hσ) (card_ge4 hp hf hK)
    ((MulEquiv.subgroupCongr (finite_fixed_root_group_perfect TwistTag.E6 hp hf K
      hK σ.toRingHom hσ).2.2.1).symm y)
  exact ⟨x, by simp only [iota, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hx,
    MulEquiv.apply_symm_apply]⟩

theorem perf_Q (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 2)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) : commutator (fixedGroup K σ.toRingHom) = ⊤ := by
  have : Group.IsPerfect (fixedGroup K σ.toRingHom) :=
    fixedGroup_isPerfect_of_four_le_card σ.toRingHom (theta_inv σ hK hσ) (card_ge4 hp hf hK)
  exact Group.IsPerfect.commutator_eq_top

theorem closed_Q (hq5 : 5 ≤ p ^ f) (hK : Nat.card K = (p ^ f) ^ 2)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) : CentrallyClosedF.{0} (fixedGroup K σ.toRingHom) :=
  fun {E} _ _ π hπ hc => twistedE6_exists_section_of_central σ.toRingHom hq5 hK hσ hπ hc

theorem zp_Q (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 2)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) :
    ∀ z ∈ (iota σ hp hf hK hσ).ker, z ^ ringChar K = 1 → z = 1 := by
  intro z hz hzp
  rw [ker_iota] at hz
  rw [ringChar_eq hp hK] at hzp
  have hcard := (card_center_fixedGroup (θ := σ.toRingHom) hK hσ).1
  have hcop : Nat.Coprime p (Nat.card (Subgroup.center (fixedGroup K σ.toRingHom))) := by
    rw [hcard]
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_
    have h1 : p ∣ p ^ f + 1 := h.trans (Nat.gcd_dvd_right _ _)
    have h2 : p ∣ p ^ f := dvd_pow_self p (by omega)
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h2).1 h1))
  let z' : Subgroup.center (fixedGroup K σ.toRingHom) := ⟨z, hz⟩
  have h1 : z' ^ Nat.card (Subgroup.center (fixedGroup K σ.toRingHom)) = 1 := pow_card_eq_one'
  have h2 : z' ^ p = 1 := Subtype.ext (by exact hzp)
  have : z' ^ Nat.gcd p (Nat.card (Subgroup.center (fixedGroup K σ.toRingHom))) = 1 :=
    pow_gcd_eq_one.2 ⟨h2, h1⟩
  rw [hcop, pow_one] at this
  exact congrArg Subtype.val this

/-- The word `x(u) y(-u⁻¹) x(u-1) y(1) x(-1)` (= `diag(u, u⁻¹)`) in `SL₂(F)`. -/
@[expose] def patSL {F : Type} [Field F] (u : F) (u' : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  sl2Upper u * sl2Lower (-u') * sl2Upper (u - 1) * sl2Lower 1 * sl2Upper (-1)

theorem map_sl2Upper (F : Subfield K) (c : F) :
    Matrix.SpecialLinearGroup.map F.subtype (sl2Upper c) = MinData.Valid.slUpper K (c : K) :=
  Subtype.ext (by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [coe_sl2Upper, MinData.Valid.slUpper_val])

theorem map_sl2Lower (F : Subfield K) (c : F) :
    Matrix.SpecialLinearGroup.map F.subtype (sl2Lower c) = MinData.Valid.slLower K (c : K) :=
  Subtype.ext (by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [coe_sl2Lower, MinData.Valid.slLower_val])

theorem slRank_pat (a : Fin (Tag.rank .E6)) (F : Subfield K) (u : Fˣ) :
    ((slRankOne K a (Matrix.SpecialLinearGroup.map F.subtype (patSL (u : F) ((u⁻¹ : Fˣ) : F))) :
      rankOne (e6Data_valid.rootGroup K) a) : e6Data_valid.minGroup K) =
      e6Data_valid.hm K a (Units.map F.subtype.toMonoidHom u) := by
  rw [hm_expand e6Data_valid K a]
  simp only [patSL, map_mul, Subgroup.coe_mul, map_sl2Upper, map_sl2Lower, slRankOne_upper,
    slRankOne_slLower]
  simp [mul_assoc]

theorem swap_pat (hθ : ∀ c, θ (θ c) = c) (F : Subfield K) {a b : Fin (Tag.rank .E6)}
    (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5)) (u : Fˣ) :
    (swapHom θ hθ F hab (patSL (u : F) ((u⁻¹ : Fˣ) : F)) : e6Data_valid.minGroup K) =
      e6Data_valid.hm K a (Units.map F.subtype.toMonoidHom u) *
        e6Data_valid.hm K b (Units.map θ.toMonoidHom (Units.map F.subtype.toMonoidHom u)) := by
  change (phiOrbit θ hab (slRankOne K a (Matrix.SpecialLinearGroup.map F.subtype
    (patSL (u : F) ((u⁻¹ : Fˣ) : F)))) : e6Data_valid.minGroup K) = _
  rw [phiOrbit_apply, slRank_pat, sigma_hm, rhoPerm_of_orbit hab]
  rfl

theorem fix_pat (F : Subfield K) (hF : F ≤ fixedSubfield θ) {a : Fin (Tag.rank .E6)}
    (ha : rhoPerm a = a) (u : Fˣ) :
    (fixHom θ F hF ha (patSL (u : F) ((u⁻¹ : Fˣ) : F)) : e6Data_valid.minGroup K) =
      e6Data_valid.hm K a (Units.map F.subtype.toMonoidHom u) := by
  rw [hm_expand e6Data_valid K a]
  simp only [patSL, map_mul, Subgroup.coe_mul, fixHom_upper, fixHom_lower]
  simp [mul_assoc]

/-- The torus word at the relative root `a`. -/
@[expose] def patQ (hθ : ∀ c, θ (θ c) = c) (a : Fin TwistTag.E6.foldedTag.rank)
    (u : (orbitField TwistTag.E6 K θ a)ˣ) : fixedGroup K θ :=
  qE θ hθ false a u * qE θ hθ true a (-((u⁻¹ : (orbitField TwistTag.E6 K θ a)ˣ) :
    orbitField TwistTag.E6 K θ a)) * qE θ hθ false a ((u : orbitField TwistTag.E6 K θ a) - 1) *
    qE θ hθ true a 1 * qE θ hθ false a (-1)

theorem patQ_eq (hθ : ∀ c, θ (θ c) = c) (a : Fin TwistTag.E6.foldedTag.rank)
    (u : (orbitField TwistTag.E6 K θ a)ˣ) :
    patQ θ hθ a u = rootHom θ hθ a (patSL (u : orbitField TwistTag.E6 K θ a)
      ((u⁻¹ : (orbitField TwistTag.E6 K θ a)ˣ) : orbitField TwistTag.E6 K θ a)) := by
  simp only [patQ, patSL, qE, map_mul]
  simp

/-- The value of the torus word in the minuscule group. -/
@[expose] def Hpat (a : Fin TwistTag.E6.foldedTag.rank)
    (u : (orbitField TwistTag.E6 K θ a)ˣ) : e6Data_valid.minGroup K :=
  match a, u with
  | ⟨0, _⟩, u => e6Data_valid.hm K (nd 0 (by decide)) (Units.map (Subfield.subtype _).toMonoidHom u)
      *
      e6Data_valid.hm K (nd 5 (by decide))
        (Units.map θ.toMonoidHom (Units.map (Subfield.subtype _).toMonoidHom u))
  | ⟨1, _⟩, u => e6Data_valid.hm K (nd 2 (by decide)) (Units.map (Subfield.subtype _).toMonoidHom u)
      *
      e6Data_valid.hm K (nd 4 (by decide))
        (Units.map θ.toMonoidHom (Units.map (Subfield.subtype _).toMonoidHom u))
  | ⟨2, _⟩, u => e6Data_valid.hm K (nd 3 (by decide)) (Units.map (Subfield.subtype _).toMonoidHom u)
  | ⟨3, _⟩, u => e6Data_valid.hm K (nd 1 (by decide)) (Units.map (Subfield.subtype _).toMonoidHom u)

theorem coe_patQ (hθ : ∀ c, θ (θ c) = c) (a : Fin TwistTag.E6.foldedTag.rank)
    (u : (orbitField TwistTag.E6 K θ a)ˣ) :
    (patQ θ hθ a u : e6Data_valid.minGroup K) = Hpat θ a u := by
  rw [patQ_eq]
  match a, u with
  | ⟨0, _⟩, u => exact swap_pat θ hθ _ (Or.inr ⟨rfl, rfl⟩) u
  | ⟨1, _⟩, u => exact swap_pat θ hθ _ (Or.inl ⟨rfl, rfl⟩) u
  | ⟨2, h⟩, u => exact fix_pat θ _ (orbitField_le_fixed θ ⟨2, h⟩ card_orbit_two) (a := nd 3) rfl u
  | ⟨3, h⟩, u => exact fix_pat θ _ (orbitField_le_fixed θ ⟨3, h⟩ card_orbit_three) (a := nd 1) rfl u

theorem mem_orbit_two (hθ : ∀ c, θ (θ c) = c) (a : Fin TwistTag.E6.foldedTag.rank)
    (h : (TwistTag.E6.orbit a).card = 2) (c : K) : c ∈ orbitField TwistTag.E6 K θ a := by
  refine mem_orbitField.2 ?_
  rw [h, pow_two]
  exact hθ c

theorem mem_orbit_one (a : Fin TwistTag.E6.foldedTag.rank)
    (h : (TwistTag.E6.orbit a).card = 1) (c : K) (hc : θ c = c) :
    c ∈ orbitField TwistTag.E6 K θ a := by
  refine mem_orbitField.2 ?_
  rw [h, pow_one]
  exact hc

theorem card_orbit_zero : (TwistTag.E6.orbit (⟨0, by decide⟩ : Fin TwistTag.E6.foldedTag.rank)).card
    = 2 := by
  decide

theorem card_orbit_one : (TwistTag.E6.orbit (⟨1, by decide⟩ : Fin TwistTag.E6.foldedTag.rank)).card
    = 2 := by
  decide

/-- Unit of the orbit field from a unit of `K` lying in it. -/
@[expose] def unitOf (F : Subfield K) (w : Kˣ) (h : (w : K) ∈ F) : Fˣ :=
  Units.mk0 ⟨w, h⟩ (fun h0 => w.ne_zero (congrArg Subtype.val h0))

theorem map_unitOf (F : Subfield K) (w : Kˣ) (h : (w : K) ∈ F) :
    Units.map F.subtype.toMonoidHom (unitOf F w h) = w := Units.ext rfl

theorem Hpat_zero (w : Kˣ) (h : (w : K) ∈ orbitField TwistTag.E6 K θ (⟨0, by decide⟩ : Fin
    TwistTag.E6.foldedTag.rank)) :
    Hpat θ (⟨0, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) (unitOf _ w h) =
      e6Data_valid.hm K (nd 0 (by decide)) w *
        e6Data_valid.hm K (nd 5 (by decide)) (Units.map θ.toMonoidHom w) := by
  show e6Data_valid.hm K _ (Units.map _ (unitOf _ w h)) * e6Data_valid.hm K _ (Units.map _
      (Units.map _ (unitOf _ w h))) = _
  rw [map_unitOf]

theorem Hpat_one (w : Kˣ) (h : (w : K) ∈ orbitField TwistTag.E6 K θ (⟨1, by decide⟩ : Fin
    TwistTag.E6.foldedTag.rank)) :
    Hpat θ (⟨1, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) (unitOf _ w h) =
      e6Data_valid.hm K (nd 2 (by decide)) w *
        e6Data_valid.hm K (nd 4 (by decide)) (Units.map θ.toMonoidHom w) := by
  show e6Data_valid.hm K _ (Units.map _ (unitOf _ w h)) * e6Data_valid.hm K _ (Units.map _
      (Units.map _ (unitOf _ w h))) = _
  rw [map_unitOf]

theorem Hpat_two :
    Hpat θ (⟨2, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) 1 = 1 := by
  show e6Data_valid.hm K _ (Units.map _ 1) = _
  rw [map_one, ← minTorus_mulSingle e6Data_valid K _ 1, Pi.mulSingle_one, map_one]

theorem Hpat_three :
    Hpat θ (⟨3, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) 1 = 1 := by
  show e6Data_valid.hm K _ (Units.map _ 1) = _
  rw [map_one, ← minTorus_mulSingle e6Data_valid K _ 1, Pi.mulSingle_one, map_one]

theorem pat_Q (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 2)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) :
    ∀ z ∈ (iota σ hp hf hK hσ).ker, ∃ u : (a : Fin TwistTag.E6.foldedTag.rank) →
      (orbitField TwistTag.E6 K σ.toRingHom a)ˣ, z =
        (List.ofFn fun a => patQ σ.toRingHom (theta_inv σ hK hσ) a (u a)).prod := by
  intro z hz
  rw [ker_iota] at hz
  have hθ := theta_inv σ hK hσ
  obtain ⟨v, hv⟩ := centerHom_surjective (k := K) (θ := σ.toRingHom) hK hσ ⟨z, hz⟩
  have hv' := (mem_rootsOfUnity_gcd_iff (θ := σ.toRingHom) hσ).1 v.2
  have hzv : (z : e6Data_valid.minGroup K) =
      minTorus e6Data_valid K (tvec (v : Kˣ) e6c) := by
    have := congrArg (fun x : Subgroup.center (fixedGroup K σ.toRingHom) =>
      ((x : fixedGroup K σ.toRingHom) : e6Data_valid.minGroup K)) hv
    exact this.symm
  set w : Kˣ := (v : Kˣ) with hw
  have hw3 : w ^ 3 = 1 := hv'.1
  have hwθ : Units.map σ.toRingHom.toMonoidHom w = w⁻¹ := hv'.2
  have hw2 : w ^ 2 = w⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]; exact hw3
  have hw2' : (Units.map σ.toRingHom.toMonoidHom w) ^ 2 = w := by
    rw [hwθ, inv_pow, hw2, inv_inv]
  have m0 : (w : K) ∈ orbitField TwistTag.E6 K σ.toRingHom (⟨0, by decide⟩ : Fin
      TwistTag.E6.foldedTag.rank) :=
    mem_orbit_two _ hθ _ card_orbit_zero _
  have m1 : ((w ^ 2 : Kˣ) : K) ∈ orbitField TwistTag.E6 K σ.toRingHom (⟨1, by decide⟩ : Fin
      TwistTag.E6.foldedTag.rank) :=
    mem_orbit_two _ hθ _ card_orbit_one _
  let u : (a : Fin TwistTag.E6.foldedTag.rank) → (orbitField TwistTag.E6 K σ.toRingHom a)ˣ :=
    fun a => match a with
      | ⟨0, _⟩ => unitOf _ w m0
      | ⟨1, _⟩ => unitOf _ (w ^ 2) m1
      | ⟨2, _⟩ => 1
      | ⟨3, _⟩ => 1
  refine ⟨u, Subtype.ext ?_⟩
  have hl : ∀ g : Fin TwistTag.E6.foldedTag.rank → fixedGroup K σ.toRingHom,
      (List.ofFn g).prod = g ⟨0, by decide⟩ * g ⟨1, by decide⟩ * g ⟨2, by decide⟩ *
        g ⟨3, by decide⟩ := by
    intro g
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rfl
  have hh1 : ∀ a, e6Data_valid.hm K a (1 : Kˣ) = 1 := fun a => by
    rw [← minTorus_mulSingle e6Data_valid K a 1, Pi.mulSingle_one, map_one]
  have hpi : tvec w e6c = Pi.mulSingle (nd 0 (by decide)) w * Pi.mulSingle (nd 5 (by decide)) (w ^
      2) *
      (Pi.mulSingle (nd 2 (by decide)) (w ^ 2) * Pi.mulSingle (nd 4 (by decide)) w) := by
    funext b
    fin_cases b <;> simp [tvec, e6c, Pi.mulSingle_apply, nd, hw3, Fin.ext_iff, Matrix.cons_val'] <;>
      first | exact zpow_one w | exact zpow_zero w | exact zpow_natCast w 2
  have key : minTorus e6Data_valid K (tvec w e6c) =
      e6Data_valid.hm K (nd 0 (by decide)) w *
        e6Data_valid.hm K (nd 5 (by decide)) (Units.map σ.toRingHom.toMonoidHom w) *
      (e6Data_valid.hm K (nd 2 (by decide)) (w ^ 2) *
        e6Data_valid.hm K (nd 4 (by decide)) (Units.map σ.toRingHom.toMonoidHom (w ^ 2))) * 1 * 1 :=
            by
    rw [hwθ, ← hw2, map_pow, hw2', mul_one, mul_one, hpi, map_mul, map_mul, map_mul,
      minTorus_mulSingle, minTorus_mulSingle, minTorus_mulSingle, minTorus_mulSingle]
  have e0 : Hpat σ.toRingHom (⟨0, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) (u ⟨0, by decide⟩) =
      e6Data_valid.hm K (nd 0 (by decide)) w *
        e6Data_valid.hm K (nd 5 (by decide)) (Units.map σ.toRingHom.toMonoidHom w) :=
    Hpat_zero σ.toRingHom w m0
  have e1 : Hpat σ.toRingHom (⟨1, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) (u ⟨1, by decide⟩) =
      e6Data_valid.hm K (nd 2 (by decide)) (w ^ 2) *
        e6Data_valid.hm K (nd 4 (by decide)) (Units.map σ.toRingHom.toMonoidHom (w ^ 2)) :=
    Hpat_one σ.toRingHom (w ^ 2) m1
  have e2 : Hpat σ.toRingHom (⟨2, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) (u ⟨2, by decide⟩) =
      1 :=
    Hpat_two σ.toRingHom
  have e3 : Hpat σ.toRingHom (⟨3, by decide⟩ : Fin TwistTag.E6.foldedTag.rank) (u ⟨3, by decide⟩) =
      1 :=
    Hpat_three σ.toRingHom
  rw [hl, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, coe_patQ, coe_patQ, coe_patQ,
    coe_patQ, hzv, e0, e1, e2, e3]
  exact key

/-- Context for `²E6sc`. -/
@[expose] def ctx (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ 2)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) (hq5 : 5 ≤ p ^ f) :
    TwQCtx TwistTag.E6 K σ (fixedGroup K σ.toRingHom) where
  ι := iota σ hp hf hK hσ
  surj := iota_surj σ hp hf hK hσ
  kerEq := ker_iota σ hp hf hK hσ
  perf := perf_Q σ hp hf hK hσ
  closed := closed_Q σ hq5 hK hσ
  q := qE σ.toRingHom (theta_inv σ hK hσ)
  q_ι := iota_q σ hp hf hK hσ
  q_add := qE_add σ.toRingHom (theta_inv σ hK hσ)
  q_zero := qE_zero σ.toRingHom (theta_inv σ hK hσ)
  Zp := zp_Q σ hp hf hK hσ
  pat := pat_Q σ hp hf hK hσ

end TwE6

open TauCeti in
/-- Prime power data for `²E6`. -/
theorem tw6_bridge (d : ValidLieTypeIndex) (hd : ∃ q, d.1 = .twistedE6 q) :
    ∃ (p f : ℕ) (K : Type) (_ : Field K) (_ : Finite K) (σ : K ≃+* K), p.Prime ∧ 1 ≤ f ∧
      p ^ f = d.fieldOrder ∧ Nat.card K = (p ^ f) ^ 2 ∧ (∀ c, σ c = c ^ (p ^ f)) ∧
      Nonempty (d.Group ≃* NikolovSegal.Quasisimple.LargeField.TwE.TwC TwistTag.E6 K σ) := by
  obtain ⟨d0, hv⟩ := d
  obtain ⟨q, rfl⟩ := hd
  have hq : ValidLieTypeIndex.fieldOrder ⟨_, hv⟩ = q.card := LieTypeIndex.fieldOrder_twistedE6 q
  obtain ⟨K, _, _, σ, hK, hσ⟩ :=
    NikolovSegal.Quasisimple.LargeField.TwE.twbridge_exists_field q TwistTag.E6.order (by decide)
  obtain ⟨φ⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.twistedE6 q hv K hK σ.toRingHom hσ
  refine ⟨q.p, q.exponent, K, inferInstance, inferInstance, σ, q.prime_p, q.exponent_pos, ?_, ?_,
      ?_, ?_⟩
  · rw [hq, PrimePower.card_def]
  · rw [← PrimePower.card_def]; exact hK
  · intro c; rw [← PrimePower.card_def]; exact hσ c
  · exact NikolovSegal.Quasisimple.LargeField.TwE.twbridge_transfer (q := q) .E6 K σ hK hσ φ

/-- Transfer along a central cover of the twisted carrier. -/
theorem catalog_of_twctx {t : TwistTag} {K : Type} [Field K] [Finite K] {σ : K ≃+* K}
    {Q : Type} [Group Q] [Finite Q] (C : TwQCtx t K σ Q) {G : Type} [Group G]
    (e' : G ≃* NikolovSegal.Quasisimple.LargeField.TwE.TwC t K σ) {S : Type} [Group S] [Finite S]
    (hperf : Group.IsPerfect S) (e : S ⧸ Subgroup.center S ≃* G) {M : ℕ} (hQ : AutCover Q M) :
    AutCover S M := by
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_hom_of_quotientF C.closed
    (e'.symm.toMonoidHom.comp C.ι)
    (e'.symm.surjective.comp C.surj)
    (by
      intro q hq
      have : C.ι q = 1 := by simpa using hq
      rw [← C.kerEq]; exact this)
    hperf e
  refine autCover_of_coverF C.closed C.perf Φ hΦ ?_ hQ
  intro q hq
  have h1 := hΦe q
  rw [MonoidHom.mem_ker.1 hq, QuotientGroup.mk_one, map_one] at h1
  rw [← C.kerEq]
  have : e'.symm (C.ι q) = 1 := by simpa using h1.symm
  simpa using this

universe u

open TauCeti in
/-- Catalogue form for the simply connected `²E6`. -/
theorem qs_twE6_catalog_autCover : ∃ K₀ M : ℕ, ∀ d : ValidLieTypeIndex,
    (∃ q, d.1 = .twistedE6 q) → ∀ (S : Type u) [Group S] [Finite S], Group.IsPerfect S →
      (S ⧸ Subgroup.center S ≃* d.Group) → K₀ < d.fieldOrder → AutCover S M := by
  obtain ⟨N, hN⟩ := tw_autCover_Q TwistTag.E6
  refine ⟨12, N * (2 + 2), fun d hd S _ _ hperf e hK => ?_⟩
  obtain ⟨p, f, K, _, _, σ, hp, hf, hpf, hcard, hσ, ⟨e'⟩⟩ := tw6_bridge d hd
  have hq5 : 5 ≤ p ^ f := by omega
  have hF : ∀ a, 2 * (2 + 1) < Nat.card (NikolovSegal.Quasisimple.LargeField.TwE.TwF TwistTag.E6 K σ
      a) :=
    fun a => lt_of_lt_of_le (by omega : 2 * (2 + 1) < p ^ f)
      (NikolovSegal.Quasisimple.LargeField.TwE.tw_card_orbitField_ge TwistTag.E6 K σ (p ^ f) hcard
          hσ a)
  haveI : Small.{0} S := inferInstance
  haveI : Finite (Shrink.{0} S) := Finite.of_equiv S (equivShrink S : S ≃ Shrink.{0} S)
  let m : Shrink.{0} S ≃* S := Shrink.mulEquiv
  have hp' : Group.IsPerfect (Shrink.{0} S) := by
    haveI := hperf
    exact Group.IsPerfect.ofSurjective (f := m.symm.toMonoidHom) m.symm.surjective
  have e'' : Shrink.{0} S ⧸ Subgroup.center (Shrink.{0} S) ≃* d.Group :=
    (QuotientGroup.congr _ _ m (Subgroup.map_center_eq m)).trans e
  have C := TwE6.ctx σ hp hf hcard hσ hq5
  haveI : Finite (Module.End K (Fin e6Data.d →₀ K)) := Module.finite_of_finite K
  haveI : Finite (fixedGroup K σ.toRingHom) := inferInstance
  exact AutCover.of_mulEquiv m (catalog_of_twctx C e' hp' e'' (hN K σ hp hf hcard hσ hF _ C))

end NikolovSegal.Quasisimple.LargeField.QS

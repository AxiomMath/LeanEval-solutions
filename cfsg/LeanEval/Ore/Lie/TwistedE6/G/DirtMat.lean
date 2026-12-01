module

public import LeanEval.Ore.Lie.TwistedE6.G.DirtRad

/-!
# ²E₆ item I2: the matrices of `xx j c`, `yy j c` in the 27-dimensional module

`xx j c = (1 + p·E_r)(1 + p'·E_s)` and `yy j c = (1 + p·F_r)(1 + p'·F_s)` where `r = nodeR j`,
`s = nodeS j` are the `E₆` nodes of the orbit of `j`, `p = par j c`, `p' = par' j c`
(`p' = 0` and no second factor for the fixed nodes `j = 2, 3`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
  MinData.Valid

@[expose] def nodeR (j : Fin (Tag.rank .F4)) : Fin (Tag.rank .E6) :=
  match j with
  | ⟨0, _⟩ => nd 0
  | ⟨1, _⟩ => nd 2
  | ⟨2, _⟩ => nd 3
  | ⟨3, _⟩ => nd 1

@[expose] def nodeS (j : Fin (Tag.rank .F4)) : Fin (Tag.rank .E6) :=
  match j with
  | ⟨0, _⟩ => nd 5
  | ⟨1, _⟩ => nd 4
  | ⟨2, _⟩ => nd 3
  | ⟨3, _⟩ => nd 1

theorem nodeR_mem : ∀ j, nodeR j ∈ orbNodes j := by decide +kernel
theorem nodeS_mem : ∀ j, nodeS j ∈ orbNodes j := by decide +kernel
theorem orbNodes_eq : ∀ j, ∀ i ∈ orbNodes j, i = nodeR j ∨ i = nodeS j := by decide +kernel

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- the parameter of `Apar θ j` in `k` -/
@[expose] def par : (j : Fin (Tag.rank .F4)) → Apar θ j → k
  | ⟨0, _⟩ => fun (c : k) => c
  | ⟨1, _⟩ => fun (c : k) => c
  | ⟨2, _⟩ => fun (c : fixedFieldE6 θ) => (c : k)
  | ⟨3, _⟩ => fun (c : fixedFieldE6 θ) => (c : k)

/-- the parameter of the second node of the orbit (`0` for fixed nodes) -/
@[expose] def par' : (j : Fin (Tag.rank .F4)) → Apar θ j → k
  | ⟨0, _⟩ => fun (c : k) => θ c
  | ⟨1, _⟩ => fun (c : k) => θ c
  | ⟨2, _⟩ => fun _ => 0
  | ⟨3, _⟩ => fun _ => 0

theorem par_neg (j : Fin (Tag.rank .F4)) (c : Apar θ j) : par j (-c) = -par j c := by
  match j, c with
  | ⟨0, _⟩, c => rfl
  | ⟨1, _⟩, c => rfl
  | ⟨2, _⟩, (c : fixedFieldE6 θ) => rfl
  | ⟨3, _⟩, (c : fixedFieldE6 θ) => rfl

theorem par'_neg (j : Fin (Tag.rank .F4)) (c : Apar θ j) : par' j (-c) = -par' j c := by
  match j, c with
  | ⟨0, _⟩, (c : k) => exact map_neg θ c
  | ⟨1, _⟩, (c : k) => exact map_neg θ c
  | ⟨2, _⟩, c => simp [par']
  | ⟨3, _⟩, c => simp [par']

variable (k) in
/-- `E_r` -/
@[expose] def Eo (j : Fin (Tag.rank .F4)) : Module.End k (Fin e6Data.d →₀ k) :=
  e6Data.rootOp k (Pi.single (nodeR j) 1)

variable (k) in
@[expose] def Fo (j : Fin (Tag.rank .F4)) : Module.End k (Fin e6Data.d →₀ k) :=
  e6Data.rootOp k (-Pi.single (nodeR j) 1)

variable (k) in
@[expose] def Eo' (j : Fin (Tag.rank .F4)) : Module.End k (Fin e6Data.d →₀ k) :=
  match j with
  | ⟨0, _⟩ => e6Data.rootOp k (Pi.single (nodeS j) 1)
  | ⟨1, _⟩ => e6Data.rootOp k (Pi.single (nodeS j) 1)
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

variable (k) in
@[expose] def Fo' (j : Fin (Tag.rank .F4)) : Module.End k (Fin e6Data.d →₀ k) :=
  match j with
  | ⟨0, _⟩ => e6Data.rootOp k (-Pi.single (nodeS j) 1)
  | ⟨1, _⟩ => e6Data.rootOp k (-Pi.single (nodeS j) 1)
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

/-- the endomorphism of a group element -/
@[expose] def mat (g : fixedGroup k θ) : Module.End k (Fin e6Data.d →₀ k) :=
  e6Data_valid.endo k (g : e6Data_valid.minGroup k)

theorem mat_mul (g h : fixedGroup k θ) : mat (g * h) = mat g * mat h := rfl

theorem map_subtype_uSL (c : fixedFieldE6 θ) :
    Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype (uSL c) = slUpper k (c : k) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases x <;> fin_cases y <;> simp [coe_uSL, slUpper, RingHom.mapMatrix_apply]

theorem map_subtype_vSL' (c : fixedFieldE6 θ) :
    Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype (vSL c) = slLower k (c : k) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases x <;> fin_cases y <;> simp [coe_vSL, slLower, RingHom.mapMatrix_apply]

theorem mat_xx (j : Fin (Tag.rank .F4)) (c : Apar θ j) :
    mat (xx hθ j c) = (1 + par j c • Eo k j) * (1 + par' j c • Eo' k j) := by
  match j, c with
  | ⟨0, _⟩, (c : k) =>
    have h := slOrbitHom_upper θ hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) c
    change e6Data_valid.endo k (slOrbitHom θ hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩)
      (slUpper k c) : e6Data_valid.minGroup k) = _
    rw [h, e6Data_valid.endo_mul, e6Data_valid.endo_xm, e6Data_valid.endo_xm]
    rfl
  | ⟨1, _⟩, (c : k) =>
    have h := slOrbitHom_upper θ hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) c
    change e6Data_valid.endo k (slOrbitHom θ hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩)
      (slUpper k c) : e6Data_valid.minGroup k) = _
    rw [h, e6Data_valid.endo_mul, e6Data_valid.endo_xm, e6Data_valid.endo_xm]
    rfl
  | ⟨2, _⟩, (c : fixedFieldE6 θ) =>
    change e6Data_valid.endo k (slFixedHom θ (a := nd 3) (by decide) (uSL c) :
      e6Data_valid.minGroup k) = _
    rw [slFixedHom_val, map_subtype_uSL, slE_upper, e6Data_valid.endo_xm]
    simp [par, par', Eo, Eo', nodeR]
  | ⟨3, _⟩, (c : fixedFieldE6 θ) =>
    change e6Data_valid.endo k (slFixedHom θ (a := nd 1) (by decide) (uSL c) :
      e6Data_valid.minGroup k) = _
    rw [slFixedHom_val, map_subtype_uSL, slE_upper, e6Data_valid.endo_xm]
    simp [par, par', Eo, Eo', nodeR]

theorem mat_yy (j : Fin (Tag.rank .F4)) (c : Apar θ j) :
    mat (yy hθ j c) = (1 + par j c • Fo k j) * (1 + par' j c • Fo' k j) := by
  match j, c with
  | ⟨0, _⟩, (c : k) =>
    have h := slOrbitHom_lower θ hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩) c
    change e6Data_valid.endo k (slOrbitHom θ hθ (a := nd 0) (b := nd 5) (Or.inr ⟨rfl, rfl⟩)
      (slLower k c) : e6Data_valid.minGroup k) = _
    rw [h, e6Data_valid.endo_mul, e6Data_valid.endo_xm, e6Data_valid.endo_xm]
    rfl
  | ⟨1, _⟩, (c : k) =>
    have h := slOrbitHom_lower θ hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩) c
    change e6Data_valid.endo k (slOrbitHom θ hθ (a := nd 2) (b := nd 4) (Or.inl ⟨rfl, rfl⟩)
      (slLower k c) : e6Data_valid.minGroup k) = _
    rw [h, e6Data_valid.endo_mul, e6Data_valid.endo_xm, e6Data_valid.endo_xm]
    rfl
  | ⟨2, _⟩, (c : fixedFieldE6 θ) =>
    change e6Data_valid.endo k (slFixedHom θ (a := nd 3) (by decide) (vSL c) :
      e6Data_valid.minGroup k) = _
    rw [slFixedHom_val, map_subtype_vSL', slE_lower, e6Data_valid.endo_xm]
    simp [par, par', Fo, Fo', nodeR]
  | ⟨3, _⟩, (c : fixedFieldE6 θ) =>
    change e6Data_valid.endo k (slFixedHom θ (a := nd 1) (by decide) (vSL c) :
      e6Data_valid.minGroup k) = _
    rw [slFixedHom_val, map_subtype_vSL', slE_lower, e6Data_valid.endo_xm]
    simp [par, par', Fo, Fo', nodeR]

end CFSG.LeanEval.Ore.TwistedE6Core

module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfStubs

/-!
# ²E₆(4) node 0: the central torus acts on `Lsp σ` by the scalar `ν ^ σ`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal CFSG.LeanEval.Ore.TwistedE6G
  CFSG.LeanEval.Ore.TrialityD4Core

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem Ef_mul (a b : fixedGroup k θ) : Ef (a * b) = Ef a * Ef b := rfl
theorem Ef_one : Ef (1 : fixedGroup k θ) = 1 := rfl
theorem Ef_mul_inv (a : fixedGroup k θ) : Ef a * Ef a⁻¹ = 1 := by
  rw [← Ef_mul, mul_inv_cancel, Ef_one]
theorem Ef_inv_mul (a : fixedGroup k θ) : Ef a⁻¹ * Ef a = 1 := by
  rw [← Ef_mul, inv_mul_cancel, Ef_one]

/-- conjugation by a group element on endomorphisms -/
@[expose] def Ad (a : fixedGroup k θ) (X : Module.End k (Fin e6Data.d →₀ k)) :
    Module.End k (Fin e6Data.d →₀ k) := Ef a * X * Ef a⁻¹

theorem Ad_mul (a b : fixedGroup k θ) (X : Module.End k (Fin e6Data.d →₀ k)) :
    Ad (a * b) X = Ad a (Ad b X) := by
  simp only [Ad, Ef_mul, mul_inv_rev, mul_assoc]

theorem Ad_one (X : Module.End k (Fin e6Data.d →₀ k)) : Ad (1 : fixedGroup k θ) X = X := by
  simp [Ad, Ef_one]

theorem Ad_smul (a : fixedGroup k θ) (c : k) (X : Module.End k (Fin e6Data.d →₀ k)) :
    Ad a (c • X) = c • Ad a X := by
  simp [Ad]

theorem ad_z1 {z : fixedGroup k θ} {ν : kˣ}
    (hzx : ∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
      (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α (((ν ^ (α (nd 1)) : kˣ) : k) * c))
    (σ : ℤ) {X : Module.End k (Fin e6Data.d →₀ k)} (hX : X ∈ Lsp k σ) :
    Ad z X = ((ν ^ σ : kˣ) : k) • X := by
  unfold Lsp at hX
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨γ, hγ, hl, rfl⟩ := hX
    have h := congrArg (e6Data_valid.endo k) (hzx γ (mem_rootFinset.1 hγ) 1)
    rw [e6Data_valid.endo_mul, e6Data_valid.endo_mul, e6Data_valid.endo_xm,
      e6Data_valid.endo_xm] at h
    have hi : e6Data_valid.endo k (z : e6Data_valid.minGroup k)⁻¹ = Ef z⁻¹ := rfl
    have hz' : e6Data_valid.endo k (z : e6Data_valid.minGroup k) = Ef z := rfl
    rw [hi, hz', mul_one] at h
    have h1 := Ef_mul_inv z
    unfold Ad
    rw [hl] at h
    have : Ef z * e6Data.rootOp k γ * Ef z⁻¹ = ((ν ^ σ : kˣ) : k) • e6Data.rootOp k γ := by
      have e : Ef z * (1 + (1 : k) • e6Data.rootOp k γ) * Ef z⁻¹ =
          Ef z * Ef z⁻¹ + Ef z * e6Data.rootOp k γ * Ef z⁻¹ := by
        rw [one_smul]; noncomm_ring
      rw [e, h1] at h
      exact add_left_cancel h
    exact this
  | zero => simp [Ad]
  | add X Y _ _ hX hY =>
    unfold Ad at *
    rw [mul_add, add_mul, hX, hY, smul_add]
  | smul c X _ hX =>
    rw [Ad_smul, hX, smul_comm]

theorem ad_z1_inv {z : fixedGroup k θ} {ν : kˣ}
    (hzx : ∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
      (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α (((ν ^ (α (nd 1)) : kˣ) : k) * c))
    (σ : ℤ) {X : Module.End k (Fin e6Data.d →₀ k)} (hX : X ∈ Lsp k σ) :
    Ad z⁻¹ X = ((ν ^ (-σ) : kˣ) : k) • X := by
  have h := ad_z1 hzx σ hX
  have e : X = ((ν ^ σ : kˣ) : k) • Ad z⁻¹ X := by
    have h' := congrArg (Ad z⁻¹) h
    rw [← Ad_mul, inv_mul_cancel, Ad_one, Ad_smul] at h'
    exact h'
  have hu : (((ν ^ (-σ) : kˣ) : k)) * ((ν ^ σ : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  calc Ad z⁻¹ X = (((ν ^ (-σ) : kˣ) : k) * ((ν ^ σ : kˣ) : k)) • Ad z⁻¹ X := by rw [hu, one_smul]
    _ = ((ν ^ (-σ) : kˣ) : k) • (((ν ^ σ : kˣ) : k) • Ad z⁻¹ X) := by rw [mul_smul]
    _ = _ := by rw [← e]

theorem ad_zpow {z : fixedGroup k θ} {ν : kˣ}
    (hzx : ∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
      (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α (((ν ^ (α (nd 1)) : kˣ) : k) * c))
    (σ : ℤ) (n : ℤ) {X : Module.End k (Fin e6Data.d →₀ k)} (hX : X ∈ Lsp k σ) :
    Ad (z ^ n) X = ((ν ^ (n * σ) : kˣ) : k) • X := by
  induction n using Int.induction_on with
  | zero => simp [Ad_one]
  | succ i ih =>
    rw [zpow_add_one, Ad_mul, ad_z1 hzx σ hX, Ad_smul, ih]
    rw [smul_smul, ← Units.val_mul, ← zpow_add]
    congr 3; ring
  | pred i ih =>
    rw [zpow_sub_one, Ad_mul, ad_z1_inv hzx σ hX, Ad_smul, ih]
    rw [smul_smul, ← Units.val_mul, ← zpow_add]
    congr 3; ring

end CFSG.LeanEval.Ore.TwistedE6Core

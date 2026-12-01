module

public import LeanEval.Ore.Lie.TrialityD4.ThreeBit1
public import LeanEval.Ore.Lie.TrialityD4.FieldsB
public import LeanEval.Ore.Lie.TrialityD4.FieldsA

/-!
# ³D₄(3) bit route, P2: torus elements are `tt₀(a) · tt₁(w)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwoGauss

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

include hσ in
theorem tt_long_val (t : (fixedField σ)ˣ) :
    ((tt hσ ⟨0, by decide⟩ t : twistedGroup σ) : adjointGroup d4 K) =
      torusElement d4 K (nd 2) (Units.map (fixedField σ).subtype.toMonoidHom t) := by
  have e : Matrix.SpecialLinearGroup.map (fixedField σ).subtype (HSL t) =
      HSL (Units.map (fixedField σ).subtype.toMonoidHom t) :=
    Subtype.ext (by
      ext p q
      fin_cases p <;> fin_cases q <;> simp [coe_HSL])
  change ((slLong σ hσ (HSL t) : twistedGroup σ) : adjointGroup d4 K) = _
  rw [slLong_val]
  simp only [slLongE, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, Subgroup.coe_subtype]
  exact A.restrictEquiv_symm_HSL_long _

include hσ in
/-- elements of `hHat` are `tt` of the corresponding rank-one torus -/
theorem hHat_eq_tt (j : Fin (Tag.rank .G2)) {x : twistedGroup σ} (hx : x ∈ hHat σ j) :
    ∃ w : (Apar σ j)ˣ, x = tt hσ j w := by
  rw [hHat, Subgroup.mem_subgroupOf] at hx
  match j, hx with
  | ⟨0, _⟩, hx =>
    obtain ⟨v, hv⟩ := hx
    have hfix : σ ((v : Kˣ) : K) = (v : Kˣ) := (mem_fixedUnits σ).1 v.2
    let w : (fixedField σ)ˣ := Units.mk0 ⟨((v : Kˣ) : K), hfix⟩
      (fun h => (v : Kˣ).ne_zero (congrArg Subtype.val h))
    refine ⟨w, Subtype.ext ?_⟩
    rw [tt_long_val hσ]
    have : Units.map (fixedField σ).subtype.toMonoidHom w = (v : Kˣ) := Units.ext rfl
    rw [this, ← hv]
    rfl
  | ⟨1, _⟩, hx =>
    obtain ⟨t, ht⟩ := hx
    refine ⟨t, Subtype.ext ?_⟩
    change _ = ((slShort σ hσ (HSL t) : twistedGroup σ) : adjointGroup d4 K)
    rw [CFSG.ClassicalInvolution.G2D4Models.slShort_HSL hσ]
    exact ht.symm

include hσ in
theorem iSup_hHat_le_tor : (⨆ j, hHat σ j) ≤ Tor hσ :=
  iSup_le fun j x hx => by
    obtain ⟨w, rfl⟩ := hHat_eq_tt hσ j hx
    exact tt_mem_tor hσ j w

include hσ in
/-- **Torus decomposition.** -/
theorem exists_tt_decomp {t : twistedGroup σ} (ht : t ∈ ⨆ j, hHat σ j) :
    ∃ (a : (fixedField σ)ˣ) (w : Kˣ), t = tt hσ ⟨0, by decide⟩ a * tt hσ ⟨1, by decide⟩ w := by
  have hT : t ∈ Hge hσ 0 := by
    have := iSup_hHat_le_tor hσ ht
    have e : Tor hσ = Hge hσ 0 := by
      simp only [Tor, Hge]
      refine iSup_congr fun l => ?_
      simp
    rwa [e] at this
  obtain ⟨a, T1, hT1, rfl⟩ := FieldsB.hge_decomp hσ ⟨0, by decide⟩ hT
  obtain ⟨w, T2, hT2, rfl⟩ := FieldsB.hge_decomp hσ ⟨1, by decide⟩ hT1
  have : T2 = 1 := by
    have h2 : Hge hσ (Tag.rank .G2) = ⊥ := hge_top hσ
    have : T2 ∈ Hge hσ (Tag.rank .G2) := hT2
    rwa [h2, Subgroup.mem_bot] at this
  subst this
  exact ⟨a, w, by simp⟩

open CFSG.ClassicalInvolution.G2D4Models CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.LieType.Steinberg.Adjoint in
include hσ in
theorem tt_incl (a : (fixedField σ)ˣ) (w : Kˣ) :
    twistedIncl σ (tt hσ ⟨0, by decide⟩ a * tt hσ ⟨1, by decide⟩ w) = rootDiagUnit d4
      ((fun j => (Units.map (fixedField σ).subtype.toMonoidHom a) ^ d4.cartan (nd 2) j) *
       (fun j => w ^ d4.cartan (nd 0) j * (Units.map σ.toMonoidHom w) ^ d4.cartan (nd 1) j *
        (Units.map σ.toMonoidHom (Units.map σ.toMonoidHom w)) ^ d4.cartan (nd 3) j)) := by
  rw [map_mul]
  change twistedIncl σ (slLong σ hσ (HSL a)) * twistedIncl σ (slShort σ hσ (HSL w)) = _
  rw [twistedIncl_slLong_HSL hσ, twistedIncl_slShort_HSL hσ, rootDiagUnit_mul]

/-- scalar by which `tt₀(a) tt₁(w)` acts on the long root group -/
@[expose] def Sα (σ : K →+* K) (a : (fixedField σ)ˣ) (w : Kˣ) : K :=
  (((a : fixedField σ) : K)) ^ 2 * ((w : K) * σ w * σ (σ w))⁻¹

/-- scalar by which `tt₀(a) tt₁(w)` acts on the short root group -/
@[expose] def Sβ (σ : K →+* K) (a : (fixedField σ)ˣ) (w : Kˣ) : K :=
  (((a : fixedField σ) : K))⁻¹ * (w : K) ^ 2

open CFSG.ClassicalInvolution.G2D4Models CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.LieType.Steinberg.Adjoint in
include hσ in
theorem tt_scalars (a : (fixedField σ)ˣ) (w : Kˣ) :
    (∃ s : (fixedField σ)ˣ, (((s : fixedField σ) : K)) = Sα σ a w ∧
      ∀ C : Matrix.SpecialLinearGroup (Fin 2) (fixedField σ),
        (tt hσ ⟨0, by decide⟩ a * tt hσ ⟨1, by decide⟩ w) * slLong σ hσ C *
          (tt hσ ⟨0, by decide⟩ a * tt hσ ⟨1, by decide⟩ w)⁻¹ =
          slLong σ hσ (glConjSL (diagGL s) C)) ∧
    (∃ s : Kˣ, (s : K) = Sβ σ a w ∧
      ∀ C : Matrix.SpecialLinearGroup (Fin 2) K,
        (tt hσ ⟨0, by decide⟩ a * tt hσ ⟨1, by decide⟩ w) * slShort σ hσ C *
          (tt hσ ⟨0, by decide⟩ a * tt hσ ⟨1, by decide⟩ w)⁻¹ =
          slShort σ hσ (glConjSL (diagGL s) C)) := by
  have hx := tt_incl hσ a w
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, hC⟩ := torus_conj_slLong hσ hx
    refine ⟨s, ?_, hC⟩
    rw [hs]
    have h22 : d4.cartan (nd 2) (nd 2) = 2 := by decide
    have h02 : d4.cartan (nd 0) (nd 2) = -1 := by decide
    have h12 : d4.cartan (nd 1) (nd 2) = -1 := by decide
    have h32 : d4.cartan (nd 3) (nd 2) = -1 := by decide
    simp only [Pi.mul_apply, h22, h02, h12, h32, Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.coe_map, MonoidHom.coe_coe, Sα, zpow_neg, zpow_one]
    simp
    ring
  · obtain ⟨s, hs, hC⟩ := torus_conj_slShort hσ hx
    refine ⟨s, ?_, hC⟩
    rw [hs]
    have h20 : d4.cartan (nd 2) (nd 0) = -1 := by decide
    have h00 : d4.cartan (nd 0) (nd 0) = 2 := by decide
    have h10 : d4.cartan (nd 1) (nd 0) = 0 := by decide
    have h30 : d4.cartan (nd 3) (nd 0) = 0 := by decide
    simp only [Pi.mul_apply, h20, h00, h10, h30, Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.coe_map, MonoidHom.coe_coe, Sβ, zpow_neg, zpow_one, zpow_zero, mul_one]
    simp

end CFSG.LeanEval.Ore.TrialityD4Core

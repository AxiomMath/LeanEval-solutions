module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Levi
public import LeanEval.Ore.Lie.ReeF4.Gauss.RankOneSL2

/-!
# ²F₄(8) Route P (Q2 helpers): `w₀⁻¹ X_b w₀ = Y_b` and a finite-group normaliser criterion
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.LargeReeInvolution CFSG.LieType.Chevalley.RootOps CFSG.LieType.Ree.ReeTag

/-- In a finite group, `x H x⁻¹ ⊆ H` already gives `x ∈ N(H)`. -/
theorem mem_normalizer_of_conj_le {G : Type*} [Group G] [Finite G] {H : Subgroup G} {x : G}
    (h : ∀ q ∈ H, x * q * x⁻¹ ∈ H) : x ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨fun hy => h y hy, fun hy => ?_⟩
  let f : H → H := fun q => ⟨x * q * x⁻¹, h q q.2⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have := congrArg Subtype.val hab
    simp only [f, mul_left_inj, mul_right_inj] at this
    exact Subtype.ext this
  obtain ⟨q, hq⟩ := Finite.injective_iff_surjective.1 hinj ⟨x * y * x⁻¹, hy⟩
  have := congrArg Subtype.val hq
  simp only [f, mul_left_inj, mul_right_inj] at this
  rw [← this]; exact q.2

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem w0_inv_conj_xUnit (i : Fin ReeTag.F4.tag.rank) (d : K) :
    ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)⁻¹ * xUnit ReeTag.F4.tag K i d *
      ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) = yUnit ReeTag.F4.tag K i d := by
  have h : ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) * yUnit ReeTag.F4.tag K i d *
      ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)⁻¹ = xUnit ReeTag.F4.tag K i d := by
    rw [← pinnedX_single, ← pinnedX_neg_single]
    have := w0_conj_pinnedX (K := K) (-Pi.single i 1) (isRoot_neg_single _ i) d
    rwa [neg_neg] at this
  rw [← h]; group

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem reeF4Y_eq_inv_conj (c : K) :
    (reeLongRep ReeTag.F4 K m)⁻¹ * ucElt hK (Pi.single 0 c) * reeLongRep ReeTag.F4 K m =
      reeF4Y hK c := by
  have hsyl : sylowVec m K (Pi.single 0 c) = xUnit ReeTag.F4.tag K largeReeI4 c *
      xUnit ReeTag.F4.tag K largeReeI1 (largeReeSigma m c) := by
    rw [sylowVec_single_zero, sylowA, sylowX, sylowX, orbitCertRoot_24, orbitCertRoot_33,
      pinnedX_single, pinnedX_single]
  have hmul : ∀ (w a b : ModGL ReeTag.F4.tag K), w * (a * b) * w⁻¹ = (w * a * w⁻¹) * (w * b * w⁻¹) := by
    intro w a b; group
  apply Subtype.ext
  apply Subtype.ext
  rw [reeF4Y_val (m := m) hK]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [ucElt_val (m := m) hK, hsyl]
  have hmul' : ∀ (w a b : ModGL ReeTag.F4.tag K), w⁻¹ * (a * b) * w = (w⁻¹ * a * w) * (w⁻¹ * b * w) := by
    intro w a b; group
  rw [hmul']
  change _ * _ * _ * (_ * _ * _) = _
  rw [w0_inv_conj_xUnit, w0_inv_conj_xUnit, largeReeA1Hom_vSL, sigma_pow hK]
  exact (largeRee_commute_yy _ _).symm.eq

end CFSG.LeanEval.Ore.Ree4

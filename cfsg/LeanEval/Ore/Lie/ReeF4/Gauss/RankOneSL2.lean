module
public import LeanEval.Ore.Lie.ReeF4.Coord.Group
public import CFSG.LieType.Ree.LargeReeA1Pair
public import CFSG.LieType.Ree.NormalPositiveGeneration
public import CFSG.LieType.Chevalley.CharTwoTwistRank
public import LeanEval.Ore.Lie.ReeF4.Gauss.Defs0

/-!
# Rank-one `SL₂` identity for the `{α₁, α₄}` orbit of `²F₄`

Explicit computation, in the large Ree group `²F₄(K)`, of the `SL₂`-type relation between the orbit
root groups `X(c)` and `Y(c) = w₀ X(c) w₀⁻¹` (`rank_one_sl2_explicit`, with explicit `Y = reeF4Y`
and torus element), from which the abstract statement `rank_one_sl2` of `Gauss/Stmts` follows
(`rank_one_sl2_proof`).  Supporting lemmas: conjugation formulas for `w₀` on pinned root elements,
the Frobenius-power ring hom `sigmaHom` realising `largeReeSigma`, and the product `uSL * vSL`.
-/

public noncomputable section
namespace CFSG.LeanEval.Ore.Ree4

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.LargeReeInvolution CFSG.LieType.Chevalley.RootOps CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem orbitCertRoot_24 : orbitCertRoot ReeTag.F4.tag 24 = Pi.single largeReeI4 1 := by
  funext j; fin_cases j <;> rfl
theorem orbitCertRoot_33 : orbitCertRoot ReeTag.F4.tag 33 = Pi.single largeReeI1 1 := by
  funext j; fin_cases j <;> rfl

theorem sylowVec_single_zero (b : K) :
    sylowVec m K (Pi.single 0 b) = sylowA m K b := by
  simp [sylowVec, sylowV, sylowB, sylowD, sylowF, sylowH, sylowJ, sylowK, sylowL, sylowX,
    pinnedX_zero, largeReeSigma, zero_pow, Pi.single_apply]

theorem sigma_pow (hK : Nat.card K = 2 ^ (2 * m + 1)) (b : K) :
    (largeReeSigma m b) ^ 2 ^ m = b := by
  haveI := Fintype.ofFinite K
  have h := FiniteField.pow_card b
  rw [Nat.card_eq_fintype_card] at hK
  rw [hK] at h
  rw [largeReeSigma, ← pow_mul, ← h]
  congr 1
  ring

theorem sylowA_eq (hK : Nat.card K = 2 ^ (2 * m + 1)) (b : K) :
    sylowA m K b = largeReeA1Hom K m (uSL (largeReeSigma m b)) := by
  rw [largeReeA1Hom_uSL, sylowA, sylowX, sylowX, orbitCertRoot_24, orbitCertRoot_33,
    pinnedX_single, pinnedX_single]
  have : (largeReeSigma m b) ^ 2 ^ m = b := sigma_pow hK b
  rw [this]
  exact (largeRee_commute_xx _ _).symm.eq


theorem pinnedX_eq_eltUnit_two {R : Type} [CommRing R] (h2 : (2 : R) = 0)
    {α : Fin ReeTag.F4.tag.rank → ℤ} (hα : IsRoot ReeTag.F4.tag α) (c : R) :
    pinnedX ReeTag.F4.tag R α c =
      (rootOperatorFamily ReeTag.F4.tag).eltUnit R ⟨α, hα⟩ c := by
  rw [(rootOperatorFamily ReeTag.F4.tag).pinnedX_eq_eltUnit R hα c]
  congr 1
  rcases (rootOperatorFamily ReeTag.F4.tag).pinnedFamilySign_eq α with h | h <;> rw [h]
  · simp
  · rw [Int.cast_neg, Int.cast_one]
    have hneg : (-1 : R) = 1 := by
      linear_combination (-1 : R) * h2
    rw [hneg, one_mul]

theorem w0_conj_pinnedX (β : Fin ReeTag.F4.tag.rank → ℤ) (hβ : IsRoot ReeTag.F4.tag β) (c : K) :
    ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) * pinnedX ReeTag.F4.tag K β c *
      ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)⁻¹ =
      pinnedX ReeTag.F4.tag K (-β) c := by
  haveI : CharP K 2 := ‹CharP K ReeTag.F4.prime›
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h := nrep_conj_eltElement_charTwo (K := K)
    ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) ⟨β, hβ⟩ c
  rw [wordProd_longWord_smul] at h
  have h' := congrArg (fun g : adjointGroup ReeTag.F4.tag K => (g : ModGL ReeTag.F4.tag K)) h
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, (rootOperatorFamily ReeTag.F4.tag).coe_eltElement] at h'
  rw [pinnedX_eq_eltUnit_two h2 hβ]
  exact h'.trans (pinnedX_eq_eltUnit_two h2 (-(⟨β, hβ⟩ : Root ReeTag.F4.tag)).2 c).symm

section Y

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

/-- The opposite root element `w₀ · X(c) · w₀⁻¹ ∈ V` for the `{α₁,α₄}` orbit. -/
@[expose] def reeF4Y (c : K) : reeFixed ReeTag.F4 K m :=
  reeLongRep ReeTag.F4 K m * ucElt hK (Pi.single 0 c) * (reeLongRep ReeTag.F4 K m)⁻¹

theorem reeF4Y_mem (c : K) : reeF4Y hK c ∈ reeF4V m K :=
  Subgroup.mem_map.2 ⟨ucElt hK (Pi.single 0 c), ucElt_mem_unip hK _, rfl⟩

theorem reeF4Y_val (c : K) :
    (((reeF4Y hK c : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
      ModGL ReeTag.F4.tag K) = largeReeA1Hom K m (vSL (largeReeSigma m c)) := by
  have hsyl : sylowVec m K (Pi.single 0 c) = xUnit ReeTag.F4.tag K largeReeI4 c *
      xUnit ReeTag.F4.tag K largeReeI1 (largeReeSigma m c) := by
    rw [sylowVec_single_zero, sylowA, sylowX, sylowX, orbitCertRoot_24, orbitCertRoot_33,
      pinnedX_single, pinnedX_single]
  have hconj : ∀ (i : Fin ReeTag.F4.tag.rank) (d : K),
      ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) * xUnit ReeTag.F4.tag K i d *
      ((nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) :
        adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)⁻¹ = yUnit ReeTag.F4.tag K i d := by
    intro i d
    rw [← pinnedX_single, ← pinnedX_neg_single]
    exact w0_conj_pinnedX _ (isRoot_single _ i) d
  have hmul : ∀ (w a b : ModGL ReeTag.F4.tag K), w * (a * b) * w⁻¹ = (w * a * w⁻¹) * (w * b * w⁻¹) := by
    intro w a b; group
  simp only [reeF4Y, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [ucElt_val hK, hsyl, hmul]
  change _ * _ * _ * (_ * _ * _) = _
  rw [hconj, hconj, largeReeA1Hom_vSL, sigma_pow hK]
  exact (largeRee_commute_yy _ _).symm.eq

end Y

/-- The Frobenius-power ring hom realising `largeReeSigma`. -/
@[expose] def sigmaHom (m : ℕ) (K : Type) [Field K] [CharP K ReeTag.F4.prime] : K →+* K :=
  haveI : CharP K 2 := ‹CharP K ReeTag.F4.prime›
  iterateFrobenius K 2 (m + 1)

theorem sigmaHom_apply (c : K) : sigmaHom m K c = largeReeSigma m c := by
  haveI : CharP K 2 := ‹CharP K ReeTag.F4.prime›
  rw [sigmaHom, iterateFrobenius_def, largeReeSigma, pow_succ, mul_comm]

/-- The unit `σ u`. -/
@[expose] def sigmaUnit (m : ℕ) (u : Kˣ) : Kˣ := Units.map (sigmaHom m K).toMonoidHom u

theorem uSL_mul_vSL (s t : K) (h : 1 + s * t ≠ 0) :
    (uSL s : SL2 K) * vSL t =
      vSL (t / (1 + s * t)) * HSL (Units.mk0 _ h) * uSL (s / (1 + s * t)) := by
  apply Subtype.ext
  ext i j
  have h' : 1 + t * s ≠ 0 := by rwa [mul_comm]
  fin_cases i <;> fin_cases j <;>
    simp [coe_uSL, coe_vSL, coe_HSL, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem exists_reeFixed_torus (g : ModGL ReeTag.F4.tag K) (hg : g ∈ ReeTag.F4.reeGamma K m)
    (ht : g ∈ torusGroup ReeTag.F4.tag K) :
    ∃ h : reeFixed ReeTag.F4 K m, h ∈ reeTorusPart ReeTag.F4 K m ∧
      ((h : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) = g := by
  rw [← map_reeFixed_eq_reeGamma (K := K) (a := m)] at hg
  obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.1 hg
  refine ⟨⟨y, hy⟩, ?_, hyg⟩
  have e : y = ⟨g, torusGroup_le_adjointGroup ReeTag.F4 K ht⟩ := Subtype.ext hyg
  change y ∈ (nativeData ReeTag.F4.tag K).H
  rw [e]
  exact mem_nativeData_H_of_mem_torusGroup ht

theorem A1Hom_HSL_mem (hK : Nat.card K = 2 ^ (2 * m + 1)) (u : Kˣ) :
    largeReeA1Hom K m (HSL u) ∈ ReeTag.F4.reeGamma K m ∧
      largeReeA1Hom K m (HSL u) ∈ torusGroup ReeTag.F4.tag K := by
  refine ⟨?_, ?_⟩
  · have h : largeReeA1Hom K m (HSL u) ∈ (largeReeA1Hom K m).range := ⟨_, rfl⟩
    rw [largeReeA1Hom_range (a := m) hK] at h
    exact (sup_le inf_le_right inf_le_right : largeReeA1M K m ≤ _) h
  · rw [largeReeA1Hom_HSL]
    exact mul_mem (torusElt_mem_torusGroup _ _) (torusElt_mem_torusGroup _ _)

/-- Rank-one `SL₂` identity for the orbit `{α₁,α₄}`, with `Y = reeF4Y` explicit and the torus
factor `H u` having matrix `A1Hom (HSL (σ u))`. -/
theorem rank_one_sl2_explicit (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    ∃ H : Kˣ → reeFixed ReeTag.F4 K m,
      (∀ u, H u ∈ reeTorusPart ReeTag.F4 K m ∧
        (((H u : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) :
          ModGL ReeTag.F4.tag K) = largeReeA1Hom K m (HSL (sigmaUnit m u))) ∧
      ∀ b c : K, ∀ hν : 1 + b * c ≠ 0,
        ucElt hK (Pi.single 0 b) * reeF4Y hK c =
          reeF4Y hK (c / (1 + b * c)) * H (Units.mk0 _ hν) *
            ucElt hK (Pi.single 0 (b / (1 + b * c))) := by
  have hex : ∀ u : Kˣ, ∃ h : reeFixed ReeTag.F4 K m, h ∈ reeTorusPart ReeTag.F4 K m ∧
      ((h : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) =
        largeReeA1Hom K m (HSL (sigmaUnit m u)) := fun u =>
    exists_reeFixed_torus _ (A1Hom_HSL_mem hK _).1 (A1Hom_HSL_mem hK _).2
  choose H hH using hex
  refine ⟨H, hH, fun b c hν => ?_⟩
  have hσ : ∀ x : K, largeReeSigma m x = sigmaHom m K x := fun x => (sigmaHom_apply x).symm
  have hν' : 1 + largeReeSigma m b * largeReeSigma m c ≠ 0 := by
    have e : 1 + largeReeSigma m b * largeReeSigma m c = sigmaHom m K (1 + b * c) := by
      simp [hσ, map_add, map_mul]
    rw [e]
    exact fun h => hν ((map_eq_zero (sigmaHom m K)).1 h)
  have key := congrArg (largeReeA1Hom K m) (uSL_mul_vSL _ _ hν')
  rw [map_mul, map_mul, map_mul] at key
  have e1 : largeReeSigma m c / (1 + largeReeSigma m b * largeReeSigma m c) =
      largeReeSigma m (c / (1 + b * c)) := by
    simp [hσ, map_div₀, map_add, map_mul]
  have e2 : largeReeSigma m b / (1 + largeReeSigma m b * largeReeSigma m c) =
      largeReeSigma m (b / (1 + b * c)) := by
    simp [hσ, map_div₀, map_add, map_mul]
  have e3 : Units.mk0 _ hν' = sigmaUnit m (Units.mk0 _ hν) := by
    apply Units.ext
    simp [sigmaUnit, hσ, map_add, map_mul]
  rw [e1, e2, e3] at key
  refine Subtype.ext (Subtype.ext ?_)
  simp only [Subgroup.coe_mul]
  rw [ucElt_val hK, ucElt_val hK, reeF4Y_val hK, reeF4Y_val hK, (hH _).2, sylowVec_single_zero,
    sylowVec_single_zero, sylowA_eq hK, sylowA_eq hK]
  exact key

end CFSG.LeanEval.Ore.Ree4

namespace CFSG.LeanEval.Ore

open CFSG.LieType.Ree CFSG.LieType.Simplicity CFSG.LeanEval.Ore.Ree4

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- Proof of the statement `rank_one_sl2` of `Gauss/Stmts.lean`, with `i = 0` and `Y = reeF4Y`. -/
theorem rank_one_sl2_proof (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    ∃ (i : Fin 12) (Y : K → reeFixed ReeTag.F4 K m) (H : Kˣ → reeFixed ReeTag.F4 K m),
      (∀ c, Y c ∈ reeF4V m K) ∧ (∀ u, H u ∈ reeTorusPart ReeTag.F4 K m) ∧
      (∀ b c : K, ∀ hν : 1 + b * c ≠ 0,
        ucElt hK (Pi.single i b) * Y c =
          Y (c / (1 + b * c)) * H (Units.mk0 _ hν) * ucElt hK (Pi.single i (b / (1 + b * c)))) := by
  obtain ⟨H, hH, h⟩ := rank_one_sl2_explicit (m := m) hK
  exact ⟨0, reeF4Y hK, H, reeF4Y_mem hK, fun u => (hH u).1, h⟩

end CFSG.LeanEval.Ore

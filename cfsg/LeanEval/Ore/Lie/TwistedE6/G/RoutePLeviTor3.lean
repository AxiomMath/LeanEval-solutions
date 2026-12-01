module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviTor2
public import LeanEval.Ore.Lie.TwistedE6.G.Helpers

/-!
# ²E₆ route P, item 7 (`htor`)

`htor_of_cube`: for every `d ∈ F_q^×` there is `t ∈ LeviP` acting on the `A₁(q)` factor `ρ(SL₂(F_q))` by
conjugation by `diag(d, 1)` and centralising `ψ(SL₃(k))`; assuming every `θ`-fixed unit is a cube.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits
  CFSG.ClassicalInvolution.ModelFacts CFSG.LeanEval.Ore.TwistedE6G Matrix
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem map_subtype_slUpper' (w : ↥(fixedFieldE6 θ)) :
    Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype (MinData.Valid.slUpper ↥(fixedFieldE6 θ) w) =
      MinData.Valid.slUpper k (w : k) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases x <;> fin_cases y <;> simp [MinData.Valid.slUpper, RingHom.mapMatrix_apply]

theorem map_subtype_slLower' (w : ↥(fixedFieldE6 θ)) :
    Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype (MinData.Valid.slLower ↥(fixedFieldE6 θ) w) =
      MinData.Valid.slLower k (w : k) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases x <;> fin_cases y <;> simp [MinData.Valid.slLower, RingHom.mapMatrix_apply]

theorem slFixed_uSL_val {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a) (w : ↥(fixedFieldE6 θ)) :
    (slFixedHom θ ha (uSL w) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single a 1) (w : k) := by
  rw [slFixedHom_val]
  change slE k a (Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype
    (MinData.Valid.slUpper ↥(fixedFieldE6 θ) w)) = _
  rw [map_subtype_slUpper']; exact slE_upper a _

theorem slFixed_vSL_val {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a) (w : ↥(fixedFieldE6 θ)) :
    (slFixedHom θ ha (vSL w) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (-Pi.single a 1) (w : k) := by
  rw [slFixedHom_val]
  change slE k a (Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype
    (MinData.Valid.slLower ↥(fixedFieldE6 θ) w)) = _
  rw [map_subtype_slLower']; exact slE_lower a _

theorem hHL_val (t0 t2 t3 : kˣ) :
    HL (symList θ t0 1 t2 t3) =
      e6Data_valid.hm k (nd 3) t3 * (e6Data_valid.hm k (nd 2) t2 * e6Data_valid.hm k (nd 4) (Units.map (θ : k →* k) t2)) *
        (e6Data_valid.hm k (nd 0) t0 * e6Data_valid.hm k (nd 5) (Units.map (θ : k →* k) t0)) := by
  simp only [HL, symList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    e6Data_valid.hm_one, one_mul, mul_assoc]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1600000 in
/-- **item 7.** -/
theorem htor_of_cube (hθ : ∀ c, θ (θ c) = c)
    (hcube : ∀ u : kˣ, u ∈ fixedUnits θ → ∃ t0 : kˣ, t0 ^ 3 = u) :
    ∀ d : (Apar θ j3)ˣ, ∃ t ∈ LeviP k θ hθ,
      (∀ M, t * rho hθ j3 M * t⁻¹ = rho hθ j3 (conjD d M)) ∧ ∀ g, Commute t (psiLevi θ hθ g) := by
  intro d
  let dF : (fixedFieldE6 θ)ˣ := d
  let u3 : kˣ := Units.map (fixedFieldE6 θ).subtype.toMonoidHom dF⁻¹
  have hu3 : u3 ∈ fixedUnits θ := by
    rw [mem_fixedUnits]
    have := (dF⁻¹ : (fixedFieldE6 θ)ˣ).1.2
    exact this
  obtain ⟨t0, ht0⟩ := hcube u3 hu3
  have hfix : Units.map (θ : k →* k) u3 = u3 := Units.ext ((mem_fixedUnits θ).1 hu3)
  obtain ⟨z, hzv, hzc, -⟩ := exists_symTorus hθ t0 1 (t0 ^ 2) u3 (one_mem _) hu3
  have hm3 : (Units.map (θ : k →* k) t0) ^ 3 = u3 := by rw [← map_pow, ht0]; exact hfix
  have c0 : HLchar (symList θ t0 1 (t0 ^ 2) u3) (Pi.single (nd 0) 1) = 1 := by
    rw [sym_nd0]; group
  have c2 : HLchar (symList θ t0 1 (t0 ^ 2) u3) (Pi.single (nd 2) 1) = 1 := by
    rw [sym_nd2, ← ht0]; group
  have c4 : HLchar (symList θ t0 1 (t0 ^ 2) u3) (Pi.single (nd 4) 1) = 1 := by
    rw [sym_nd4, map_pow, ← hm3]; group
  have c5 : HLchar (symList θ t0 1 (t0 ^ 2) u3) (Pi.single (nd 5) 1) = 1 := by
    rw [sym_nd5, map_pow]; group
  have c1 : HLchar (symList θ t0 1 (t0 ^ 2) u3) (Pi.single (nd 1) 1) = u3⁻¹ := by
    rw [sym_nd1]; group
  have hneg : ∀ i, HLchar (symList θ t0 1 (t0 ^ 2) u3) (Pi.single i 1) = 1 →
      HLchar (symList θ t0 1 (t0 ^ 2) u3) (-Pi.single i 1) = 1 := fun i h => by
    rw [HLchar_symList_neg, h]; simp
  have hcomm : ∀ γ, IsRoot .E6 γ → HLchar (symList θ t0 1 (t0 ^ 2) u3) γ = 1 → ∀ c : k,
      (z : e6Data_valid.minGroup k) * e6Data_valid.xm k γ c = e6Data_valid.xm k γ c * z := by
    intro γ hγ h c
    have := hzc γ hγ c
    rw [h] at this
    simp only [Units.val_one, one_mul] at this
    exact (mul_inv_eq_iff_eq_mul.1 this)
  have hTor : z ∈ Tor hθ := by
    have e : z = tt hθ ⟨2, by decide⟩ dF⁻¹ * tt hθ ⟨1, by decide⟩ (t0 ^ 2) * tt hθ ⟨0, by decide⟩ t0 := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, hzv, hHL_val]
      have e2 : ((tt hθ ⟨2, by decide⟩ dF⁻¹ : fixedGroup k θ) : e6Data_valid.minGroup k) =
          e6Data_valid.hm k (nd 3) u3 :=
        slFixed_HSL (θ := θ) (a := nd 3) (by decide) dF⁻¹
      have e1 : ((tt hθ ⟨1, by decide⟩ (t0 ^ 2) : fixedGroup k θ) : e6Data_valid.minGroup k) =
          e6Data_valid.hm k (nd 2) (t0 ^ 2) * e6Data_valid.hm k (nd 4) (Units.map (θ : k →* k) (t0 ^ 2)) :=
        slOrbit_HSL hθ (Or.inl ⟨rfl, rfl⟩) (t0 ^ 2)
      have e0 : ((tt hθ ⟨0, by decide⟩ t0 : fixedGroup k θ) : e6Data_valid.minGroup k) =
          e6Data_valid.hm k (nd 0) t0 * e6Data_valid.hm k (nd 5) (Units.map (θ : k →* k) t0) :=
        slOrbit_HSL hθ (Or.inr ⟨rfl, rfl⟩) t0
      rw [e2, e1, e0]
    rw [e]
    exact mul_mem (mul_mem (tt_mem_tor hθ _ _) (tt_mem_tor hθ _ _)) (tt_mem_tor hθ _ _)
  refine ⟨z, Subgroup.mem_sup_right (tor_le_hHat hθ hTor), ?_, ?_⟩
  · -- action on the A₁ factor
    have hu1 : ∀ w : ↥(fixedFieldE6 θ), z * xx hθ j3 w * z⁻¹ = xx hθ j3 (((dF : (fixedFieldE6 θ)ˣ) : ↥(fixedFieldE6 θ)) * w) := by
      intro w
      apply Subtype.ext
      have h1 := hzc (Pi.single (nd 1) 1) (isRoot_single _ _) (w : k)
      rw [c1] at h1
      change (z : e6Data_valid.minGroup k) * (slFixedHom θ (a := nd 1) (by decide) (uSL w) :
        e6Data_valid.minGroup k) * (z : e6Data_valid.minGroup k)⁻¹ = (slFixedHom θ (a := nd 1) (by decide)
        (uSL (((dF : (fixedFieldE6 θ)ˣ) : ↥(fixedFieldE6 θ)) * w)) : e6Data_valid.minGroup k)
      rw [slFixed_uSL_val, slFixed_uSL_val, h1]
      congr 1
    have hv1 : ∀ w : ↥(fixedFieldE6 θ), z * yy hθ j3 w * z⁻¹ = yy hθ j3 (((d⁻¹ : (fixedFieldE6 θ)ˣ) : ↥(fixedFieldE6 θ)) * w) := by
      intro w
      apply Subtype.ext
      have h1 := hzc (-Pi.single (nd 1) 1) (isRoot_neg_single _ _) (w : k)
      rw [HLchar_symList_neg, c1] at h1
      change (z : e6Data_valid.minGroup k) * (slFixedHom θ (a := nd 1) (by decide) (vSL w) :
        e6Data_valid.minGroup k) * (z : e6Data_valid.minGroup k)⁻¹ = (slFixedHom θ (a := nd 1) (by decide)
        (vSL (((d⁻¹ : (fixedFieldE6 θ)ˣ) : ↥(fixedFieldE6 θ)) * w)) : e6Data_valid.minGroup k)
      rw [slFixed_vSL_val, slFixed_vSL_val, h1]
      congr 1
    have := sl2_hom_ext ((MulAut.conj z).toMonoidHom.comp (rho hθ j3)) ((rho hθ j3).comp (conjD d))
      (fun c => by
        simp only [MonoidHom.comp_apply, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
        rw [conjD_uSL]; exact hu1 c)
      (fun c => by
        simp only [MonoidHom.comp_apply, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
        rw [conjD_vSL]; exact hv1 c)
    intro M
    exact DFunLike.congr_fun this M
  · -- commutes with ψ(SL₃)
    have hpair : ∀ (γ1 γ2 : Fin (Tag.rank .E6) → ℤ), IsRoot .E6 γ1 → IsRoot .E6 γ2 →
        HLchar (symList θ t0 1 (t0 ^ 2) u3) γ1 = 1 → HLchar (symList θ t0 1 (t0 ^ 2) u3) γ2 = 1 →
        ∀ c1 c2 : k, (z : e6Data_valid.minGroup k) * (e6Data_valid.xm k γ1 c1 * e6Data_valid.xm k γ2 c2) =
          (e6Data_valid.xm k γ1 c1 * e6Data_valid.xm k γ2 c2) * z := by
      intro γ1 γ2 h1 h2 e1 e2 c1 c2
      rw [← mul_assoc, hcomm γ1 h1 e1, mul_assoc, hcomm γ2 h2 e2, ← mul_assoc]
    have hS : Subgroup.closure (Gen4 k) ≤ (Subgroup.centralizer {z}).comap (psiLevi θ hθ) := by
      rw [Subgroup.closure_le]
      rintro g ⟨c, h | h | h | h⟩ <;> subst h <;> rw [SetLike.mem_coe, Subgroup.mem_comap,
        Subgroup.mem_centralizer_singleton_iff] <;> apply Subtype.ext <;>
        rw [Subgroup.coe_mul, Subgroup.coe_mul]
      · rw [psi_t01]
        exact (hpair _ _ (isRoot_single _ _) (isRoot_single _ _) c0 c5 c (θ c)).symm
      · rw [psi_t10]
        exact (hpair _ _ (isRoot_neg_single _ _) (isRoot_neg_single _ _) (hneg _ c0) (hneg _ c5) c
          (θ c)).symm
      · rw [psi_t12]
        exact (hpair _ _ (isRoot_single _ _) (isRoot_single _ _) c2 c4 c (θ c)).symm
      · rw [psi_t21]
        exact (hpair _ _ (isRoot_neg_single _ _) (isRoot_neg_single _ _) (hneg _ c2) (hneg _ c4) c
          (θ c)).symm
    intro g
    have := hS (closure_Gen4 (k := k) ▸ Subgroup.mem_top g)
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff] at this
    exact this.symm

theorem cube_of_card25 (hk : Nat.card k = 5 ^ 2) (hFr : ∀ c, θ c = c ^ 5) :
    ∀ u : kˣ, u ∈ fixedUnits θ → ∃ t0 : kˣ, t0 ^ 3 = u := by
  intro u hu
  have hfix : θ (u : k) = u := (mem_fixedUnits θ).1 hu
  have h5 : u ^ 5 = u := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← hFr]
    exact hfix
  have h4 : u ^ 4 = 1 := by
    have : u * u ^ 4 = u * 1 := by rw [← pow_succ', h5, mul_one]
    exact mul_left_cancel this
  haveI : Fintype kˣ := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hcardu : Nat.card kˣ = 24 := by
    rw [Nat.card_units, hk]; norm_num
  have hord : orderOf g = 24 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardu]
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
  have h4' : g ^ (4 * a) = 1 := by rw [mul_comm, _root_.zpow_mul]; simpa using h4
  have hd := (orderOf_dvd_iff_zpow_eq_one).2 h4'
  rw [hord] at hd
  obtain ⟨b, rfl⟩ : ∃ b, a = 3 * b := ⟨a / 3, by omega⟩
  exact ⟨g ^ b, by rw [← _root_.zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring⟩

/-- **item 7, `q = 5`.** -/
theorem e6t_htor_proof (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = 5 ^ 2) (hFr : ∀ c, θ c = c ^ 5) :
    ∀ d : (Apar θ j3)ˣ, ∃ t ∈ LeviP k θ hθ,
      (∀ M, t * rho hθ j3 M * t⁻¹ = rho hθ j3 (conjD d M)) ∧ ∀ g, Commute t (psiLevi θ hθ g) :=
  htor_of_cube hθ (cube_of_card25 hk hFr)

end CFSG.LeanEval.Ore.TwistedE6Core

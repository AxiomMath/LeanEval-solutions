module

public import LeanEval.Ore.Lie.TwistedE6.G.Z0Datum
public import LeanEval.Ore.Lie.TwistedE6.G.RGLevi
public import LeanEval.Ore.Lie.TwistedE6.G.FieldsA

/-!
# ²E₆(4), node 0: every torus element is `z^j · D` with `D` in the semisimple Levi part `G1N`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6G CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- `W(t) · W(1)⁻¹ = diag(t, t⁻¹)` in `SL₂` -/
theorem HSL_eq_W (F : Type*) [Field F] (t : Fˣ) :
    (HSL t : Matrix.SpecialLinearGroup (Fin 2) F) =
      (uSL (t : F) * vSL (-((t⁻¹ : Fˣ) : F)) * uSL (t : F)) *
        (uSL (1 : F) * vSL (-1) * uSL (1 : F))⁻¹ := by
  apply SL2_ext <;>
    simp [coe_uSL, coe_vSL, coe_HSL, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem rootGroup_le_G1N (i : Fin (Tag.rank .F4)) {β : Fin (Tag.rank .F4) → ℤ} (hβ : IsRoot .F4 β)
    (h0 : β i = 0) : twistedRootGroup k θ β ≤ G1N k θ i :=
  le_iSup₂_of_le (f := fun β (_ : β ∈ {β | β ∈ (twistedDatum k θ).roots ∧ wtN i β = 0}) =>
    twistedRootGroup k θ β) β ⟨(mem_roots_iff k θ).2 hβ, h0⟩ le_rfl

/-- the rank-one torus of a node `≠ i` lies in `G1N i` -/
theorem tt_mem_G1N (i j : Fin (Tag.rank .F4)) (hj : fnode j ≠ i) (t : (Apar θ j)ˣ) :
    tt hθ j t ∈ G1N k θ i := by
  have hs : (Pi.single (fnode j) 1 : Fin (Tag.rank .F4) → ℤ) i = 0 :=
    Pi.single_eq_of_ne (Ne.symm hj) _
  have hX : ∀ c, xx hθ j c ∈ G1N k θ i := fun c =>
    rootGroup_le_G1N i (IsRoot.basis _) hs (A.xx_mem_root hθ j c)
  have hY : ∀ c, yy hθ j c ∈ G1N k θ i := fun c =>
    rootGroup_le_G1N i (IsRoot.neg (IsRoot.basis _)) (by rw [Pi.neg_apply, hs, neg_zero])
      (A.yy_mem_root hθ j c)
  unfold tt
  rw [HSL_eq_W]
  simp only [map_mul, map_inv]
  exact mul_mem (mul_mem (mul_mem (hX _) (hY _)) (hX _))
    (inv_mem (mul_mem (mul_mem (hX _) (hY _)) (hX _)))

/-- the unit `ν^n` of the fixed field -/
@[expose] def fx (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν) (n : ℤ) : (fixedFieldE6 θ)ˣ :=
  Units.mk0 ⟨((ν ^ n : kˣ) : k), (mem_fixedFieldE6 θ).2 (by
    have := congrArg Units.val (show Units.map (θ : k →* k) (ν ^ n) = ν ^ n by
      rw [map_zpow, hν])
    simpa using this)⟩ (fun h => (ν ^ n).ne_zero (congrArg Subtype.val h))

theorem map_fx (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν) (n : ℤ) :
    Units.map (fixedFieldE6 θ).subtype.toMonoidHom (fx ν hν n) = ν ^ n :=
  Units.ext rfl

/-- `fx` at the `Apar` types of nodes `3` and `2` -/
@[expose] def fx3 (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν) (n : ℤ) :
    (Apar θ ⟨3, by decide⟩)ˣ := fx ν hν n

@[expose] def fx2 (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν) (n : ℤ) :
    (Apar θ ⟨2, by decide⟩)ˣ := fx ν hν n

theorem map_fx3 (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν) (n : ℤ) :
    Units.map (fixedFieldE6 θ).subtype.toMonoidHom (fx3 ν hν n) = ν ^ n := map_fx ν hν n

theorem map_fx2 (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν) (n : ℤ) :
    Units.map (fixedFieldE6 θ).subtype.toMonoidHom (fx2 ν hν n) = ν ^ n := map_fx ν hν n

theorem tt3_val (s : (Apar θ ⟨3, by decide⟩)ˣ) :
    (tt hθ ⟨3, by decide⟩ s : e6Data_valid.minGroup k) =
      e6Data_valid.hm k (nd 1) (Units.map (fixedFieldE6 θ).subtype.toMonoidHom s) :=
  slFixed_HSL (θ := θ) (a := nd 1) (by decide) s

theorem tt2_val (s : (Apar θ ⟨2, by decide⟩)ˣ) :
    (tt hθ ⟨2, by decide⟩ s : e6Data_valid.minGroup k) =
      e6Data_valid.hm k (nd 3) (Units.map (fixedFieldE6 θ).subtype.toMonoidHom s) :=
  slFixed_HSL (θ := θ) (a := nd 3) (by decide) s

@[expose] def ofK1 (u : kˣ) : (Apar θ ⟨1, by decide⟩)ˣ := u
@[expose] def ofK0 (u : kˣ) : (Apar θ ⟨0, by decide⟩)ˣ := u

theorem tt1_val (u : kˣ) :
    (tt hθ ⟨1, by decide⟩ (ofK1 u) : e6Data_valid.minGroup k) =
      e6Data_valid.hm k (nd 2) u * e6Data_valid.hm k (nd 4) (Units.map (θ : k →* k) u) :=
  slOrbit_HSL hθ (Or.inl ⟨rfl, rfl⟩) u

theorem tt0_val (u : kˣ) :
    (tt hθ ⟨0, by decide⟩ (ofK0 u) : e6Data_valid.minGroup k) =
      e6Data_valid.hm k (nd 0) u * e6Data_valid.hm k (nd 5) (Units.map (θ : k →* k) u) :=
  slOrbit_HSL hθ (Or.inr ⟨rfl, rfl⟩) u

theorem z0_factor (μ : kˣ) (hμ : Units.map (θ : k →* k) μ = μ) (z : fixedGroup k θ)
    (hz : (z : e6Data_valid.minGroup k) = HL (levList0 μ)) :
    z = tt hθ ⟨3, by decide⟩ (fx3 μ hμ 2) * tt hθ ⟨2, by decide⟩ (fx2 μ hμ 3) *
      tt hθ ⟨1, by decide⟩ (ofK1 (μ ^ (2 : ℤ))) * tt hθ ⟨0, by decide⟩ (ofK0 μ) := by
  apply Subtype.ext
  rw [hz]
  simp only [Subgroup.coe_mul]
  rw [tt3_val hθ, tt2_val hθ, tt1_val hθ, tt0_val hθ, map_fx3, map_fx2, map_zpow, hμ]
  simp only [HL, levList0, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    mul_assoc, zpow_one]

/-- **Torus decomposition at node 0**: every torus element is `z^j · D` with `D ∈ G1N (nf 0)`. -/
theorem node0_tor_decomp (ν : kˣ) (hν : Units.map (θ : k →* k) ν = ν) (hν3 : ν ^ 3 = 1)
    (hgen : ∀ s : (fixedFieldE6 θ)ˣ, s = 1 ∨
      Units.map (fixedFieldE6 θ).subtype.toMonoidHom s = ν ∨
      Units.map (fixedFieldE6 θ).subtype.toMonoidHom s = ν ^ 2) :
    ∃ z : fixedGroup k θ, (z : e6Data_valid.minGroup k) = HL (levList0 ν) ∧
      ∀ T ∈ Tor hθ, ∃ j : ℤ, ∃ D ∈ G1N k θ (nf 0), T = z ^ j * D := by
  obtain ⟨z, hz, hzH, hzx, hn⟩ := exists_central0 hθ ν hν
  refine ⟨z, hz, ?_⟩
  have hcent : ∀ D ∈ G1N k θ (nf 0), z * D = D * z := by
    have hle : G1N k θ (nf 0) ≤ Subgroup.centralizer ({z} : Set (fixedGroup k θ)) := by
      refine iSup₂_le fun β hβ x hx => ?_
      rw [Subgroup.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff.1 hg]
      exact z_comm_root0' hzx ((mem_roots_iff k θ).1 hβ.1) hβ.2 hx
    intro D hD
    exact Subgroup.mem_centralizer_iff.1 (hle hD) z rfl
  -- `z^2 = z(ν²)` factors through the rank-one tori
  have hν2 : Units.map (θ : k →* k) (ν ^ (2 : ℤ)) = ν ^ (2 : ℤ) := by rw [map_zpow, hν]
  obtain ⟨z2, hz2, -, -, -⟩ := exists_central0 hθ (ν ^ (2 : ℤ)) hν2
  have hzz : z2 = z ^ 2 := by
    apply Subtype.ext
    rw [hz2, Subgroup.coe_pow, hz, HL_pow]
    have := levList0_pow ν 2
    simp only [zpow_ofNat] at *
    rw [this]
  have hfac := z0_factor hθ (ν ^ (2 : ℤ)) hν2 z2 hz2
  set a1 := tt hθ ⟨3, by decide⟩ (fx3 (ν ^ (2 : ℤ)) hν2 2)
  set a3 := tt hθ ⟨2, by decide⟩ (fx2 (ν ^ (2 : ℤ)) hν2 3)
  set a2 := tt hθ ⟨1, by decide⟩ (ofK1 ((ν ^ (2 : ℤ)) ^ (2 : ℤ)))
  set a0 := tt hθ ⟨0, by decide⟩ (ofK0 (ν ^ (2 : ℤ)))
  have h3 : a3 ∈ G1N k θ (nf 0) := tt_mem_G1N hθ (nf 0) ⟨2, by decide⟩ (by decide) _
  have h2 : a2 ∈ G1N k θ (nf 0) := tt_mem_G1N hθ (nf 0) ⟨1, by decide⟩ (by decide) _
  have h0 : a0 ∈ G1N k θ (nf 0) := tt_mem_G1N hθ (nf 0) ⟨0, by decide⟩ (by decide) _
  have ha1 : a1 = z ^ 2 * a0⁻¹ * a2⁻¹ * a3⁻¹ := by
    rw [← hzz]
    conv_lhs => rw [show a1 = (a1 * a3 * a2 * a0) * a0⁻¹ * a2⁻¹ * a3⁻¹ by group]
    rw [← hfac]
  have hν4 : ν ^ (4 : ℤ) = ν := by
    have h3' : ν ^ (3 : ℤ) = 1 := by simpa using hν3
    calc ν ^ (4 : ℤ) = ν ^ ((3 : ℤ) + 1) := by norm_num
      _ = ν ^ (3 : ℤ) * ν := zpow_add_one ν 3
      _ = ν := by rw [h3', one_mul]
  have hs1val : Units.map (fixedFieldE6 θ).subtype.toMonoidHom (fx3 (ν ^ (2 : ℤ)) hν2 2) = ν := by
    rw [map_fx3, ← zpow_mul]; simpa using hν4
  have hinj : Function.Injective (Units.map (fixedFieldE6 θ).subtype.toMonoidHom) :=
    Units.map_injective (Subtype.val_injective)
  have hS : Tor hθ ≤ Subgroup.zpowers z ⊔ G1N k θ (nf 0) := by
    refine iSup_le fun j => (Subgroup.closure_le _).2 ?_
    rintro _ ⟨t, rfl⟩
    match j, t with
    | ⟨0, _⟩, t => exact Subgroup.mem_sup_right (tt_mem_G1N hθ (nf 0) ⟨0, by decide⟩ (by decide) t)
    | ⟨1, _⟩, t => exact Subgroup.mem_sup_right (tt_mem_G1N hθ (nf 0) ⟨1, by decide⟩ (by decide) t)
    | ⟨2, _⟩, t => exact Subgroup.mem_sup_right (tt_mem_G1N hθ (nf 0) ⟨2, by decide⟩ (by decide) t)
    | ⟨3, _⟩, t =>
      have ha1S : a1 ∈ Subgroup.zpowers z ⊔ G1N k θ (nf 0) := by
        rw [ha1]
        refine mul_mem (mul_mem (mul_mem (Subgroup.mem_sup_left ?_) ?_) ?_) ?_
        · exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) 2
        · exact Subgroup.mem_sup_right (inv_mem h0)
        · exact Subgroup.mem_sup_right (inv_mem h2)
        · exact Subgroup.mem_sup_right (inv_mem h3)
      rcases hgen t with rfl | h1 | h2'
      · show tt hθ ⟨3, by decide⟩ 1 ∈ Subgroup.zpowers z ⊔ G1N k θ (nf 0)
        rw [tt_one]; exact one_mem _
      · have : t = fx3 (ν ^ (2 : ℤ)) hν2 2 := hinj (h1.trans hs1val.symm)
        rw [this]; exact ha1S
      · have hv1 : (Units.val (fx3 (ν ^ (2 : ℤ)) hν2 2) : fixedFieldE6 θ).val = (ν : k) :=
          congrArg Units.val hs1val
        have hvt : (Units.val t : fixedFieldE6 θ).val = (ν : k) ^ 2 := by
          have := congrArg Units.val h2'
          rw [Units.val_pow_eq_pow_val] at this
          exact this
        have : t = fx3 (ν ^ (2 : ℤ)) hν2 2 * fx3 (ν ^ (2 : ℤ)) hν2 2 :=
          Units.ext (Subtype.ext (by
            show (Units.val t : fixedFieldE6 θ).val = _ * _
            rw [hvt, hv1, sq]))
        rw [this, tt_mul]; exact mul_mem ha1S ha1S
  have hnorm : Subgroup.zpowers z ≤ Subgroup.normalizer (G1N k θ (nf 0) : Set (fixedGroup k θ)) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      rw [show z * h * z⁻¹ = h by rw [hcent h hh]; group]; exact hh
    · intro hh
      have hc : z * (z * h * z⁻¹) = (z * h * z⁻¹) * z := (hcent _ hh)
      have : z * h * z⁻¹ = h := by
        have h2 : z⁻¹ * (z * h * z⁻¹) * z = z * h * z⁻¹ := by
          calc z⁻¹ * (z * h * z⁻¹) * z = z⁻¹ * ((z * h * z⁻¹) * z) := mul_assoc _ _ _
            _ = z⁻¹ * (z * (z * h * z⁻¹)) := by rw [← hc]
            _ = z * h * z⁻¹ := inv_mul_cancel_left _ _
        have h3 : z⁻¹ * (z * h * z⁻¹) * z = h := by group
        rw [← h2, h3]
      rw [this] at hh
      exact hh
  intro T hT
  have hTS := hS hT
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm, Set.mem_mul] at hTS
  obtain ⟨a, ha, D, hD, rfl⟩ := hTS
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  exact ⟨j, D, hD, rfl⟩

/-- the hypotheses of `node0_tor_decomp` at `q = 4` -/
theorem node0_hyp (hk : Nat.card k = 4 ^ 2) (hFr : ∀ c, θ c = c ^ 4) :
    ∃ ν : kˣ, Units.map (θ : k →* k) ν = ν ∧ ν ≠ 1 ∧ ν ^ 2 ≠ 1 ∧ ν ^ 3 = 1 ∧
      ∀ s : (fixedFieldE6 θ)ˣ, s = 1 ∨
        Units.map (fixedFieldE6 θ).subtype.toMonoidHom s = ν ∨
        Units.map (fixedFieldE6 θ).subtype.toMonoidHom s = ν ^ 2 := by
  obtain ⟨g, hg⟩ := exists_generator_ord (q := 4) hk
  have hg15 : orderOf g = 15 := by rw [hg]; norm_num
  have hgp : g ^ 15 = 1 := by rw [← hg15]; exact pow_orderOf_eq_one g
  have hzp : ∀ w : kˣ, ∃ m : ℤ, g ^ m = w := by
    have htop : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hg, Nat.card_units, hk]
    intro w
    have : w ∈ Subgroup.zpowers g := by rw [htop]; exact Subgroup.mem_top w
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 this
    exact ⟨m, hm⟩
  have hν3 : (g ^ 5) ^ 3 = 1 := by rw [← pow_mul]; exact hgp
  refine ⟨g ^ 5, ?_, ?_, ?_, hν3, ?_⟩
  · apply Units.ext
    simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_pow_eq_pow_val]
    rw [hFr, ← pow_mul]
    have : (g : k) ^ 15 = 1 := by
      have := congrArg Units.val hgp
      simpa using this
    calc (g : k) ^ (5 * 4) = (g : k) ^ 15 * (g : k) ^ 5 := by rw [← pow_add]
      _ = (g : k) ^ 5 := by rw [this, one_mul]
  · intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hg15] at this; omega
  · intro h
    have := orderOf_dvd_of_pow_eq_one (show g ^ 10 = 1 from by
      calc g ^ 10 = (g ^ 5) ^ 2 := by rw [← pow_mul]
        _ = 1 := h)
    rw [hg15] at this; omega
  · intro s
    set w : kˣ := Units.map (fixedFieldE6 θ).subtype.toMonoidHom s with hw
    have hfix : (θ (w : k)) = (w : k) := s.1.2
    have hw3 : w ^ 3 = 1 := by
      apply Units.ext
      have h4 : (w : k) ^ 4 = (w : k) := by rw [← hFr]; exact hfix
      have hne : (w : k) ≠ 0 := w.ne_zero
      have : (w : k) * ((w : k) ^ 3 - 1) = 0 := by
        calc (w : k) * ((w : k) ^ 3 - 1) = (w : k) ^ 4 - (w : k) := by ring
          _ = 0 := by rw [h4]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hne
      · simpa [sub_eq_zero] using h
    obtain ⟨m, hm⟩ := hzp w
    have h3m : g ^ (m * 3) = 1 := by
      rw [zpow_mul]
      have : (g ^ m) ^ 3 = 1 := by rw [hm]; exact hw3
      simpa using this
    have hd : (15 : ℤ) ∣ m * 3 := by
      have := orderOf_dvd_iff_zpow_eq_one.2 h3m
      rw [hg15] at this; exact_mod_cast this
    obtain ⟨j, hj⟩ : ∃ j : ℤ, m = 5 * j := ⟨m / 5, by omega⟩
    have hwj : w = (g ^ 5) ^ j := by
      rw [← hm, hj, zpow_mul]; norm_num
    have hred : w = (g ^ 5) ^ (j % 3) := by
      rw [hwj]; exact zpow_eq_zpow_emod j (by exact_mod_cast hν3)
    have hjc : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hjc with h0 | h1 | h2
    · left
      have : w = 1 := by rw [hred, h0]; simp
      have h' := congrArg Units.val this
      exact Units.ext (Subtype.ext h')
    · right; left
      rw [hred, h1]; simp
    · right; right
      rw [hred, h2]; norm_num

end CFSG.LeanEval.Ore.TwistedE6Core

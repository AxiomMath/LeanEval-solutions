module

public import LeanEval.FiveTransitive.G2C3Card
public import LeanEval.FiveTransitive.G2C3Good2
public import LeanEval.FiveTransitive.G2C3Irr2
public import CFSG.HardMathSupport.Seitz.G2Anisotropic.ExceptionsTransport.OddSplitGenerationFinal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open CFSG.HardMathSupport.Seitz.G2Anisotropic.ExceptionsTransport CFSG.LieType.Chevalley.ExceptionalCover
open scoped commutatorElement

namespace G2C3

variable {F : Type} [Field F] [CharP F 3] [Fintype F]

/-- The Levi root group `x_a(c)` inside the adjoint group. -/
@[expose] noncomputable def ha (F : Type) [Field F] (c : F) : adjointGroup Tag.G2 F :=
  pinG F gR (Multiplicative.ofAdd c)

theorem coe_ha (c : F) : ((ha F c : adjointGroup Tag.G2 F) : ModGL Tag.G2 F) = pinnedX Tag.G2 F gR c := rfl

theorem h3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3

theorem ha_X0 (c s : F) :
    ha F c * (g2HD F).X 0 s * (ha F c)⁻¹ =
      (g2HD F).X 1 (-(c * s)) * (g2HD F).X 2 (c ^ 2 * s) * (g2HD F).X 3 (c ^ 3 * s) *
        (g2HD F).Zc (2 * c ^ 3 * s ^ 2) * (g2HD F).X 0 s := by
  refine Subtype.ext ?_
  have h := comm_r_a (K := F) c s
  rw [commutatorElement_def, pinnedX_neg, pinnedX_neg] at h
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_ha, coe_X, coe_Zc]
  rw [g2Rad_0, g2Rad_1, g2Rad_2, g2Rad_3, g2Rho_eq]
  have e : pinnedX Tag.G2 F gR c * pinnedX Tag.G2 F gA s * (pinnedX Tag.G2 F gR c)⁻¹ =
      (pinnedX Tag.G2 F gR c * pinnedX Tag.G2 F gA s * (pinnedX Tag.G2 F gR c)⁻¹ *
        (pinnedX Tag.G2 F gA s)⁻¹) * pinnedX Tag.G2 F gA s := by group
  rw [e, pinnedX_neg, pinnedX_neg, h]
  simp only [mul_assoc]

theorem ha_X1 (c s : F) :
    ha F c * (g2HD F).X 1 s * (ha F c)⁻¹ =
      (g2HD F).X 2 (-(2 * c * s)) * (g2HD F).Zc (-(3 * c * s ^ 2)) *
        (g2HD F).X 3 (-(3 * c ^ 2 * s)) * (g2HD F).X 1 s := by
  refine Subtype.ext ?_
  have h := comm_r_u (K := F) c s
  rw [commutatorElement_def, pinnedX_neg, pinnedX_neg] at h
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_ha, coe_X, coe_Zc]
  rw [g2Rad_1, g2Rad_2, g2Rad_3, g2Rho_eq]
  have e : pinnedX Tag.G2 F gR c * pinnedX Tag.G2 F gU s * (pinnedX Tag.G2 F gR c)⁻¹ =
      (pinnedX Tag.G2 F gR c * pinnedX Tag.G2 F gU s * (pinnedX Tag.G2 F gR c)⁻¹ *
        (pinnedX Tag.G2 F gU s)⁻¹) * pinnedX Tag.G2 F gU s := by group
  rw [e, pinnedX_neg, pinnedX_neg, h]
  simp only [mul_assoc]

theorem ha_X2 (c s : F) :
    ha F c * (g2HD F).X 2 s * (ha F c)⁻¹ = (g2HD F).X 3 (3 * c * s) * (g2HD F).X 2 s := by
  refine Subtype.ext ?_
  have h := comm_r_v (K := F) c s
  rw [commutatorElement_def, pinnedX_neg, pinnedX_neg] at h
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_ha, coe_X]
  rw [g2Rad_2, g2Rad_3]
  have e : pinnedX Tag.G2 F gR c * pinnedX Tag.G2 F gV s * (pinnedX Tag.G2 F gR c)⁻¹ =
      (pinnedX Tag.G2 F gR c * pinnedX Tag.G2 F gV s * (pinnedX Tag.G2 F gR c)⁻¹ *
        (pinnedX Tag.G2 F gV s)⁻¹) * pinnedX Tag.G2 F gV s := by group
  rw [e, pinnedX_neg, pinnedX_neg, h]

theorem ha_X3 (c s : F) : ha F c * (g2HD F).X 3 s * (ha F c)⁻¹ = (g2HD F).X 3 s := by
  refine Subtype.ext ?_
  have h := (commute_r_b (K := F) c s).eq
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_ha, coe_X]
  rw [g2Rad_3]
  exact mul_inv_eq_iff_eq_mul.2 h

theorem ha_Zc (c s : F) : ha F c * (g2HD F).Zc s * (ha F c)⁻¹ = (g2HD F).Zc s := by
  refine Subtype.ext ?_
  have h := (commute_r_c (K := F) c s).eq
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_ha, coe_Zc]
  rw [g2Rho_eq]
  exact mul_inv_eq_iff_eq_mul.2 h

/-- Injectivity of `ι` for the `G2` data. -/
theorem g2inj : Function.Injective (g2HD F).ι := (g2HD F).ι_injective card_Ez

theorem prf_five {a b c d e : adjointGroup Tag.G2 F}
    (ha : a ∈ (g2HD F).Ez) (hb : b ∈ (g2HD F).Ez) (hc : c ∈ (g2HD F).Ez) (hd : d ∈ (g2HD F).Ez)
    (he : e ∈ (g2HD F).Ez) :
    (g2HD F).prf (a * b * c * d * e) = (g2HD F).prf a + (g2HD F).prf b + (g2HD F).prf c +
      (g2HD F).prf d + (g2HD F).prf e := by
  have hab := (g2HD F).Ez.mul_mem ha hb
  have habc := (g2HD F).Ez.mul_mem hab hc
  have habcd := (g2HD F).Ez.mul_mem habc hd
  rw [HD.prf_mul g2inj habcd he, HD.prf_mul g2inj habc hd, HD.prf_mul g2inj hab hc,
    HD.prf_mul g2inj ha hb]

theorem ha_good (c : F) : (g2HD F).Good (ha F c) (AddMonoidHom.id F) (AddMonoidHom.id F)
    (AddMonoidHom.mulLeft (1 * c ^ 3)) 0 := by
  have hZ : ∀ s : F, (g2HD F).Zc s ∈ (g2HD F).Az := fun s => (g2HD F).Zc_mem_Az s
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ⟨s, ha_Zc c s⟩⟩
  · have hy : ha F c * (g2HD F).X 0 s * (ha F c)⁻¹ ∈ (g2HD F).Ez := by
      rw [ha_X0]
      exact (g2HD F).Ez.mul_mem ((g2HD F).Ez.mul_mem ((g2HD F).Ez.mul_mem
        ((g2HD F).Ez.mul_mem ((g2HD F).Az_le_Ez (HD.X1_mem _)) ((g2HD F).Az_le_Ez (HD.X2_mem _)))
        (HD.X3_mem _)) ((g2HD F).Az_le_Ez (hZ _))) (HD.X0_mem _)
    have hp : (g2HD F).prf (ha F c * (g2HD F).X 0 s * (ha F c)⁻¹) = (s, c ^ 3 * s) := by
      rw [ha_X0, prf_five ((g2HD F).Az_le_Ez (HD.X1_mem _)) ((g2HD F).Az_le_Ez (HD.X2_mem _))
        (HD.X3_mem _) ((g2HD F).Az_le_Ez (hZ _)) (HD.X0_mem _),
        HD.prf_Az g2inj (HD.X1_mem _), HD.prf_Az g2inj (HD.X2_mem _), HD.prf_Az g2inj (hZ _),
        HD.prf_X3 g2inj, HD.prf_X0 g2inj]
      ext <;> simp
    obtain ⟨e, he, hye⟩ := HD.exists_Az_form g2inj hy
    refine ⟨e, he, ?_⟩
    rw [hye, hp]
    simp
  · refine ⟨1, (g2HD F).Az.one_mem, ?_⟩
    rw [ha_X3]
    simp [HD.X_zero]
  · rw [ha_X1]
    have e1 : -(3 * c ^ 2 * s) = 0 := by rw [h3]; ring
    rw [e1, HD.X_zero, mul_one]
    exact (g2HD F).Az.mul_mem ((g2HD F).Az.mul_mem (HD.X2_mem _) (hZ _)) (HD.X1_mem _)
  · rw [ha_X2]
    have e1 : 3 * c * s = 0 := by rw [h3]; ring
    rw [e1, HD.X_zero, one_mul]
    exact HD.X2_mem _

/-- The Levi `SL₂` of the short simple root, inside the adjoint group. -/
@[expose] noncomputable def Θ (F : Type) [Field F] : Matrix.SpecialLinearGroup (Fin 2) F →* adjointGroup Tag.G2 F :=
  (simpleRootSL2 .G2 F iR).codRestrict (adjointGroup Tag.G2 F) (simpleRootSL2_mem_adjointGroup iR)

theorem coe_Θ (A : Matrix.SpecialLinearGroup (Fin 2) F) :
    ((Θ F A : adjointGroup Tag.G2 F) : ModGL Tag.G2 F) = simpleRootSL2 .G2 F iR A := rfl

theorem Θ_tU (c : F) : Θ F (SL2.tU c) = ha F c := by
  refine Subtype.ext ?_
  rw [coe_Θ, coe_ha]
  have : SL2.tU c = uSL c := rfl
  rw [this, simpleRootSL2_uSL, xUnit_iR]

/-- The Weyl element of the short simple root. -/
@[expose] noncomputable def Nw (F : Type) [Field F] : adjointGroup Tag.G2 F :=
  Θ F (SL2.tU 1 * SL2.tL (-1) * SL2.tU 1)

theorem coe_Nw : ((Nw F : adjointGroup Tag.G2 F) : ModGL Tag.G2 F) = weylElt .G2 F iR 1 := by
  rw [Nw, coe_Θ, map_mul, map_mul]
  have h1 : SL2.tU (1 : F) = uSL 1 := rfl
  have h2 : SL2.tL (-1 : F) = vSL (-1) := rfl
  rw [h1, h2, simpleRootSL2_uSL, simpleRootSL2_vSL, weylElt_one_eq]

theorem Nw_X0 (s : F) : Nw F * (g2HD F).X 0 s * (Nw F)⁻¹ = (g2HD F).X 3 s := by
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_Nw, coe_X]
  rw [g2Rad_0, g2Rad_3]
  exact nR_a s

theorem Nw_X3 (s : F) : Nw F * (g2HD F).X 3 s * (Nw F)⁻¹ = (g2HD F).X 0 (-s) := by
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_Nw, coe_X]
  rw [g2Rad_0, g2Rad_3]
  exact nR_b s

theorem Nw_X1 (s : F) : Nw F * (g2HD F).X 1 s * (Nw F)⁻¹ = (g2HD F).X 2 s := by
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_Nw, coe_X]
  rw [g2Rad_1, g2Rad_2]
  exact nR_u s

theorem Nw_X2 (s : F) : Nw F * (g2HD F).X 2 s * (Nw F)⁻¹ = (g2HD F).X 1 (-s) := by
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_Nw, coe_X]
  rw [g2Rad_1, g2Rad_2]
  exact nR_v s

theorem Nw_Zc (s : F) : Nw F * (g2HD F).Zc s * (Nw F)⁻¹ = (g2HD F).Zc s := by
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_Nw, coe_Zc]
  rw [g2Rho_eq]
  exact nR_c s

theorem Nw_good : (g2HD F).Good (Nw F) 0 0 (AddMonoidHom.id F) (-AddMonoidHom.id F) := by
  refine ⟨fun a => ⟨1, (g2HD F).Az.one_mem, ?_⟩, fun b => ⟨1, (g2HD F).Az.one_mem, ?_⟩,
    fun a => ?_, fun a => ?_, fun c => ⟨c, Nw_Zc c⟩⟩
  · rw [Nw_X0]; simp [HD.X_zero]
  · rw [Nw_X3]; simp [HD.X_zero]
  · rw [Nw_X1]; exact HD.X2_mem _
  · rw [Nw_X2]; exact HD.X1_mem _

theorem Nw_inv_good : (g2HD F).Good (Nw F)⁻¹ 0 0 (-AddMonoidHom.id F) (AddMonoidHom.id F) := by
  have inv_of : ∀ x y : adjointGroup Tag.G2 F, Nw F * x * (Nw F)⁻¹ = y → (Nw F)⁻¹ * y * Nw F = x :=
    fun x y h => by rw [← h]; group
  refine ⟨fun a => ⟨1, (g2HD F).Az.one_mem, ?_⟩, fun b => ⟨1, (g2HD F).Az.one_mem, ?_⟩,
    fun a => ?_, fun a => ?_, fun c => ⟨c, ?_⟩⟩
  · have := inv_of _ _ (Nw_X3 (-a))
    rw [neg_neg] at this
    rw [inv_inv, this]; simp [HD.X_zero]
  · have := inv_of _ _ (Nw_X0 b)
    rw [inv_inv, this]; simp [HD.X_zero]
  · have := inv_of _ _ (Nw_X2 (-a))
    rw [neg_neg] at this
    rw [inv_inv, this]; exact HD.X2_mem _
  · have := inv_of _ _ (Nw_X1 a)
    rw [inv_inv, this]; exact HD.X1_mem _
  · rw [inv_inv]; exact inv_of _ _ (Nw_Zc c)

theorem tL_mul_W (c : F) :
    SL2.tL c * (SL2.tU 1 * SL2.tL (-1) * SL2.tU 1) =
      (SL2.tU 1 * SL2.tL (-1) * SL2.tU 1) * SL2.tU (-c) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SL2.tL, SL2.tU, Matrix.mul_apply, Fin.sum_univ_two]

theorem Θ_tL (c : F) : Θ F (SL2.tL c) = Nw F * ha F (-c) * (Nw F)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, Nw, ← Θ_tU (-c), ← map_mul, ← map_mul, tL_mul_W]

theorem tL_good (c : F) : (g2HD F).Good (Θ F (SL2.tL c)) (AddMonoidHom.id F) (AddMonoidHom.id F) 0
    (AddMonoidHom.mulLeft (1 * c ^ 3)) := by
  have h2 := ((Nw_good (F := F)).good2 g2inj).mul (((ha_good (-c)).good2 g2inj).mul
    ((Nw_inv_good (F := F)).good2 g2inj))
  rw [← mul_assoc] at h2
  rw [Θ_tL]
  refine HD.Good2.toGood (hinj := g2inj) ?_ (fun s => ⟨s, ?_⟩)
  · convert h2 using 1
    refine AddMonoidHom.ext fun v => ?_
    simp only [HD.Tmap_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, AddMonoidHom.zero_apply,
      AddMonoidHom.coe_mulLeft, AddMonoidHom.neg_apply]
    ext <;> simp <;> ring
  · have h1 := ha_Zc (-c) s
    have h2 := Nw_Zc (F := F) s
    have : Nw F * ha F (-c) * (Nw F)⁻¹ * (g2HD F).Zc s * (Nw F * ha F (-c) * (Nw F)⁻¹)⁻¹ =
        Nw F * (ha F (-c) * ((Nw F)⁻¹ * (g2HD F).Zc s * Nw F) * (ha F (-c))⁻¹) * (Nw F)⁻¹ := by group
    rw [this]
    have h3 : (Nw F)⁻¹ * (g2HD F).Zc s * Nw F = (g2HD F).Zc s := by
      have e := mul_inv_eq_iff_eq_mul.1 h2
      calc (Nw F)⁻¹ * (g2HD F).Zc s * Nw F = (Nw F)⁻¹ * ((g2HD F).Zc s * Nw F) := mul_assoc _ _ _
        _ = (Nw F)⁻¹ * (Nw F * (g2HD F).Zc s) := by rw [e]
        _ = (g2HD F).Zc s := by group
    rw [h3, h1, h2]

theorem tL_Zc (c s : F) : Θ F (SL2.tL c) * (g2HD F).Zc s * (Θ F (SL2.tL c))⁻¹ = (g2HD F).Zc s := by
  rw [Θ_tL]
  have h1 := ha_Zc (-c) s
  have h2 := Nw_Zc (F := F) s
  have : Nw F * ha F (-c) * (Nw F)⁻¹ * (g2HD F).Zc s * (Nw F * ha F (-c) * (Nw F)⁻¹)⁻¹ =
      Nw F * (ha F (-c) * ((Nw F)⁻¹ * (g2HD F).Zc s * Nw F) * (ha F (-c))⁻¹) * (Nw F)⁻¹ := by group
  rw [this]
  have h3 : (Nw F)⁻¹ * (g2HD F).Zc s * Nw F = (g2HD F).Zc s := by
    have e := mul_inv_eq_iff_eq_mul.1 h2
    calc (Nw F)⁻¹ * (g2HD F).Zc s * Nw F = (Nw F)⁻¹ * ((g2HD F).Zc s * Nw F) := mul_assoc _ _ _
      _ = (Nw F)⁻¹ * (Nw F * (g2HD F).Zc s) := by rw [e]
      _ = (g2HD F).Zc s := by group
  rw [h3, h1, h2]

/-- The torus element scaling `x_ρ` by `lam`. -/
@[expose] noncomputable def torK (lam : Fˣ) : adjointGroup Tag.G2 F :=
  ⟨torusVec Tag.G2 F (g2Torus lam), torusVec_mem_adjointGroup _⟩

theorem torK_X (lam : Fˣ) (i : Fin 4) (c : F) :
    torK lam * (g2HD F).X i c * (torK lam)⁻¹ =
      (g2HD F).X i ((rootChar F (g2Rad i) (g2Torus lam) : F) * c) := by
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_X]
  exact torusVec_conj_pinnedX (isRoot_g2Rad i) _ c

theorem torK_Zc (lam : Fˣ) (c : F) :
    torK lam * (g2HD F).Zc c * (torK lam)⁻¹ = (g2HD F).Zc ((lam : F) * c) := by
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_Zc]
  have := torusVec_conj_pinnedX (K := F) isRoot_g2Rho (g2Torus lam) c
  rw [rootChar_g2Rho] at this
  exact this

/-- The Levi and torus data of `G2` in characteristic `3`. -/
@[expose] noncomputable def g2HC (F : Type) [Field F] [CharP F 3] [Fintype F] : (g2HD F).HC where
  Θ := Θ F
  cu := 1
  cl := 1
  hcu := one_ne_zero
  hcl := one_ne_zero
  hU := fun c => by rw [Θ_tU]; exact ha_good c
  hL := fun c => tL_good c
  hUz := fun c d => by rw [Θ_tU]; exact ha_Zc c d
  hLz := fun c d => tL_Zc c d
  tor := fun lam => ⟨torK lam, fun i => ⟨_, torK_X lam i⟩, torK_Zc lam⟩

end G2C3

end CFSG.Applications.LeanEval.FiveTransitive

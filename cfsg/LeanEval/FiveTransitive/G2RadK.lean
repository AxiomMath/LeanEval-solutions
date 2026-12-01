module

public import LeanEval.FiveTransitive.G2RadGrp
public import LeanEval.FiveTransitive.G2RadField

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.ExceptionalCover

variable (F : Type) [Field F]

/-- The central root group `Z = x_ρ(F)` of the radical, inside the adjoint group. -/
@[expose] noncomputable def zG : Multiplicative F →* adjointGroup Tag.G2 F := pinG F g2Rho

/-- The normaliser of `Z` in the adjoint group. -/
@[expose] noncomputable def KgS : Subgroup (adjointGroup Tag.G2 F) :=
  Subgroup.normalizer (zG F).range

variable {F}

theorem commute_pinG_rad_zG (i : Fin 4) (c d : Multiplicative F) :
    Commute (pinG F (g2Rad i) c) (zG F d) := by
  refine Subtype.ext ?_
  change ((pinG F (g2Rad i) c : adjointGroup Tag.G2 F) : ModGL Tag.G2 F) *
      ((pinG F g2Rho d : adjointGroup Tag.G2 F) : ModGL Tag.G2 F) = _
  rw [coe_pinG, coe_pinG]
  exact pinnedX_comm_of_nil (isRoot_g2Rad i) isRoot_g2Rho (g2Rad_ne_rho i) (g2Rad_ne_neg_rho i)
    (commPairs_g2_rho i) _ _

theorem commute_zG_zG (c d : Multiplicative F) : Commute (zG F c) (zG F d) :=
  by
  show zG F c * zG F d = zG F d * zG F c
  rw [← map_mul, ← map_mul, mul_comm]

theorem mem_KgS_of_commute {g : adjointGroup Tag.G2 F} (hg : ∀ d, Commute g (zG F d)) :
    g ∈ KgS F := by
  rw [KgS, Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨d, rfl⟩
    rw [(hg d).eq, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨d, rfl⟩
  · rintro ⟨d, hd⟩
    have : h = zG F d := by
      calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
        _ = g⁻¹ * zG F d * g := by rw [← hd]
        _ = zG F d := by rw [mul_assoc, (hg d).symm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    exact ⟨d, this.symm⟩

variable (F)

/-- The root groups `x_{(1,i)}(F)` as homomorphisms into `KgS`. -/
@[expose] noncomputable def xK (i : Fin 4) : Multiplicative F →* KgS F :=
  (pinG F (g2Rad i)).codRestrict (KgS F) fun c =>
    mem_KgS_of_commute fun d => commute_pinG_rad_zG i c d

/-- The central root group `x_ρ(F)` as a homomorphism into `KgS`. -/
@[expose] noncomputable def zK : Multiplicative F →* KgS F :=
  (zG F).codRestrict (KgS F) fun c => mem_KgS_of_commute fun d => commute_zG_zG c d

variable {F}

theorem coe_xK (i : Fin 4) (c : Multiplicative F) :
    (((xK F i c : KgS F) : adjointGroup Tag.G2 F) : ModGL Tag.G2 F) =
      pinnedX Tag.G2 F (g2Rad i) c.toAdd := rfl

theorem coe_zK (c : Multiplicative F) :
    (((zK F c : KgS F) : adjointGroup Tag.G2 F) : ModGL Tag.G2 F) =
      pinnedX Tag.G2 F g2Rho c.toAdd := rfl

theorem zK_injective : Function.Injective (zK F) := by
  intro c d h
  exact pinG_injective g2Rho (congrArg (fun x : KgS F => (x : adjointGroup Tag.G2 F)) h)

theorem xK_comm (i j : Fin 4) (a b : F) :
    xK F i (Multiplicative.ofAdd a) * xK F j (Multiplicative.ofAdd b) *
        (xK F i (Multiplicative.ofAdd a))⁻¹ * (xK F j (Multiplicative.ofAdd b))⁻¹ =
      if j = g2Par i then zK F (Multiplicative.ofAdd (g2Eps F i * a * b)) else 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  by_cases hj : j = g2Par i
  · subst hj
    rw [if_pos rfl]
    change pinnedX Tag.G2 F (g2Rad i) a * pinnedX Tag.G2 F (g2Rad (g2Par i)) b *
      (pinnedX Tag.G2 F (g2Rad i) a)⁻¹ * (pinnedX Tag.G2 F (g2Rad (g2Par i)) b)⁻¹ = _
    rw [pinnedX_neg, pinnedX_neg]
    exact pinnedX_comm_partner i a b
  · rw [if_neg hj]
    have hcomm : pinnedX Tag.G2 F (g2Rad i) a * pinnedX Tag.G2 F (g2Rad j) b =
        pinnedX Tag.G2 F (g2Rad j) b * pinnedX Tag.G2 F (g2Rad i) a := by
      by_cases hij : i = j
      · subst hij; exact pinnedX_comm_self _ _ _
      · exact pinnedX_comm_of_nil (isRoot_g2Rad i) (isRoot_g2Rad j)
          (fun h => hij (g2Rad_injective h)) (g2Rad_ne_neg _ _)
          (commPairs_g2_nonpartner hij hj) _ _
    change pinnedX Tag.G2 F (g2Rad i) a * pinnedX Tag.G2 F (g2Rad j) b *
      (pinnedX Tag.G2 F (g2Rad i) a)⁻¹ * (pinnedX Tag.G2 F (g2Rad j) b)⁻¹ = 1
    exact mul_inv_eq_one.2 (mul_inv_eq_iff_eq_mul.2 hcomm)

/-- The torus vector scaling the highest-root group by `lam`. -/
@[expose] def g2Torus (lam : Fˣ) : Fin Tag.G2.rank → Fˣ := fun j => if (j : ℕ) = 0 then lam else 1

theorem rootChar_g2Rho (lam : Fˣ) : rootChar F g2Rho (g2Torus lam) = lam := by
  rw [rootChar_apply]
  change (∏ k : Fin 2, g2Torus lam k ^ ∑ j : Fin 2, (Tag.cartan Tag.G2) k j * g2Rho j) = lam
  simp [Fin.prod_univ_two, Fin.sum_univ_two, g2Torus, g2Rho, G2Aux.g2Rho, Tag.cartan]

theorem torus_conj_zG (lam : Fˣ) :
    ∃ k : adjointGroup Tag.G2 F, ∀ c : F,
      k * zG F (Multiplicative.ofAdd c) * k⁻¹ = zG F (Multiplicative.ofAdd ((lam : F) * c)) := by
  refine ⟨⟨torusVec Tag.G2 F (g2Torus lam), torusVec_mem_adjointGroup _⟩, fun c => ?_⟩
  refine Subtype.ext ?_
  change torusVec Tag.G2 F (g2Torus lam) * pinnedX Tag.G2 F g2Rho c *
    (torusVec Tag.G2 F (g2Torus lam))⁻¹ = pinnedX Tag.G2 F g2Rho ((lam : F) * c)
  rw [torusVec_conj_pinnedX isRoot_g2Rho, rootChar_g2Rho]

theorem torus_scaling (lam : Fˣ) :
    ∃ k : KgS F, ∀ c : F,
      k * zK F (Multiplicative.ofAdd c) * k⁻¹ = zK F (Multiplicative.ofAdd ((lam : F) * c)) := by
  obtain ⟨k0, hk0⟩ := torus_conj_zG lam
  have hmem : k0 ∈ KgS F := by
    rw [KgS, Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · rintro ⟨d, rfl⟩
      rw [← ofAdd_toAdd d, hk0]
      exact ⟨_, rfl⟩
    · rintro ⟨d, hd⟩
      have hinv : (lam : F) * ((lam⁻¹ : Fˣ) : F) = 1 := by simp
      have e : k0 * zG F (Multiplicative.ofAdd (((lam⁻¹ : Fˣ) : F) * Multiplicative.toAdd d)) * k0⁻¹
          = k0 * h * k0⁻¹ := by
        rw [hk0, ← mul_assoc, hinv, one_mul, ofAdd_toAdd, hd]
      have := mul_left_cancel (mul_right_cancel e)
      exact ⟨_, this⟩
  refine ⟨⟨k0, hmem⟩, fun c => ?_⟩
  refine Subtype.ext ?_
  exact hk0 c

end CFSG.Applications.LeanEval.FiveTransitive

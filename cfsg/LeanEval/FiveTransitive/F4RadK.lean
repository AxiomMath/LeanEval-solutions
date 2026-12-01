module

public import LeanEval.FiveTransitive.F4RadGrp
public import LeanEval.FiveTransitive.G2RadField

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.ExceptionalCover

variable (F : Type) [Field F]

/-- The central root group `Z = x_ρ(F)` of the radical, inside the adjoint group. -/
@[expose] noncomputable def zF4 : Multiplicative F →* adjointGroup Tag.F4 F := pinF4 F f4Rho

/-- The normaliser of `Z` in the adjoint group. -/
@[expose] noncomputable def KfS : Subgroup (adjointGroup Tag.F4 F) :=
  Subgroup.normalizer (zF4 F).range

variable {F}

theorem commute_pinF4_rad_zF4 (i : Fin 14) (c d : Multiplicative F) :
    Commute (pinF4 F (f4Rad i) c) (zF4 F d) := by
  refine Subtype.ext ?_
  change ((pinF4 F (f4Rad i) c : adjointGroup Tag.F4 F) : ModGL Tag.F4 F) *
      ((pinF4 F f4Rho d : adjointGroup Tag.F4 F) : ModGL Tag.F4 F) = _
  rw [coe_pinF4, coe_pinF4]
  exact pinnedX_comm_of_nil_F4 (isRoot_f4Rad i) isRoot_f4Rho (f4Rad_ne_rho i) (f4Rad_ne_neg_rho i)
    (commPairs_f4_rho i) _ _

theorem commute_zF4_zF4 (c d : Multiplicative F) : Commute (zF4 F c) (zF4 F d) :=
  by
  show zF4 F c * zF4 F d = zF4 F d * zF4 F c
  rw [← map_mul, ← map_mul, mul_comm]

theorem mem_KfS_of_commute {g : adjointGroup Tag.F4 F} (hg : ∀ d, Commute g (zF4 F d)) :
    g ∈ KfS F := by
  rw [KfS, Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨d, rfl⟩
    rw [(hg d).eq, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨d, rfl⟩
  · rintro ⟨d, hd⟩
    have : h = zF4 F d := by
      calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
        _ = g⁻¹ * zF4 F d * g := by rw [← hd]
        _ = zF4 F d := by rw [mul_assoc, (hg d).symm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    exact ⟨d, this.symm⟩

variable (F)

/-- The root groups `x_{(1,i)}(F)` as homomorphisms into `KfS`. -/
@[expose] noncomputable def xKF4 (i : Fin 14) : Multiplicative F →* KfS F :=
  (pinF4 F (f4Rad i)).codRestrict (KfS F) fun c =>
    mem_KfS_of_commute fun d => commute_pinF4_rad_zF4 i c d

/-- The central root group `x_ρ(F)` as a homomorphism into `KfS`. -/
@[expose] noncomputable def zKF4 : Multiplicative F →* KfS F :=
  (zF4 F).codRestrict (KfS F) fun c => mem_KfS_of_commute fun d => commute_zF4_zF4 c d

variable {F}

theorem coe_xKF4 (i : Fin 14) (c : Multiplicative F) :
    (((xKF4 F i c : KfS F) : adjointGroup Tag.F4 F) : ModGL Tag.F4 F) =
      pinnedX Tag.F4 F (f4Rad i) c.toAdd := rfl

theorem coe_zKF4 (c : Multiplicative F) :
    (((zKF4 F c : KfS F) : adjointGroup Tag.F4 F) : ModGL Tag.F4 F) =
      pinnedX Tag.F4 F f4Rho c.toAdd := rfl

theorem zKF4_injective : Function.Injective (zKF4 F) := by
  intro c d h
  have e : ∀ c, (((zKF4 F c : KfS F) : adjointGroup Tag.F4 F)) = zF4 F c := fun _ => rfl
  have h' := congrArg Subtype.val h
  rw [e, e] at h'
  exact pinF4_injective f4Rho h'

theorem xKF4_comm (i j : Fin 14) (a b : F) :
    xKF4 F i (Multiplicative.ofAdd a) * xKF4 F j (Multiplicative.ofAdd b) *
        (xKF4 F i (Multiplicative.ofAdd a))⁻¹ * (xKF4 F j (Multiplicative.ofAdd b))⁻¹ =
      if j = f4Par i then zKF4 F (Multiplicative.ofAdd (f4Eps F i * a * b)) else 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  by_cases hj : j = f4Par i
  · subst hj
    rw [if_pos rfl]
    change pinnedX Tag.F4 F (f4Rad i) a * pinnedX Tag.F4 F (f4Rad (f4Par i)) b *
      (pinnedX Tag.F4 F (f4Rad i) a)⁻¹ * (pinnedX Tag.F4 F (f4Rad (f4Par i)) b)⁻¹ = _
    rw [pinnedX_neg, pinnedX_neg]
    exact pinnedX_comm_partner_F4 i a b
  · rw [if_neg hj]
    have hcomm : pinnedX Tag.F4 F (f4Rad i) a * pinnedX Tag.F4 F (f4Rad j) b =
        pinnedX Tag.F4 F (f4Rad j) b * pinnedX Tag.F4 F (f4Rad i) a := by
      by_cases hij : i = j
      · subst hij; exact pinnedX_comm_self_F4 _ _ _
      · exact pinnedX_comm_of_nil_F4 (isRoot_f4Rad i) (isRoot_f4Rad j)
          (fun h => hij (f4Rad_injective h)) (f4Rad_ne_neg _ _)
          (commPairs_f4_nonpartner hij hj) _ _
    change pinnedX Tag.F4 F (f4Rad i) a * pinnedX Tag.F4 F (f4Rad j) b *
      (pinnedX Tag.F4 F (f4Rad i) a)⁻¹ * (pinnedX Tag.F4 F (f4Rad j) b)⁻¹ = 1
    exact mul_inv_eq_one.2 (mul_inv_eq_iff_eq_mul.2 hcomm)

/-- The torus vector scaling the highest-root group by `lam`. -/
@[expose] def f4Torus (lam : Fˣ) : Fin Tag.F4.rank → Fˣ := fun j => if (j : ℕ) = 0 then lam else 1

theorem rootChar_f4Rho (lam : Fˣ) : rootChar F f4Rho (f4Torus lam) = lam := by
  rw [rootChar_apply]
  change (∏ k : Fin 4, f4Torus lam k ^ ∑ j : Fin 4, (Tag.cartan Tag.F4) k j * f4Rho j) = lam
  simp [Fin.prod_univ_four, Fin.sum_univ_four, f4Torus, f4Rho, F4Aux.f4Rho, Tag.cartan]

theorem torus_conj_zF4 (lam : Fˣ) :
    ∃ k : adjointGroup Tag.F4 F, ∀ c : F,
      k * zF4 F (Multiplicative.ofAdd c) * k⁻¹ = zF4 F (Multiplicative.ofAdd ((lam : F) * c)) := by
  refine ⟨⟨torusVec Tag.F4 F (f4Torus lam), torusVec_mem_adjointGroup _⟩, fun c => ?_⟩
  refine Subtype.ext ?_
  change torusVec Tag.F4 F (f4Torus lam) * pinnedX Tag.F4 F f4Rho c *
    (torusVec Tag.F4 F (f4Torus lam))⁻¹ = pinnedX Tag.F4 F f4Rho ((lam : F) * c)
  rw [torusVec_conj_pinnedX isRoot_f4Rho, rootChar_f4Rho]

theorem torus_scaling_F4 (lam : Fˣ) :
    ∃ k : KfS F, ∀ c : F,
      k * zKF4 F (Multiplicative.ofAdd c) * k⁻¹ = zKF4 F (Multiplicative.ofAdd ((lam : F) * c)) := by
  obtain ⟨k0, hk0⟩ := torus_conj_zF4 lam
  have hmem : k0 ∈ KfS F := by
    rw [KfS, Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · rintro ⟨d, rfl⟩
      rw [← ofAdd_toAdd d, hk0]
      exact ⟨_, rfl⟩
    · rintro ⟨d, hd⟩
      have hinv : (lam : F) * ((lam⁻¹ : Fˣ) : F) = 1 := by simp
      have e : k0 * zF4 F (Multiplicative.ofAdd (((lam⁻¹ : Fˣ) : F) * Multiplicative.toAdd d)) * k0⁻¹
          = k0 * h * k0⁻¹ := by
        rw [hk0, ← mul_assoc, hinv, one_mul, ofAdd_toAdd, hd]
      have := mul_left_cancel (mul_right_cancel e)
      exact ⟨_, this⟩
  refine ⟨⟨k0, hmem⟩, fun c => ?_⟩
  refine Subtype.ext ?_
  exact hk0 c

end CFSG.Applications.LeanEval.FiveTransitive

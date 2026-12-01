module

public import LeanEval.FiveTransitive.SLRadGrp
public import LeanEval.FiveTransitive.G2RadField

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.ExceptionalCover

namespace SLRadData

variable {τ : Tag} (D : SLRadData τ) (F : Type) [Field F]

/-- The central root group `Z = x_ρ(F)` of the radical, inside the adjoint group. -/
@[expose] noncomputable def zG : Multiplicative F →* adjointGroup τ F := slPin τ F D.rho

/-- The normaliser of `Z` in the adjoint group. -/
@[expose] noncomputable def KS : Subgroup (adjointGroup τ F) :=
  Subgroup.normalizer (D.zG F).range

variable {F}

theorem commute_slPin_rad_zG (i : Fin D.n) (c d : Multiplicative F) :
    Commute (slPin τ F (D.rad i) c) (D.zG F d) := by
  refine Subtype.ext ?_
  change ((slPin τ F (D.rad i) c : adjointGroup τ F) : ModGL τ F) *
      ((slPin τ F D.rho d : adjointGroup τ F) : ModGL τ F) = _
  rw [coe_slPin, coe_slPin]
  exact pinnedX_comm_of_nil' (D.isRoot_rad i) D.isRoot_rho (D.rad_ne_rho i) (D.rad_ne_neg_rho i)
    (D.commPairs_rho i) _ _

theorem commute_zG_zG (c d : Multiplicative F) : Commute (D.zG F c) (D.zG F d) := by
  show D.zG F c * D.zG F d = D.zG F d * D.zG F c
  rw [← map_mul, ← map_mul, mul_comm]

theorem mem_KS_of_commute {g : adjointGroup τ F} (hg : ∀ d, Commute g (D.zG F d)) :
    g ∈ D.KS F := by
  rw [KS, Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨d, rfl⟩
    rw [(hg d).eq, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨d, rfl⟩
  · rintro ⟨d, hd⟩
    have : h = D.zG F d := by
      calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
        _ = g⁻¹ * D.zG F d * g := by rw [← hd]
        _ = D.zG F d := by rw [mul_assoc, (hg d).symm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    exact ⟨d, this.symm⟩

variable (F)

/-- The root groups `x_{rad i}(F)` as homomorphisms into `KS`. -/
@[expose] noncomputable def xK (i : Fin D.n) : Multiplicative F →* D.KS F :=
  (slPin τ F (D.rad i)).codRestrict (D.KS F) fun c =>
    D.mem_KS_of_commute fun d => D.commute_slPin_rad_zG i c d

/-- The central root group `x_ρ(F)` as a homomorphism into `KS`. -/
@[expose] noncomputable def zK : Multiplicative F →* D.KS F :=
  (D.zG F).codRestrict (D.KS F) fun c => D.mem_KS_of_commute fun d => D.commute_zG_zG c d

variable {F}

theorem coe_xK (i : Fin D.n) (c : Multiplicative F) :
    (((D.xK F i c : D.KS F) : adjointGroup τ F) : ModGL τ F) =
      pinnedX τ F (D.rad i) c.toAdd := rfl

theorem coe_zK (c : Multiplicative F) :
    (((D.zK F c : D.KS F) : adjointGroup τ F) : ModGL τ F) =
      pinnedX τ F D.rho c.toAdd := rfl

theorem zK_injective : Function.Injective (D.zK F) := by
  intro c d h
  exact slPin_injective D.rho (congrArg (fun x : D.KS F => (x : adjointGroup τ F)) h)

theorem xK_comm (i j : Fin D.n) (a b : F) :
    D.xK F i (Multiplicative.ofAdd a) * D.xK F j (Multiplicative.ofAdd b) *
        (D.xK F i (Multiplicative.ofAdd a))⁻¹ * (D.xK F j (Multiplicative.ofAdd b))⁻¹ =
      if j = D.par i then D.zK F (Multiplicative.ofAdd (D.eps F i * a * b)) else 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  by_cases hj : j = D.par i
  · subst hj
    rw [if_pos rfl]
    change pinnedX τ F (D.rad i) a * pinnedX τ F (D.rad (D.par i)) b *
      (pinnedX τ F (D.rad i) a)⁻¹ * (pinnedX τ F (D.rad (D.par i)) b)⁻¹ = _
    rw [pinnedX_neg, pinnedX_neg]
    exact D.pinnedX_comm_partner i a b
  · rw [if_neg hj]
    have hcomm : pinnedX τ F (D.rad i) a * pinnedX τ F (D.rad j) b =
        pinnedX τ F (D.rad j) b * pinnedX τ F (D.rad i) a := by
      by_cases hij : i = j
      · subst hij; exact pinnedX_comm_self' _ _ _
      · exact pinnedX_comm_of_nil' (D.isRoot_rad i) (D.isRoot_rad j)
          (fun h => hij (D.rad_injective h)) (D.rad_ne_neg _ _)
          (D.commPairs_nonpartner hij hj) _ _
    change pinnedX τ F (D.rad i) a * pinnedX τ F (D.rad j) b *
      (pinnedX τ F (D.rad i) a)⁻¹ * (pinnedX τ F (D.rad j) b)⁻¹ = 1
    exact mul_inv_eq_one.2 (mul_inv_eq_iff_eq_mul.2 hcomm)

/-- The torus vector scaling the highest-root group by `lam`. -/
@[expose] def torus (lam : Fˣ) : Fin τ.rank → Fˣ := fun j => if j = D.k then lam else 1

theorem rootChar_rho (lam : Fˣ) : rootChar F D.rho (D.torus lam) = lam := by
  rw [rootChar_apply]
  change (∏ j : Fin τ.rank, D.torus lam j ^ ∑ l, (Tag.cartan τ) j l * D.rho l) = lam
  simp only [D.cartan_rho]
  rw [Finset.prod_eq_single D.k]
  · simp [torus]
  · intro j _ hj
    simp [hj]
  · simp

theorem torus_conj_zG (lam : Fˣ) :
    ∃ k : adjointGroup τ F, ∀ c : F,
      k * D.zG F (Multiplicative.ofAdd c) * k⁻¹ =
        D.zG F (Multiplicative.ofAdd ((lam : F) * c)) := by
  refine ⟨⟨torusVec τ F (D.torus lam), torusVec_mem_adjointGroup _⟩, fun c => ?_⟩
  refine Subtype.ext ?_
  change torusVec τ F (D.torus lam) * pinnedX τ F D.rho c *
    (torusVec τ F (D.torus lam))⁻¹ = pinnedX τ F D.rho ((lam : F) * c)
  rw [torusVec_conj_pinnedX D.isRoot_rho, D.rootChar_rho]

theorem torus_scaling (lam : Fˣ) :
    ∃ k : D.KS F, ∀ c : F,
      k * D.zK F (Multiplicative.ofAdd c) * k⁻¹ = D.zK F (Multiplicative.ofAdd ((lam : F) * c)) := by
  obtain ⟨k0, hk0⟩ := D.torus_conj_zG lam
  have hmem : k0 ∈ D.KS F := by
    rw [KS, Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · rintro ⟨d, rfl⟩
      rw [← ofAdd_toAdd d, hk0]
      exact ⟨_, rfl⟩
    · rintro ⟨d, hd⟩
      have hinv : (lam : F) * ((lam⁻¹ : Fˣ) : F) = 1 := by simp
      have e : k0 * D.zG F (Multiplicative.ofAdd (((lam⁻¹ : Fˣ) : F) * Multiplicative.toAdd d)) * k0⁻¹
          = k0 * h * k0⁻¹ := by
        rw [hk0, ← mul_assoc, hinv, one_mul, ofAdd_toAdd, hd]
      have := mul_left_cancel (mul_right_cancel e)
      exact ⟨_, this⟩
  refine ⟨⟨k0, hmem⟩, fun c => ?_⟩
  refine Subtype.ext ?_
  exact hk0 c

end SLRadData

end CFSG.Applications.LeanEval.FiveTransitive

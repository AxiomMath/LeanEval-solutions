module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SmallLeviLift
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Bruhat
public import CFSG.ClassicalInvolution.Orders.OrthogonalIndex
public import CFSG.ClassicalGroups.Orthogonal.Derived
public import CFSG.RankThree.OrthogonalInvolutions.Dickson
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Two
import TauCeti.Algebra.Group.Units.Basic

/-!
# Small Levi lemma: constraints coming from `Ω` in odd characteristic (node `qs-o-smalllevi`)

`Ω = ⁅O, O⁆` lies in the kernel of `detSpinorNorm`, which is computed on products of reflections.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.ClassicalInvolution
  CFSG.ClassicalGroups.Orthogonal TauCeti

open scoped commutatorElement

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The linear automorphism of `K^{OI m κ}` of an invertible matrix, as a homomorphism. -/
@[expose] noncomputable def oslvLE : GL (OI m κ) K →* ((OI m κ → K) ≃ₗ[K] (OI m κ → K)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K (OI m κ → K)).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin (n := OI m κ) (R := K)).toMonoidHom

theorem oslvLE_apply (g : GL (OI m κ) K) (v : OI m κ → K) :
    oslvLE g v = (g : Matrix (OI m κ) (OI m κ) K) *ᵥ v := rfl

theorem oslvLE_mem (M₀ : Matrix κ κ K) {g : GL (OI m κ) K} (hg : g ∈ OG m M₀) :
    oslvLE g ∈ TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀) := by
  rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
  intro v
  rw [oslvLE_apply, Qform_apply, Qform_apply]
  exact hg v

theorem oslv_prod_comm (a b : Kˣ × Multiplicative (SquareClassGroup K)) : a * b = b * a :=
  Prod.ext (mul_comm a.1 b.1) (mul_comm a.2 b.2)

section phi
variable [Finite K] [Invertible (2 : K)] (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0)

/-- `detSpinorNorm` on the isometry group. -/
@[expose] noncomputable def oslvPhi : OG m M₀ →* Kˣ × Multiplicative (SquareClassGroup K) :=
  (detSpinorNorm (QuadraticMap.nondegenerate_polar_iff.mp (Qform_nondegenerate M₀ hnd))).comp
    (MonoidHom.codRestrict ((oslvLE (m := m) (κ := κ) (K := K)).comp (OG m M₀).subtype)
      (TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)) (fun g => oslvLE_mem M₀ g.2))

include hnd in
theorem oslv_Phi_OmG {g : GL (OI m κ) K} (hg : g ∈ OmG m M₀) :
    ∃ h : g ∈ OG m M₀, oslvPhi M₀ hnd ⟨g, h⟩ = 1 := by
  have hle : OmG m M₀ ≤ (oslvPhi M₀ hnd).ker.map (OG m M₀).subtype := by
    unfold OmG
    rw [Subgroup.commutator_le]
    intro g₁ h₁ g₂ h₂
    refine ⟨⁅(⟨g₁, h₁⟩ : OG m M₀), ⟨g₂, h₂⟩⁆, ?_, ?_⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.2 (oslv_prod_comm _ _)
    · simp [commutatorElement_def]
  obtain ⟨x, hx, rfl⟩ := hle hg
  exact ⟨x.2, by simpa using hx⟩

theorem oslv_phi_refl_list (hnd : (M₀ + M₀ᵀ).det ≠ 0) :
    ∀ (vs : List (OI m κ → K)), (∀ v ∈ vs, Qf M₀ v ≠ 0) →
      ∃ (hO : (vs.map (reflect (Qform m M₀))).prod ∈
          TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)) (u : Kˣ),
        (u : K) = (vs.map (Qf M₀)).prod ∧
        detSpinorNorm (QuadraticMap.nondegenerate_polar_iff.mp (Qform_nondegenerate M₀ hnd))
          ⟨(vs.map (reflect (Qform m M₀))).prod, hO⟩ =
          ((-1) ^ vs.length, squareClassHom u) := by
  intro vs
  induction vs with
  | nil =>
    intro _
    refine ⟨Subgroup.one_mem _, 1, by simp, ?_⟩
    have : (⟨(([] : List (OI m κ → K)).map (reflect (Qform m M₀))).prod, Subgroup.one_mem _⟩ :
        TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)) = 1 := rfl
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, map_one]
    rw [show (⟨(1 : (OI m κ → K) ≃ₗ[K] (OI m κ → K)), Subgroup.one_mem _⟩ :
        TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)) = 1 from rfl, map_one]
    rfl
  | cons v vs ih =>
    intro hvs
    obtain ⟨hO, u, hu, hΦ⟩ := ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
    have hv : Qf M₀ v ≠ 0 := hvs v (List.mem_cons_self ..)
    have hv' : Qform m M₀ v ≠ 0 := by rwa [Qform_apply]
    letI : Invertible (Qform m M₀ v) := invertibleOfNonzero hv'
    have hR := detSpinorNorm_reflectionOrthogonal
      (QuadraticMap.nondegenerate_polar_iff.mp (Qform_nondegenerate M₀ hnd)) v
    have hRc := coe_reflectionOrthogonal_eq_reflect (Q := Qform m M₀) v
    refine ⟨Subgroup.mul_mem _ (reflect_mem_orthogonalGroup _ v) hO,
      unitOfInvertible (Qform m M₀ v) * u, ?_, ?_⟩
    · simp [hu, Qform_apply]
    · have : (⟨((v :: vs).map (reflect (Qform m M₀))).prod,
          Subgroup.mul_mem _ (reflect_mem_orthogonalGroup _ v) hO⟩ :
          TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)) =
          TauCeti.QuadraticMap.reflectionOrthogonal (Qform m M₀) v *
            ⟨(vs.map (reflect (Qform m M₀))).prod, hO⟩ := by
        apply Subtype.ext
        simp only [List.map_cons, List.prod_cons]
        rw [Subgroup.coe_mul, hRc]
      rw [this, map_mul, hR, hΦ]
      refine Prod.ext ?_ ?_
      · simp [pow_succ, mul_comm]
      · simp [map_mul]

/-- **Odd characteristic constraint.**  An element of `Ω` which is a product of reflections
`r_{v₁} ⋯ r_{v_k}` has `k` even and `∏ Q(v_i)` a square. -/
theorem oslv_refl_OmG (hnd : (M₀ + M₀ᵀ).det ≠ 0) {g : GL (OI m κ) K} (hg : g ∈ OmG m M₀)
    (vs : List (OI m κ → K)) (hvs : ∀ v ∈ vs, Qf M₀ v ≠ 0)
    (hgw : ∀ w, (g : Matrix (OI m κ) (OI m κ) K) *ᵥ w = ((vs.map (reflect (Qform m M₀))).prod) w) :
    (-1 : Kˣ) ^ vs.length = 1 ∧ IsSquare ((vs.map (Qf M₀)).prod) := by
  obtain ⟨hgO, hΦ⟩ := oslv_Phi_OmG M₀ hnd hg
  obtain ⟨hO, u, hu, hΦ'⟩ := oslv_phi_refl_list M₀ hnd vs hvs
  have heq : (⟨oslvLE g, oslvLE_mem M₀ hgO⟩ : TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)) =
      ⟨(vs.map (reflect (Qform m M₀))).prod, hO⟩ := by
    apply Subtype.ext
    ext w : 1
    exact hgw w
  have h1 : detSpinorNorm (QuadraticMap.nondegenerate_polar_iff.mp (Qform_nondegenerate M₀ hnd))
      ⟨(vs.map (reflect (Qform m M₀))).prod, hO⟩ = 1 := by
    rw [← heq]; exact hΦ
  rw [hΦ'] at h1
  have h2 : (-1 : Kˣ) ^ vs.length = 1 := congrArg Prod.fst h1
  have h3 : squareClassHom u = 1 := congrArg Prod.snd h1
  refine ⟨h2, ?_⟩
  have h4 : u ∈ (squareClassHom (K := K)).ker := h3
  rw [ker_squareClassHom, Subgroup.mem_square, ← isSquare_units_val_iff] at h4
  rw [← hu]; exact h4

end phi

section dick
variable (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0)

/-- The Dickson homomorphism on the isometry group. -/
@[expose] noncomputable def oslvDick : OG m M₀ →* Multiplicative (ZMod 2) :=
  (CFSG.RankThree.OrthogonalInvolutions.dicksonHom (Qform m M₀) (Qform_nondegenerate M₀ hnd)).comp
    (MonoidHom.codRestrict ((oslvLE (m := m) (κ := κ) (K := K)).comp (OG m M₀).subtype)
      (TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)) (fun g => oslvLE_mem M₀ g.2))

include hnd in
theorem oslv_dick_OmG {g : GL (OI m κ) K} (hg : g ∈ OmG m M₀) :
    ∃ h : g ∈ OG m M₀, oslvDick M₀ hnd ⟨g, h⟩ = 1 := by
  have hle : OmG m M₀ ≤ (oslvDick M₀ hnd).ker.map (OG m M₀).subtype := by
    unfold OmG
    rw [Subgroup.commutator_le]
    intro g₁ h₁ g₂ h₂
    refine ⟨⁅(⟨g₁, h₁⟩ : OG m M₀), ⟨g₂, h₂⟩⁆, ?_, ?_⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
    · simp [commutatorElement_def]
  obtain ⟨x, hx, rfl⟩ := hle hg
  exact ⟨x.2, by simpa using hx⟩

theorem oslv_dick_refl_list (hnd : (M₀ + M₀ᵀ).det ≠ 0) :
    ∀ (vs : List (OI m κ → K)), (∀ v ∈ vs, Qf M₀ v ≠ 0) →
      ∃ (hO : (vs.map (reflect (Qform m M₀))).prod ∈
          TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)),
        CFSG.RankThree.OrthogonalInvolutions.dicksonHom (Qform m M₀) (Qform_nondegenerate M₀ hnd)
          ⟨(vs.map (reflect (Qform m M₀))).prod, hO⟩ = Multiplicative.ofAdd (vs.length : ZMod 2) := by
  intro vs
  induction vs with
  | nil =>
    intro _
    refine ⟨Subgroup.one_mem _, ?_⟩
    have : (⟨(([] : List (OI m κ → K)).map (reflect (Qform m M₀))).prod, Subgroup.one_mem _⟩ :
        TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)) = 1 := rfl
    rw [this, map_one]
    simp
  | cons v vs ih =>
    intro hvs
    obtain ⟨hO, hΦ⟩ := ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
    have hv : Qf M₀ v ≠ 0 := hvs v (List.mem_cons_self ..)
    have hv' : Qform m M₀ v ≠ 0 := by rwa [Qform_apply]
    letI : Invertible (Qform m M₀ v) := invertibleOfNonzero hv'
    refine ⟨Subgroup.mul_mem _ (reflect_mem_orthogonalGroup _ v) hO, ?_⟩
    have : (⟨((v :: vs).map (reflect (Qform m M₀))).prod,
          Subgroup.mul_mem _ (reflect_mem_orthogonalGroup _ v) hO⟩ :
          TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)) =
          ⟨reflect (Qform m M₀) v, reflect_mem_orthogonalGroup _ v⟩ *
            ⟨(vs.map (reflect (Qform m M₀))).prod, hO⟩ := by
      apply Subtype.ext
      simp only [List.map_cons, List.prod_cons]
      rfl
    rw [this, map_mul, hΦ]
    have h1 : CFSG.RankThree.OrthogonalInvolutions.dicksonHom (Qform m M₀)
        (Qform_nondegenerate M₀ hnd) ⟨reflect (Qform m M₀) v, reflect_mem_orthogonalGroup _ v⟩ =
        Multiplicative.ofAdd (1 : ZMod 2) := by
      have hel : (⟨reflect (Qform m M₀) v, reflect_mem_orthogonalGroup _ v⟩ :
          TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)) =
          ⟨TauCeti.QuadraticMap.reflection (Qform m M₀) v,
            TauCeti.QuadraticMap.reflection_mem_orthogonalGroup _ v⟩ :=
        Subtype.ext reflect_eq_reflection
      rw [hel, CFSG.RankThree.OrthogonalInvolutions.dicksonHom_apply]
      simp only
      rw [CFSG.RankThree.OrthogonalInvolutions.finrank_commSpace_reflection
          (Qform_nondegenerate M₀ hnd) v]
      simp
    rw [h1, ← ofAdd_add]
    simp [add_comm]

/-- **Characteristic 2 constraint.**  An element of `Ω` which is a product of `k` reflections has
`k` even. -/
theorem oslv_refl_OmG_two (hnd : (M₀ + M₀ᵀ).det ≠ 0) {g : GL (OI m κ) K} (hg : g ∈ OmG m M₀)
    (vs : List (OI m κ → K)) (hvs : ∀ v ∈ vs, Qf M₀ v ≠ 0)
    (hgw : ∀ w, (g : Matrix (OI m κ) (OI m κ) K) *ᵥ w = ((vs.map (reflect (Qform m M₀))).prod) w) :
    Even vs.length := by
  obtain ⟨hgO, hΦ⟩ := oslv_dick_OmG M₀ hnd hg
  obtain ⟨hO, hΦ'⟩ := oslv_dick_refl_list M₀ hnd vs hvs
  have heq : (⟨oslvLE g, oslvLE_mem M₀ hgO⟩ : TauCeti.QuadraticMap.orthogonalGroup (Qform m M₀)) =
      ⟨(vs.map (reflect (Qform m M₀))).prod, hO⟩ := by
    apply Subtype.ext
    ext w : 1
    exact hgw w
  have h1 : CFSG.RankThree.OrthogonalInvolutions.dicksonHom (Qform m M₀)
      (Qform_nondegenerate M₀ hnd) ⟨(vs.map (reflect (Qform m M₀))).prod, hO⟩ = 1 := by
    rw [← heq]; exact hΦ
  rw [hΦ', ← ofAdd_zero] at h1
  have h2 : (vs.length : ZMod 2) = 0 := Multiplicative.ofAdd.injective h1
  exact (ZMod.natCast_eq_zero_iff_even).1 h2

end dick

section reduced
variable (M₀ : Matrix κ κ K) (j₀ : Fin m)

/-- A vector supported on `(x_{j₀}, V₀, y_{j₀})`. -/
@[expose] def oslvVec (a : K) (ζ : κ → K) (b : K) : OI m κ → K :=
  omp_ins (Pi.single j₀ a) ζ (Pi.single j₀ b)

/-- Reduced norm of a reduced vector. -/
@[expose] def oslvNq (t : oslvRed K κ) : K := t.1 * t.2.2 + oslvQ M₀ t.2.1

@[simp] theorem oslvVec_vx (a : K) (ζ : κ → K) (b : K) :
    vx (oslvVec j₀ a ζ b : OI m κ → K) = Pi.single j₀ a := rfl
@[simp] theorem oslvVec_vy (a : K) (ζ : κ → K) (b : K) :
    vy (oslvVec j₀ a ζ b : OI m κ → K) = Pi.single j₀ b := rfl
@[simp] theorem oslvVec_vz (a : K) (ζ : κ → K) (b : K) :
    vz (oslvVec j₀ a ζ b : OI m κ → K) = ζ := rfl
theorem vx_sub' (v w : OI m κ → K) : vx (v - w) = vx v - vx w := rfl
theorem vy_sub' (v w : OI m κ → K) : vy (v - w) = vy v - vy w := rfl
theorem vz_sub' (v w : OI m κ → K) : vz (v - w) = vz v - vz w := rfl
theorem vx_smul' (c : K) (v : OI m κ → K) : vx (c • v) = c • vx v := rfl
theorem vy_smul' (c : K) (v : OI m κ → K) : vy (c • v) = c • vy v := rfl
theorem vz_smul' (c : K) (v : OI m κ → K) : vz (c • v) = c • vz v := rfl

theorem oslv_Qf_vec (t : oslvRed K κ) :
    Qf M₀ (oslvVec j₀ t.1 t.2.1 t.2.2 : OI m κ → K) = oslvNq M₀ t := by
  simp [Qf, oslvNq, oslvQ, dotProduct_single, single_dotProduct]

/-- Reduced reflection. -/
@[expose] def oslvRefl (t : oslvRed K κ) : oslvRed K κ → oslvRed K κ := fun r =>
  (r.1 - (t.1 * r.2.2 + r.1 * t.2.2 + oslvB M₀ t.2.1 r.2.1) / oslvNq M₀ t * t.1,
   r.2.1 - ((t.1 * r.2.2 + r.1 * t.2.2 + oslvB M₀ t.2.1 r.2.1) / oslvNq M₀ t) • t.2.1,
   r.2.2 - (t.1 * r.2.2 + r.1 * t.2.2 + oslvB M₀ t.2.1 r.2.1) / oslvNq M₀ t * t.2.2)

theorem oslv_reflect_lift (t : oslvRed K κ) (ht : oslvNq M₀ t ≠ 0) (w : OI m κ → K) :
    reflect (Qform m M₀) (oslvVec j₀ t.1 t.2.1 t.2.2 : OI m κ → K) w =
      oslvLift j₀ (oslvRefl M₀ t) w := by
  have hq : Qform m M₀ (oslvVec j₀ t.1 t.2.1 t.2.2 : OI m κ → K) ≠ 0 := by
    rw [Qform_apply, oslv_Qf_vec]; exact ht
  rw [reflect_apply hq, polar_Qform, Qform_apply, oslv_Qf_vec]
  have hP : Pf M₀ (oslvVec j₀ t.1 t.2.1 t.2.2 : OI m κ → K) w =
      t.1 * vy w j₀ + vx w j₀ * t.2.2 + oslvB M₀ t.2.1 (vz w) := by
    simp [Pf, oslvB, dotProduct_single, single_dotProduct, mul_comm]
  rw [hP]
  refine omp_ext ?_ ?_ ?_
  · funext i
    by_cases hi : i = j₀
    · subst hi
      simp only [vx_sub', vx_smul', oslvVec_vx, oslvLift_vx, oslvRefl, oslvRd]
      simp
      ring
    · simp only [vx_sub', vx_smul', oslvVec_vx, oslvLift_vx, oslvRefl, oslvRd]
      simp [hi, Pi.single_apply]
  · simp only [vz_sub', vz_smul', oslvVec_vz, oslvLift_vz, oslvRefl, oslvRd]
  · funext i
    by_cases hi : i = j₀
    · subst hi
      simp only [vy_sub', vy_smul', oslvVec_vy, oslvLift_vy, oslvRefl, oslvRd]
      simp
      ring
    · simp only [vy_sub', vy_smul', oslvVec_vy, oslvLift_vy, oslvRefl, oslvRd]
      simp [hi, Pi.single_apply]

/-- Composite of reduced reflections. -/
@[expose] def oslvReflComp : List (oslvRed K κ) → (oslvRed K κ → oslvRed K κ)
  | [] => id
  | t :: ts => oslvRefl M₀ t ∘ oslvReflComp ts

theorem oslv_refl_list_lift : ∀ (ts : List (oslvRed K κ)), (∀ t ∈ ts, oslvNq M₀ t ≠ 0) →
    ∀ w : OI m κ → K,
    ((ts.map (fun t => reflect (Qform m M₀) (oslvVec j₀ t.1 t.2.1 t.2.2 : OI m κ → K))).prod) w =
      oslvLift j₀ (oslvReflComp M₀ ts) w := by
  intro ts
  induction ts with
  | nil =>
    intro _ w
    simp only [List.map_nil, List.prod_nil, oslvReflComp, oslvLift_id]
    rfl
  | cons t ts ih =>
    intro hts w
    simp only [List.map_cons, List.prod_cons, oslvReflComp, LinearEquiv.mul_apply]
    rw [ih (fun u hu => hts u (List.mem_cons_of_mem _ hu)) w,
      oslv_reflect_lift M₀ j₀ t (hts t (List.mem_cons_self ..)), oslvLift_lift]

end reduced

section final
variable (M₀ : Matrix κ κ K) (j₀ : Fin m)

theorem oslv_OmG_odd [Finite K] (h2 : (2 : K) ≠ 0) (hnd : (M₀ + M₀ᵀ).det ≠ 0)
    {L : GL (OI m κ) K} (hL : L ∈ OmG m M₀) (ts : List (oslvRed K κ))
    (hts : ∀ t ∈ ts, oslvNq M₀ t ≠ 0)
    (hLw : ∀ v, (L : Matrix (OI m κ) (OI m κ) K) *ᵥ v = oslvLift j₀ (oslvReflComp M₀ ts) v) :
    (-1 : Kˣ) ^ ts.length = 1 ∧ IsSquare ((ts.map (oslvNq M₀)).prod) := by
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  have := oslv_refl_OmG M₀ hnd hL
    (ts.map fun t => (oslvVec j₀ t.1 t.2.1 t.2.2 : OI m κ → K))
    (by
      intro v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
      rw [oslv_Qf_vec]; exact hts t ht)
    (by
      intro w
      rw [hLw, List.map_map]
      exact (oslv_refl_list_lift M₀ j₀ ts hts w).symm)
  simp only [List.length_map, List.map_map] at this
  refine ⟨this.1, ?_⟩
  have e : (Qf M₀ ∘ fun t : oslvRed K κ => (oslvVec j₀ t.1 t.2.1 t.2.2 : OI m κ → K)) =
      oslvNq M₀ := by
    funext t; exact oslv_Qf_vec M₀ j₀ t
  rw [e] at this
  exact this.2

theorem oslv_OmG_two (hnd : (M₀ + M₀ᵀ).det ≠ 0)
    {L : GL (OI m κ) K} (hL : L ∈ OmG m M₀) (ts : List (oslvRed K κ))
    (hts : ∀ t ∈ ts, oslvNq M₀ t ≠ 0)
    (hLw : ∀ v, (L : Matrix (OI m κ) (OI m κ) K) *ᵥ v = oslvLift j₀ (oslvReflComp M₀ ts) v) :
    Even ts.length := by
  have := oslv_refl_OmG_two M₀ hnd hL
    (ts.map fun t => (oslvVec j₀ t.1 t.2.1 t.2.2 : OI m κ → K))
    (by
      intro v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
      rw [oslv_Qf_vec]; exact hts t ht)
    (by
      intro w
      rw [hLw, List.map_map]
      exact (oslv_refl_list_lift M₀ j₀ ts hts w).symm)
  simpa using this

/-- **Both characteristics.**  An element of `Ω` which acts as a product of reduced reflections
has an even number of them, and the product of their norms is a square. -/
theorem oslv_OmG_both [Finite K] (hnd : (M₀ + M₀ᵀ).det ≠ 0)
    {L : GL (OI m κ) K} (hL : L ∈ OmG m M₀) (ts : List (oslvRed K κ))
    (hts : ∀ t ∈ ts, oslvNq M₀ t ≠ 0)
    (hLw : ∀ v, (L : Matrix (OI m κ) (OI m κ) K) *ᵥ v = oslvLift j₀ (oslvReflComp M₀ ts) v) :
    Even ts.length ∧ IsSquare ((ts.map (oslvNq M₀)).prod) := by
  by_cases h2 : (2 : K) = 0
  · haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact ⟨oslv_OmG_two M₀ j₀ hnd hL ts hts hLw, isSquare_of_charTwo' _⟩
  · obtain ⟨h1, h3⟩ := oslv_OmG_odd M₀ j₀ h2 hnd hL ts hts hLw
    refine ⟨?_, h3⟩
    have hne : (-1 : Kˣ) ≠ 1 := by
      intro h
      apply h2
      have := congrArg Units.val h
      simp only [Units.val_neg, Units.val_one] at this
      linear_combination -this
    exact (neg_one_pow_eq_one_iff_even hne).1 h1

end final


end NikolovSegal.Quasisimple.LargeField.O

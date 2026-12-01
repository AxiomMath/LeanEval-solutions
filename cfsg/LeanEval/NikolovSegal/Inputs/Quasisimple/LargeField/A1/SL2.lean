module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A1.Main
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A1.GenBlock
public import CFSG.Adapters.SpecialLinearPerfect
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBHigherLinearAction

/-!
# Node `lf-A1-sl2`: `AutCover (SL_2(K))`

Standard class `sl2Std t σ = conj diag(t,1) ∘ entrywise σ`.  Aut-form: descend to `PSL_2`
(`d2`), use `af_psl2_std_form`, and kill the central deviation by perfectness of `SL_2(K)`,
`|K| ≥ 4`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.A1

open CFSG.GorensteinWalter CFSG.ComponentClassification.CatalogueSchreierLinearTwo
  CFSG.LocalAnalysis.ComponentInitial NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.A NikolovSegal.Quasisimple.LargeField.E
  NikolovSegal.Quasisimple.LargeField.AutForm

variable {K : Type} [Field K]

/-- Entrywise field automorphism of `SL₂`. -/
@[expose] def sl2Fld (σ : K ≃+* K) : MulAut (Matrix.SpecialLinearGroup (Fin 2) K) :=
  MonoidHom.toMulEquiv (Matrix.SpecialLinearGroup.map σ.toRingHom)
    (Matrix.SpecialLinearGroup.map σ.symm.toRingHom) (by ext x i j; simp) (by ext x i j; simp)

/-- Standard automorphisms of `SL₂`. -/
@[expose] def sl2Std (t : Kˣ) (σ : K ≃+* K) : MulAut (Matrix.SpecialLinearGroup (Fin 2) K) :=
  CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation 2 K (diagonalGL K t) *
    sl2Fld σ

theorem sl2Std_matrix (t : Kˣ) (σ : K ≃+* K) (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    ((sl2Std t σ g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      !![σ (g 0 0), t * σ (g 0 1); (t⁻¹ : Kˣ) * σ (g 1 0), σ (g 1 1)] := by
  have hD : ((diagonalGL K t : Matrix.GeneralLinearGroup (Fin 2) K)⁻¹ :
      Matrix.GeneralLinearGroup (Fin 2) K).val =
      !![((t⁻¹ : Kˣ) : K), 0; 0, 1] := by
    rw [Matrix.coe_units_inv]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalGL, Matrix.mul_apply, Fin.sum_univ_two]
  have hF : ((sl2Fld σ g : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      (g : Matrix (Fin 2) (Fin 2) K).map σ := rfl
  rw [sl2Std, MulAut.mul_apply,
    CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation_matrix, hD, hF]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.vecMul,
      dotProduct] <;> field_simp

theorem sl2Std_upper (t : Kˣ) (σ : K ≃+* K) (c : K) :
    sl2Std t σ (sl2Upper K c) = sl2Upper K (t * σ c) := by
  apply Subtype.ext
  rw [sl2Std_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem sl2Std_lower (t : Kˣ) (σ : K ≃+* K) (c : K) :
    sl2Std t σ (sl2Lower K c) = sl2Lower K (((t⁻¹ : Kˣ) : K) * σ c) := by
  apply Subtype.ext
  rw [sl2Std_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def sl2Class (K : Type) [Field K] : Set (MulAut (Matrix.SpecialLinearGroup (Fin 2) K)) :=
  {γ | ∃ (t : Kˣ) (σ : K ≃+* K), γ = sl2Std t σ}

theorem sl2_stdCover [Finite K] (hK : 2 * (2 + 1) < Nat.card K) :
    StdCover (Set.univ : Set (Matrix.SpecialLinearGroup (Fin 2) K)) (sl2Class K) (4 * (2 + 2)) := by
  have hblock : ∀ sg : Bool, StdCover
      (Set.range (fun c : K => if sg then sl2Lower K c else sl2Upper K c)) (sl2Class K)
      (2 + 2) := by
    intro sg
    refine gen_block _ ?_ ?_ ?_ _ ?_ hK
    · intro c c'; cases sg
      · simp only [Bool.false_eq_true, if_false]; exact sl2Upper_add c c'
      · simp only [if_true]; exact sl2Lower_add c c'
    · cases sg
      · simp only [Bool.false_eq_true, if_false]; exact sl2Upper_zero
      · simp only [if_true]; exact sl2Lower_zero
    · intro lam; cases sg
      · refine ⟨sl2Diag K lam, fun c => ?_⟩
        simp only [Bool.false_eq_true, if_false]
        rw [mul_inv_eq_iff_eq_mul, sl2Diag_mul_upper]
      · refine ⟨sl2Diag K lam⁻¹, fun c => ?_⟩
        simp only [if_true]
        rw [mul_inv_eq_iff_eq_mul, a1_diag_mul_lower, inv_inv]
    · rintro γ ⟨t, σ, rfl⟩
      cases sg
      · exact ⟨t, Units.ne_zero _, σ, fun c => by simpa using sl2Std_upper t σ c⟩
      · exact ⟨((t⁻¹ : Kˣ) : K), Units.ne_zero _, σ, fun c => by simpa using sl2Std_lower t σ c⟩
  have h1 := StdCover.prod (𝒜 := sl2Class K) (N := 4) (L := 2 + 2)
    (fun j : Fin 4 => Set.range (fun c : K => if decide (j.val % 2 = 1) then sl2Lower K c
      else sl2Upper K c)) (fun j => hblock _)
  refine h1.mono_set ?_
  intro x _
  obtain ⟨a, b, c, d, hG⟩ := sl2_ULUL x
  refine ⟨![sl2Upper K a, sl2Lower K b, sl2Upper K c, sl2Lower K d], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨a, by simp⟩
    · exact ⟨b, by simp⟩
    · exact ⟨c, by simp⟩
    · exact ⟨d, by simp⟩
  · rw [hG]
    simp [prodFin, List.ofFn_succ, mul_assoc]

theorem a1_map_center {G : Type*} [Group G] (e : MulAut G) :
    (Subgroup.center G).map e.toMonoidHom = Subgroup.center G := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_center_iff] at hy
    rw [Subgroup.mem_center_iff]
    intro z
    have := hy (e.symm z)
    have h2 := congrArg e this
    simpa [map_mul] using h2
  · intro hx
    refine ⟨e.symm x, ?_, by simp⟩
    rw [SetLike.mem_coe, Subgroup.mem_center_iff]
    rw [Subgroup.mem_center_iff] at hx
    intro z
    have := hx (e z)
    have h2 := congrArg e.symm this
    simpa [map_mul] using h2

/-- Descent of an automorphism of `SL₂` to `PSL₂`. -/
@[expose] def d2 (β : MulAut (Matrix.SpecialLinearGroup (Fin 2) K)) : MulAut (PSL2 K) :=
  QuotientGroup.congr (Subgroup.center _) (Subgroup.center _) β (a1_map_center β)

theorem d2_pr (β : MulAut (Matrix.SpecialLinearGroup (Fin 2) K))
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    d2 β (pr K g) = pr K (β g) :=
  QuotientGroup.congr_mk' _ _ _ (a1_map_center β) g

theorem d2_mul (α β : MulAut (Matrix.SpecialLinearGroup (Fin 2) K)) : d2 (α * β) = d2 α * d2 β := by
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change d2 (α * β) (pr K g) = d2 α (d2 β (pr K g))
  rw [d2_pr, d2_pr, d2_pr]
  rfl

theorem d2_inv (α : MulAut (Matrix.SpecialLinearGroup (Fin 2) K)) : d2 α⁻¹ = (d2 α)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← d2_mul, inv_mul_cancel]
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change d2 1 (pr K g) = pr K g
  rw [d2_pr]; rfl

theorem d2_conj (G : Matrix.SpecialLinearGroup (Fin 2) K) :
    d2 (MulAut.conj G) = MulAut.conj (pr K G) := by
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change d2 (MulAut.conj G) (pr K g) = _
  rw [d2_pr]
  simp [MulAut.conj_apply, map_mul, map_inv]
  rfl

theorem d2_std [Finite K] (t : Kˣ) (σ : K ≃+* K) :
    d2 (sl2Std t σ) =
      pglAction K (Matrix.ProjGenLinGroup.mk (diagonalGL K t)) * psl2FieldAut K σ := by
  ext x
  obtain ⟨U, rfl⟩ := QuotientGroup.mk_surjective x
  change d2 (sl2Std t σ) (pr K U) = _
  rw [d2_pr]
  symm
  apply a1_conj
  apply Units.ext
  ext i j
  have := sl2Std_matrix t σ U
  rw [Units.val_mul, Units.val_mul]
  have hV : ((Matrix.SpecialLinearGroup.toGL (sl2Std t σ U) : Matrix.GeneralLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) =
        !![σ (U 0 0), t * σ (U 0 1); (t⁻¹ : Kˣ) * σ (U 1 0), σ (U 1 1)] := this
  rw [hV]
  fin_cases i <;> fin_cases j <;>
    simp [diagonalGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.vecMul,
      dotProduct, Matrix.GeneralLinearGroup.map] <;> field_simp

theorem sl2_aut_trivial (h4 : 4 ≤ Nat.card K) [Finite K]
    (β : MulAut (Matrix.SpecialLinearGroup (Fin 2) K)) (h : d2 β = 1) : β = 1 := by
  have hz : ∀ x : Matrix.SpecialLinearGroup (Fin 2) K, x⁻¹ * β x ∈ Subgroup.center _ := by
    intro x
    have h1 : pr K (β x) = pr K x := by
      have := d2_pr β x
      rw [h] at this
      exact this.symm
    have : pr K (x⁻¹ * β x) = 1 := by rw [map_mul, map_inv, h1, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).1 this
  let φ : Matrix.SpecialLinearGroup (Fin 2) K →*
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) :=
    MonoidHom.mk' (fun x => ⟨x⁻¹ * β x, hz x⟩) (fun x y => by
      apply Subtype.ext
      have hc := Subgroup.mem_center_iff.mp (hz x) y⁻¹
      show (x * y)⁻¹ * β (x * y) = (x⁻¹ * β x) * (y⁻¹ * β y)
      rw [map_mul, mul_inv_rev]
      calc y⁻¹ * x⁻¹ * (β x * β y) = y⁻¹ * (x⁻¹ * β x) * β y := by group
        _ = (y⁻¹ * (x⁻¹ * β x)) * β y := rfl
        _ = ((x⁻¹ * β x) * y⁻¹) * β y := by rw [hc]
        _ = (x⁻¹ * β x) * (y⁻¹ * β y) := by group)
  have htop : commutator (Matrix.SpecialLinearGroup (Fin 2) K) = ⊤ :=
    (CFSG.ClassicalModels.specialLinear_isPerfect_two_of_four_le_card K h4).1
  have hker : ∀ x, φ x = 1 := by
    intro x
    exact Abelianization.commutator_subset_ker φ (by rw [htop]; trivial)
  apply MulEquiv.ext
  intro x
  have h2 : x⁻¹ * β x = 1 := congrArg Subtype.val (hker x)
  exact (inv_injective (mul_eq_one_iff_eq_inv.mp h2)).symm

theorem sl2_std_form [Finite K] (h4 : 4 ≤ Nat.card K)
    (β : MulAut (Matrix.SpecialLinearGroup (Fin 2) K)) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) K, ∃ γ ∈ sl2Class K, β = MulAut.conj g * γ := by
  obtain ⟨γ, ⟨t, σ, rfl⟩, gb, hg⟩ := af_psl2_std_form K (d2 β)
  obtain ⟨G, rfl⟩ := QuotientGroup.mk_surjective gb
  refine ⟨G, sl2Std t σ, ⟨t, σ, rfl⟩, ?_⟩
  have hd : d2 ((MulAut.conj G * sl2Std t σ)⁻¹ * β) = 1 := by
    rw [d2_mul, d2_inv, d2_mul, d2_conj, d2_std, hg]
    exact inv_mul_cancel _
  have := sl2_aut_trivial h4 _ hd
  exact (inv_mul_eq_one.mp this).symm

theorem sl2_autCover : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
    AutCover (Matrix.SpecialLinearGroup (Fin 2) K) M := by
  refine ⟨6, 4 * (2 + 2), fun K _ _ hK => ?_⟩
  exact autCover_of_stdCover (fun β => sl2_std_form (by omega) β) (sl2_stdCover hK)

end NikolovSegal.Quasisimple.LargeField.A1

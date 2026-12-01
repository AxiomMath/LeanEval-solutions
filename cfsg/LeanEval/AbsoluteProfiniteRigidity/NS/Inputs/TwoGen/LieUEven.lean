module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen.LieUSkew
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen.LieCommon
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Bruhat

/-! # TwoGen: the even hyperbolic unitary group `UH σ (Fin m)` is 8-generated -/

@[expose] public section

namespace NikolovSegal.TwoGen.LieU

open Matrix NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Units of `F` fixed by `σ`. -/
def fixUnits (σ : F ≃+* F) : Subgroup Fˣ where
  carrier := {δ | σ (δ : F) = δ}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Units.val_mul, map_mul] at *
    rw [ha, hb]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val, map_inv₀] at *
    rw [ha]

theorem torusUnit_mul (i : ι) (a b : Fˣ) :
    (torusUnit i (a * b) : GL ι F) = torusUnit i a * torusUnit i b := by
  apply Units.ext
  change diagonal (Function.update (1 : ι → F) i ((a * b : Fˣ) : F)) =
    diagonal (Function.update (1 : ι → F) i (a : F)) *
      diagonal (Function.update (1 : ι → F) i (b : F))
  rw [diagonal_mul_diagonal]
  congr 1
  ext x
  by_cases hx : x = i
  · subst hx; simp
  · simp [Function.update_of_ne hx]

theorem torusUnit_one (i : ι) : (torusUnit i (1 : Fˣ) : GL ι F) = 1 := by
  apply Units.ext
  change diagonal (Function.update (1 : ι → F) i (((1 : Fˣ)) : F)) = 1
  rw [← diagonal_one]
  congr 1
  ext x
  by_cases hx : x = i
  · subst hx; simp
  · simp [Function.update_of_ne hx]

/-- The torus `δ ↦ ℓ(diag(δ,1,…))` for `δ` a `σ`-fixed unit, as a homomorphism. -/
noncomputable def leviTor (hσ : IsUnitaryInvolution σ) (i : ι) : fixUnits σ →* UH σ ι where
  toFun δ := levi hσ (torusUnit i (δ : Fˣ)) (by rw [det_torusUnit]; exact δ.2)
  map_one' := by
    refine (levi_congr hσ (torusUnit_one i) _ (by simp)).trans ?_
    apply UH.ext_mat
    simp [levi_mat, leviMat, UH.mat_one, fromBlocks_one, cj_one]
  map_mul' a b := by
    simp only [Subgroup.coe_mul]
    rw [← levi_mul hσ _ _ _ _ (by rw [← torusUnit_mul, det_torusUnit]; exact (a * b).2)]
    exact levi_congr hσ (torusUnit_mul i _ _) _ _

/-- A generator of the cyclic group of `σ`-fixed units. -/
theorem exists_fixUnit_gen [Finite F] (σ : F ≃+* F) :
    ∃ g : fixUnits σ, ∀ δ : fixUnits σ, ∃ k : ℤ, δ = g ^ k := by
  haveI : Finite (fixUnits σ) := Subtype.finite
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := fixUnits σ)
  exact ⟨g, fun δ => Subgroup.mem_zpowers_iff.1 (hg δ) |>.imp fun k hk => hk.symm⟩

/-- Every Levi element is in the subgroup `H` containing `ℓ(SL)` and the torus. -/
theorem levi_mem_of [Finite F] (hσ : IsUnitaryInvolution σ) (i : ι) (H : Subgroup (UH σ ι))
    (hSL : ∀ a : SpecialLinearGroup ι F, leviSL hσ a ∈ H)
    (hT : ∀ δ : fixUnits σ, leviTor hσ i δ ∈ H) (a : GL ι F)
    (h : σ (a : Matrix ι ι F).det = (a : Matrix ι ι F).det) : levi hσ a h ∈ H := by
  have hdet0 : (a : Matrix ι ι F).det ≠ 0 := by
    intro h0
    exact ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero h0
  set δ : Fˣ := Units.mk0 _ hdet0 with hδdef
  have hδ : σ δ = δ := by simpa [hδdef] using h
  set a₀ : GL ι F := a * (torusUnit i δ)⁻¹ with ha₀
  have hdetT : ((torusUnit i δ : GL ι F) : Matrix ι ι F).det = δ := det_torusUnit i δ
  have hdet₀ : (a₀ : Matrix ι ι F).det = 1 := by
    have h1 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det * δ = 1 := by
      rw [← hdetT, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    rw [ha₀, Units.val_mul, det_mul]
    have h2 : (((torusUnit i δ)⁻¹ : GL ι F) : Matrix ι ι F).det = (δ : F)⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    rw [h2]; exact mul_inv_cancel₀ hdet0
  have hTσ : σ ((torusUnit i δ : GL ι F) : Matrix ι ι F).det =
      ((torusUnit i δ : GL ι F) : Matrix ι ι F).det := by rw [hdetT, hδ]
  have h₀σ : σ (a₀ : Matrix ι ι F).det = (a₀ : Matrix ι ι F).det := by rw [hdet₀, map_one]
  have hfac : levi hσ a h = levi hσ a₀ h₀σ * levi hσ (torusUnit i δ) hTσ := by
    rw [← levi_mul hσ a₀ _ h₀σ hTσ (by
      rw [show a₀ * torusUnit i δ = a by rw [ha₀, inv_mul_cancel_right]]; exact h)]
    exact levi_congr hσ (by rw [ha₀, inv_mul_cancel_right]) _ _
  rw [hfac]
  have e : leviSL hσ ⟨(a₀ : Matrix ι ι F), hdet₀⟩ = levi hσ a₀ h₀σ := by
    show levi hσ (Matrix.SpecialLinearGroup.toGL ⟨(a₀ : Matrix ι ι F), hdet₀⟩) h₀σ =
      levi hσ a₀ h₀σ
    have hE : (Matrix.SpecialLinearGroup.toGL ⟨(a₀ : Matrix ι ι F), hdet₀⟩ : GL ι F) = a₀ :=
      Units.ext rfl
    exact levi_congr hσ hE _ _
  refine H.mul_mem (e ▸ hSL _) ?_
  exact hT ⟨δ, hδ⟩

/-- The subgroup `{S | u(S) ∈ H}` of skew-hermitian matrices. -/
def uPlSub (H : Subgroup (UH σ ι)) : AddSubgroup (skew σ ι) where
  carrier := {S | uPl σ S ∈ H}
  zero_mem' := by simp [uPl_zero, H.one_mem]
  add_mem' := by
    intro S T hS hT
    simp only [Set.mem_setOf_eq] at *
    rw [← uPl_mul]; exact H.mul_mem hS hT
  neg_mem' := by
    intro S hS
    simp only [Set.mem_setOf_eq] at *
    rw [← uPl_neg]; exact H.inv_mem hS

/-- The subgroup `{T | l(T) ∈ H}` of skew-hermitian matrices. -/
def lMiSub (H : Subgroup (UH σ ι)) : AddSubgroup (skew σ ι) where
  carrier := {S | lMi σ S ∈ H}
  zero_mem' := by simp [lMi_zero, H.one_mem]
  add_mem' := by
    intro S T hS hT
    simp only [Set.mem_setOf_eq] at *
    rw [← lMi_mul]; exact H.mul_mem hS hT
  neg_mem' := by
    intro S hS
    simp only [Set.mem_setOf_eq] at *
    rw [← lMi_neg]; exact H.inv_mem hS

theorem uPl_mem_of [Finite F] (hσ : IsUnitaryInvolution σ) {τ : F} (hτ : σ τ = -τ) (hτ0 : τ ≠ 0)
    (H : Subgroup (UH σ ι)) (hSL : ∀ a : SpecialLinearGroup ι F, leviSL hσ a ∈ H)
    (i0 k : ι) (hk : k ≠ i0) (hbase : uPl σ (rk hσ τ hτ (Pi.single i0 1)) ∈ H) (S : skew σ ι) :
    uPl σ S ∈ H := by
  refine mem_of_base hσ hτ hτ0 (uPlSub H) ?_ i0 k hk hbase S
  intro a S hS
  have hS' : uPl σ S ∈ H := hS
  have h := levi_mul_uPl hσ (Matrix.SpecialLinearGroup.toGL a) (by
    change σ (a : Matrix ι ι F).det = (a : Matrix ι ι F).det
    rw [a.2, map_one]) S
  have e : uPl σ (skewConj hσ ((Matrix.SpecialLinearGroup.toGL a : GL ι F) : Matrix ι ι F) S) =
      leviSL hσ a * uPl σ S * (leviSL hσ a)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    exact h.symm
  show uPl σ (skewConj hσ (a : Matrix ι ι F) S) ∈ H
  exact (show uPl σ (skewConj hσ ((Matrix.SpecialLinearGroup.toGL a : GL ι F) : Matrix ι ι F) S) ∈ H
    from e ▸ H.mul_mem (H.mul_mem (hSL a) hS') (H.inv_mem (hSL a)))

theorem lMi_mem_of [Finite F] (hσ : IsUnitaryInvolution σ) {τ : F} (hτ : σ τ = -τ) (hτ0 : τ ≠ 0)
    (H : Subgroup (UH σ ι)) (hSL : ∀ a : SpecialLinearGroup ι F, leviSL hσ a ∈ H)
    (i0 k : ι) (hk : k ≠ i0) (hbase : lMi σ (rk hσ τ hτ (Pi.single i0 1)) ∈ H) (T : skew σ ι) :
    lMi σ T ∈ H := by
  refine mem_of_base hσ hτ hτ0 (lMiSub H) ?_ i0 k hk hbase T
  intro a S hS
  have hS' : lMi σ S ∈ H := hS
  let d : SpecialLinearGroup ι F := ⟨cj σ (a : Matrix ι ι F), by
    rw [det_cj, a.2, map_one]⟩
  have h := levi_mul_lMi hσ (Matrix.SpecialLinearGroup.toGL d⁻¹) (by
    change σ ((d⁻¹ : SpecialLinearGroup ι F) : Matrix ι ι F).det =
      ((d⁻¹ : SpecialLinearGroup ι F) : Matrix ι ι F).det
    rw [(d⁻¹).2, map_one]) S
  have hinv : (((Matrix.SpecialLinearGroup.toGL d⁻¹)⁻¹ : GL ι F) : Matrix ι ι F) =
      cj σ (a : Matrix ι ι F) := by
    rw [map_inv, inv_inv]; rfl
  rw [hinv] at h
  have e1 : skewConj' hσ (cj σ (a : Matrix ι ι F)) S = skewConj hσ (a : Matrix ι ι F) S := by
    apply Subtype.ext
    simp [skewConj'_coe, skewConj_coe, cj_cj' hσ]
  rw [e1] at h
  have e : lMi σ (skewConj hσ (a : Matrix ι ι F) S) =
      leviSL hσ d⁻¹ * lMi σ S * (leviSL hσ d⁻¹)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    exact h.symm
  show lMi σ (skewConj hσ (a : Matrix ι ι F) S) ∈ H
  rw [e]
  exact H.mul_mem (H.mul_mem (hSL _) hS') (H.inv_mem (hSL _))

/-- The even hyperbolic special unitary group `UH σ (Fin m)`, `m ≥ 2`, is 8-generated. -/
theorem genBy_UH [Finite F] (hσ : IsUnitaryInvolution σ) {m : ℕ} (hm : 2 ≤ m) :
    GenBy 8 (UH σ (Fin m)) := by
  obtain ⟨τ, hτ0, hτ'⟩ := hσ.exists_traceZero
  have hτ : σ τ = -τ := by linear_combination hτ'
  obtain ⟨g, hg⟩ := exists_fixUnit_gen σ
  obtain ⟨x, hx⟩ := LieCommon.genBy_five_sl m hm F
  let i0 : Fin m := ⟨0, by omega⟩
  let k : Fin m := ⟨1, by omega⟩
  have hk : k ≠ i0 := by simp [k, i0, Fin.ext_iff]
  let R : skew σ (Fin m) := rk hσ τ hτ (Pi.single i0 1)
  let y : Fin (5 + 3) → UH σ (Fin m) :=
    Fin.append (fun i => leviSL hσ (x i)) ![leviTor hσ i0 g, uPl σ R, lMi σ R]
  refine ⟨y, ?_⟩
  set H := Subgroup.closure (Set.range y) with hH
  have hSL : ∀ a : SpecialLinearGroup (Fin m) F, leviSL hσ a ∈ H := by
    intro a
    have ha : a ∈ Subgroup.closure (Set.range x) := hx ▸ Subgroup.mem_top a
    induction ha using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact Subgroup.subset_closure ⟨Fin.castAdd 3 i, by simp [y]⟩
    | one => simpa using H.one_mem
    | mul _ _ _ _ ha hb => rw [map_mul]; exact H.mul_mem ha hb
    | inv _ _ ha => rw [map_inv]; exact H.inv_mem ha
  have hT : ∀ δ : fixUnits σ, leviTor hσ i0 δ ∈ H := by
    intro δ
    obtain ⟨n, rfl⟩ := hg δ
    rw [map_zpow]
    exact H.zpow_mem (Subgroup.subset_closure ⟨Fin.natAdd 5 0, by simp only [y]; rw [Fin.append_right]; rfl⟩) n
  have hu : uPl σ R ∈ H := Subgroup.subset_closure ⟨Fin.natAdd 5 1, by simp only [y]; rw [Fin.append_right]; rfl⟩
  have hl : lMi σ R ∈ H := Subgroup.subset_closure ⟨Fin.natAdd 5 2, by simp only [y]; rw [Fin.append_right]; rfl⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, h, S₁, T, S₂, rfl⟩ := bruhat hσ z
  exact H.mul_mem (H.mul_mem (H.mul_mem (levi_mem_of hσ i0 H hSL hT a h)
    (uPl_mem_of hσ hτ hτ0 H hSL i0 k hk hu S₁)) (lMi_mem_of hσ hτ hτ0 H hSL i0 k hk hl T))
    (uPl_mem_of hσ hτ hτ0 H hSL i0 k hk hu S₂)

end NikolovSegal.TwoGen.LieU

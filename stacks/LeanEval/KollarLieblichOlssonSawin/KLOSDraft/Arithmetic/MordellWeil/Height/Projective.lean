module

public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.ProjectiveAux

set_option maxSynthPendingDepth 3

/-!
# Weil / Moriwaki heights on projective space over a number field

Nodes `W1`, `W1d` of `blueprint/B-MWheight.md`.

`ProjHeightSpec K H` packages what is needed of a (logarithmic) Weil height `H` on the
`K`-rational points `ℙ^{ι}(K) = Projectivization K (ι → K)` of all projective spaces over `K`:

* **Northcott**: finite sublevel sets;
* **polynomial maps**: if `F = (F_j)_{j ∈ κ}` are forms of degree `d` having no common zero on the
  zero locus `V(J)` of a homogeneous ideal `J` (Nullstellensatz form: `X_i ^ e ∈ (F) + J`), then
  `H(F(v)) = d · H(v) + O(1)` on `V(J)`;
* **Segre**: `H(v ⊗ w) = H(v) + H(w) + O(1)`.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace KLOS.MordellWeil.Height

universe u v

/-- The coordinates `(v_i w_j)_{(i,j)}` of the Segre product of two coordinate vectors. -/
def segreVec {K : Type*} [Mul K] {ι κ : Type*} (v : ι → K) (w : κ → K) : ι × κ → K :=
  fun p => v p.1 * w p.2

/-- The properties of a Weil height on all projective spaces over `K` that are used. -/
structure ProjHeightSpec (K : Type u) [Field K]
    (H : ∀ (ι : Type) [Fintype ι], Projectivization K (ι → K) → ℝ) : Prop where
  /-- Northcott property. -/
  northcott : ∀ (ι : Type) [Fintype ι] (B : ℝ), {x | H ι x ≤ B}.Finite
  /-- Functoriality for polynomial maps without common zeros on `V(J)`. -/
  polyMap : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (J : Ideal (MvPolynomial ι K))
      (F : κ → MvPolynomial ι K) (d : ℕ),
      (∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J) → (∀ j, (F j).IsHomogeneous d) →
      (∃ e : ℕ, ∀ i, (X i : MvPolynomial ι K) ^ e ∈ Ideal.span (Set.range F) ⊔ J) →
      ∃ c : ℝ, ∀ (v : ι → K) (hv : v ≠ 0), (∀ p ∈ J, eval v p = 0) →
        ∀ hw : (fun j => eval v (F j)) ≠ 0,
          |H κ (Projectivization.mk K _ hw) - d * H ι (Projectivization.mk K v hv)| ≤ c
  /-- Additivity on Segre products. -/
  segre : ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℝ,
      ∀ (v : ι → K) (w : κ → K) (hv : v ≠ 0) (hw : w ≠ 0) (hvw : segreVec v w ≠ 0),
        |H (ι × κ) (Projectivization.mk K _ hvw) - H ι (Projectivization.mk K v hv) -
          H κ (Projectivization.mk K w hw)| ≤ c

/-- `K` carries a Weil height on all its projective spaces with the properties above. -/
def HasProjHeight (K : Type u) [Field K] : Prop :=
  ∃ H : ∀ (ι : Type) [Fintype ι], Projectivization K (ι → K) → ℝ, ProjHeightSpec K H

/-- `K` carries Mathlib's `Height.AdmissibleAbsValues` (absolute values with the product formula)
for which the multiplicative height of a single element has the Northcott property. -/
def AdmNorthcott (K : Type u) [Field K] : Prop :=
  ∃ _ : Height.AdmissibleAbsValues K, Northcott (Height.mulHeight₁ (K := K))

/-- (W1d) **From admissible absolute values + Northcott to `ProjHeightSpec`.**  Take
`H = Height.logHeight` of Mathlib (`Mathlib.NumberTheory.Height.Basic`).  Upper bound of `polyMap`:
`Height.logHeight_eval_le'`; lower bound: `Height.logHeight_eval_ge'` applied to the identity
`Σ_j q_{kj}(v) F_j(v) = v_k^{e}` obtained from `X_k^e ∈ (F) + J` by taking the degree-`e`
homogeneous component (`J` homogeneous, `v ∈ V(J)`); Segre: `Height.mulHeight_mul_mulHeight`
generalised to `ι × κ` (Mathlib has `ι = κ = Fin 2`; the general case is the same product-over-places
computation `max_{i,j} |v_i w_j| = max|v_i| · max|w_j|`); Northcott on `ℙ^ι(K)`: each ratio
`v_i / v_j` has `mulHeight₁ ≤ mulHeight v`, so the point is determined by finitely many ratios. -/
theorem hasProjHeight_of_admNorthcott (K : Type u) [Field K] : AdmNorthcott K → HasProjHeight K := by
  rintro ⟨inst, hN⟩
  letI := inst
  refine ⟨fun ι _ x => Projectivization.logHeight x, ?_, ?_, ?_⟩
  · intro ι _ B
    exact W1d.northcott_proj hN B
  · intro ι κ _ _ J F d hJ hF he
    obtain ⟨e, he⟩ := he
    obtain ⟨q, hq, hid⟩ := W1d.exists_identity J F d hJ hF e he
    obtain ⟨C₁, hC₁⟩ := Height.logHeight_eval_le' hF
    obtain ⟨C₂, hC₂⟩ := Height.logHeight_eval_ge' (M := e) (N := d) hq
    refine ⟨max |C₁| |C₂|, fun v hv hvJ hw => ?_⟩
    simp only [Projectivization.logHeight_mk]
    have h1 := hC₁ v
    have h2 := hC₂ F (x := v) (hid v hvJ)
    have a1 := le_max_left |C₁| |C₂|
    have a2 := le_max_right |C₁| |C₂|
    have b1 := le_abs_self C₁
    have b2 := neg_abs_le C₂
    rw [abs_le]
    constructor <;> linarith
  · intro ι κ _ _
    refine ⟨0, fun v w hv hw hvw => ?_⟩
    simp only [Projectivization.logHeight_mk]
    have := Height.logHeight_fun_mul_eq hv hw
    change |Height.logHeight (fun a : ι × κ => v a.1 * w a.2) - _ - _| ≤ 0
    rw [this]
    simp

/-- (W1) **Weil height with Northcott on a number field**, from Mathlib's
`NumberField.instAdmissibleAbsValues` and `NumberField.instNorthcottRealMulHeight₁`.

Note (statement problem, HT-2): the earlier extension of this to fields finitely generated over `ℚ`
of positive transcendence degree (`admNorthcott_fractionRing_mvPolynomial n`, `n ≥ 1`) is false:
Mathlib's `AdmissibleAbsValues` has finitely many archimedean places, which cannot give Northcott
on `ℚ(t)`.  Positive transcendence degree is instead handled by induction through the
Lang–Néron theorem (`KLOS.MordellWeil.mw_of_langNeron`). -/
theorem hasProjHeight_of_numberField (K : Type u) [Field K] [NumberField K] : HasProjHeight K :=
  hasProjHeight_of_admNorthcott K ⟨inferInstance, inferInstance⟩

end KLOS.MordellWeil.Height

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.DivisorDefs
public import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

set_option maxSynthPendingDepth 3

/-!
# Complete linear systems of Weil divisors, inside the function field

For an integral locally noetherian scheme `X` and a field `κ` with `κ → K(X)` (the constant field,
`KLOS.IsConstantField`), and a Weil divisor `D : KLOS.Div X`:

* `KLOS.L κ D` : the `κ`-subspace `{f | f = 0 ∨ div f + D ≥ 0}` of `K(X)` (= `Γ(X, 𝒪(D))` on a
  normal scheme);
* `KLOS.LinSys D` : the complete linear system `|D|`, effective divisors linearly equivalent to `D`;
* `KLOS.linSysEquiv` : `ℙ(L κ D) ≃ |D|`, `[f] ↦ div f + D` (needs `IsConstantField`);
(`KLOS.divisorOf`, `KLOS.Div.supp` are from `KLOSDraft.Picard.DivisorDefs`.)

Provisional skeleton (KLOS lead); provers may refine proofs but not the statements.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- Effective divisors. -/
def Div.IsEffective (D : Div X) : Prop := ∀ x, 0 ≤ D x

variable (X) in
/-- `κ` is the field of constants of `X`: its image in `K(X)` is exactly the set of rational functions
without poles (on a normal proper integral scheme, `Γ(X, 𝒪_X)`). -/
def IsConstantField (κ : Type u) [Field κ] [Algebra κ X.functionField] : Prop :=
  ∀ f : X.functionField, (Div.IsEffective (divisorOf f) ∨ f = 0) ↔ f ∈ Set.range (algebraMap κ X.functionField)

variable (κ : Type u) [Field κ] [Algebra κ X.functionField]

theorem ord_algebraMap_eq_zero (hκ : IsConstantField X κ) {c : κ} (hc : c ≠ 0) (y : X) :
    X.ord (algebraMap κ X.functionField c) y = 0 := by
  by_cases hy : coheight y = 1
  · have h0 : algebraMap κ X.functionField c ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap κ X.functionField).injective).2 hc
    have h1 : algebraMap κ X.functionField c⁻¹ ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap κ X.functionField).injective).2 (inv_ne_zero hc)
    have e0 := (hκ _).2 ⟨c, rfl⟩
    have e1 := (hκ _).2 ⟨c⁻¹, rfl⟩
    have a0 : 0 ≤ X.ord (algebraMap κ X.functionField c) y := by
      rcases e0 with e | e
      · exact e ⟨y, hy⟩
      · exact absurd e h0
    have a1 : 0 ≤ X.ord (algebraMap κ X.functionField c)⁻¹ y := by
      rw [← map_inv₀]
      rcases e1 with e | e
      · exact e ⟨y, hy⟩
      · exact absurd e h1
    rw [ord_inv h0] at a1
    omega
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hy _

theorem divisorOf_smul (hκ : IsConstantField X κ) {c : κ} (hc : c ≠ 0) (f : X.functionField) :
    divisorOf (c • f) = divisorOf f := by
  by_cases hf : f = 0
  · simp [hf]
  funext y
  have h0 : algebraMap κ X.functionField c ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap κ X.functionField).injective).2 hc
  simp only [divisorOf, Algebra.smul_def]
  rw [Scheme.ord_mul h0 hf, ord_algebraMap_eq_zero κ hκ hc, zero_add]

/-- The space of sections `L(D) = {f | f = 0 ∨ div f + D ≥ 0}`. (That it is a subspace uses
`ord (f + g) ≥ min (ord f) (ord g)` (normality: DVR stalks in codimension one) and
`ord (c f) = ord f` for constants `c ≠ 0`, the latter needing that constants have no zeros or
poles.) Outside the standing hypotheses (`X` normal, `κ` the constant field), where it is not a
subspace, the junk value `⊤` is used. -/
def L (D : Div X) : Submodule κ X.functionField :=
  open Classical in
  if h : IsNormal X ∧ IsConstantField X κ then
    { carrier := {f | f = 0 ∨ Div.IsEffective (divisorOf f + D)}
      add_mem' := by
        haveI := h.1
        rintro f g (hf | hf) (hg | hg)
        · left; simp [hf, hg]
        · simpa [hf] using Or.inr hg
        · simpa [hg] using Or.inr hf
        · by_cases hfg : f + g = 0
          · exact Or.inl hfg
          right
          intro y
          have hdvr := AlgebraicGeometry.isDiscreteValuationRing_stalk_of_coheight_eq_one y.2
          have := Scheme.ord_add (x := y.1) hfg
          have h1 := hf y
          have h2 := hg y
          simp only [divisorOf, Pi.add_apply] at *
          rw [min_le_iff] at this
          omega
      zero_mem' := Or.inl rfl
      smul_mem' := by
        rintro c f (hf | hf)
        · left; simp [hf]
        · by_cases hc : c = 0
          · left; simp [hc]
          · right
            rw [divisorOf_smul κ h.2 hc]
            exact hf }
  else ⊤

theorem mem_L {D : Div X} [IsNormal X] (hκ : IsConstantField X κ) {f : X.functionField} :
    f ∈ L κ D ↔ f = 0 ∨ Div.IsEffective (divisorOf f + D) := by
  unfold L
  rw [dif_pos ⟨inferInstance, hκ⟩]
  rfl

theorem one_mem_L_zero : (1 : X.functionField) ∈ L κ (0 : Div X) := by
  by_cases h : IsNormal X ∧ IsConstantField X κ
  · obtain ⟨hn, hκ⟩ := h
    rw [mem_L κ hκ]
    right
    intro y
    simp [divisorOf, ord_one]
  · unfold L; rw [dif_neg h]; trivial

theorem mul_mem_L {D D' : Div X} {f g : X.functionField} (hf : f ∈ L κ D) (hg : g ∈ L κ D') :
    f * g ∈ L κ (D + D') := by
  by_cases h : IsNormal X ∧ IsConstantField X κ
  · obtain ⟨hn, hκ⟩ := h
    rw [mem_L κ hκ] at *
    by_cases hf0 : f = 0
    · simp [hf0]
    by_cases hg0 : g = 0
    · simp [hg0]
    right
    have h1 := hf.resolve_left hf0
    have h2 := hg.resolve_left hg0
    intro y
    have := h1 y
    have := h2 y
    simp only [divisorOf, Pi.add_apply] at *
    rw [Scheme.ord_mul hf0 hg0]
    omega
  · unfold L; rw [dif_neg h]; trivial

theorem prod_mem_L {m : ℕ} {D : Div X} (f : Fin m → X.functionField) (hf : ∀ i, f i ∈ L κ D) :
    (∏ i, f i) ∈ L κ (m • D) := by
  induction m with
  | zero => simpa using one_mem_L_zero κ
  | succ m ih =>
    rw [Fin.prod_univ_succ, succ_nsmul']
    exact mul_mem_L κ (hf 0) (ih (fun i => f i.succ) (fun i => hf _))

theorem prod_mem_L' {m : ℕ} {D : Div X} (f : Fin m → X.functionField) (hf : ∀ i, f i ∈ L κ (1 • D)) :
    (∏ i, f i) ∈ L κ (m • D) :=
  prod_mem_L κ f (fun i => by simpa using hf i)

/-- The section ring of `D` is generated in degree one: `L(mD) = L(D)^m` for all `m`. -/
def GeneratedInDegreeOne (D : Div X) : Prop :=
  ∀ m : ℕ, (L κ (m • D) : Submodule κ X.functionField) = L κ (1 • D) ^ m

variable (X) in
/-- The complete linear system `|D|`. -/
def LinSys (D : Div X) : Type u := {E : Div X // E.IsEffective ∧ LinEquiv X E D}

section LinSysEquiv

variable [IsNormal X] (hκ : IsConstantField X κ)

include hκ

theorem divisorOf_mk (D : Div X) (f : L κ D) (hf : f ≠ 0) :
    divisorOf ((Projectivization.mk κ f hf).rep : X.functionField) =
      divisorOf (f : X.functionField) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep κ f hf
  rw [← ha]
  have := divisorOf_smul κ hκ a.ne_zero (f : X.functionField)
  simpa [Units.smul_def] using this

theorem isEffective_divisorOf_add (D : Div X) (v : L κ D) (hv : v ≠ 0) :
    Div.IsEffective (divisorOf (v : X.functionField) + D) :=
  ((mem_L κ hκ).1 v.2).resolve_left (fun h => hv (Subtype.ext h))

/-- The effective divisor `div f + D` attached to a nonzero section. -/
def toLinSys (D : Div X) (v : L κ D) (hv : v ≠ 0) : LinSys X D :=
  ⟨divisorOf (v : X.functionField) + D, isEffective_divisorOf_add κ hκ D v hv,
    ⟨(v : X.functionField), fun h => hv (Subtype.ext h), fun x => by simp [divisorOf]⟩⟩

/-- `ℙ(L(D)) ≃ |D|`, `[f] ↦ div f + D`. -/
def linSysEquiv (D : Div X) : Projectivization κ (L κ D) ≃ LinSys X D :=
  Equiv.ofBijective (fun p => toLinSys κ hκ D p.rep p.rep_nonzero) (by
    constructor
    · intro p q hpq
      induction p using Projectivization.ind with | _ f hf =>
      induction q using Projectivization.ind with | _ g hg =>
      have h1 : divisorOf ((Projectivization.mk κ f hf).rep : X.functionField) + D =
          divisorOf ((Projectivization.mk κ g hg).rep : X.functionField) + D :=
        congrArg Subtype.val hpq
      rw [divisorOf_mk κ hκ, divisorOf_mk κ hκ] at h1
      have h2 : divisorOf (f : X.functionField) = divisorOf (g : X.functionField) := add_right_cancel h1
      have hf0 : (f : X.functionField) ≠ 0 := fun h => hf (Subtype.ext h)
      have hg0 : (g : X.functionField) ≠ 0 := fun h => hg (Subtype.ext h)
      have h3 : Div.IsEffective (divisorOf ((f : X.functionField) * (g : X.functionField)⁻¹)) := by
        intro y
        have := congrFun h2 y
        simp only [divisorOf] at this ⊢
        rw [Scheme.ord_mul hf0 (inv_ne_zero hg0), ord_inv hg0]
        simp [this]
      obtain ⟨c, hc⟩ := (hκ _).1 (Or.inl h3)
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp only [map_zero] at hc
        exact mul_ne_zero hf0 (inv_ne_zero hg0) hc.symm
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨c, Subtype.ext ?_⟩
      simp only [Submodule.coe_smul, Algebra.smul_def, hc]
      field_simp
    · rintro ⟨E, hE, hlin⟩
      obtain ⟨h, h0, hh⟩ := hlin
      have hmem : h ∈ L κ D := by
        rw [mem_L κ hκ]
        right
        intro x
        have := hh x
        have := hE x
        simp only [divisorOf, Pi.add_apply, Pi.sub_apply] at *
        omega
      let v : L κ D := ⟨h, hmem⟩
      have hv : v ≠ 0 := fun e => h0 (congrArg Subtype.val e)
      refine ⟨Projectivization.mk κ v hv, Subtype.ext ?_⟩
      show divisorOf ((Projectivization.mk κ v hv).rep : X.functionField) + D = E
      rw [divisorOf_mk κ hκ]
      funext x
      have := hh x
      simp only [divisorOf, Pi.add_apply, Pi.sub_apply, v] at this ⊢
      omega)

theorem linSysEquiv_mk (D : Div X) (f : L κ D) (hf : f ≠ 0) :
    (linSysEquiv κ hκ D (Projectivization.mk κ f hf)).1 = divisorOf (f : X.functionField) + D := by
  show divisorOf ((Projectivization.mk κ f hf).rep : X.functionField) + D = _
  rw [divisorOf_mk κ hκ]

end LinSysEquiv

/-- Sections in the sweep of a set of lines of `L(D)`. -/
def InSweep {D : Div X} (W : Set (Submodule κ (L κ D))) (f : L κ D) : Prop :=
  f ≠ 0 ∧ ∃ l ∈ W, f ∈ l

end KLOS

end

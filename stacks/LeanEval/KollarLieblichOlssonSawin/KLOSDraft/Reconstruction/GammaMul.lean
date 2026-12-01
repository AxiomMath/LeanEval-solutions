module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.GammaConst

set_option maxSynthPendingDepth 3

/-!
# Multiplicativity of the family `γ_m` (KLOS N4.2.7, algebra)

If the section ring is generated in degree one and `γ_m` sends an `m`-fold product to the product
of the `γ_1`-images, then `γ` is multiplicative on all of the section ring.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Function

universe u

namespace KLOS

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y]

section Span

variable (κ : Type u) [Field κ] [Algebra κ X.functionField] {D : Div X}

theorem mem_span_prod (hgen : GeneratedInDegreeOne κ D) (m : ℕ) (x : X.functionField)
    (hx : x ∈ L κ (m • D)) : x ∈ Submodule.span κ
      (Set.range fun v : Fin m → L κ ((1 : ℕ) • D) => ∏ i, (v i : X.functionField)) := by
  rw [hgen m] at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ r (Submodule.subset_span ⟨Fin.elim0, ?_⟩)
    simp
  | add x y i hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
  | mem_mul a ha i x hx ihx =>
    have key : ∀ y ∈ Submodule.span κ
        (Set.range fun v : Fin i → L κ ((1 : ℕ) • D) => ∏ i, (v i : X.functionField)),
        a * y ∈ Submodule.span κ
          (Set.range fun v : Fin (i + 1) → L κ ((1 : ℕ) • D) => ∏ i, (v i : X.functionField)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy' =>
        obtain ⟨v, rfl⟩ := hy'
        refine Submodule.subset_span ⟨Fin.cons ⟨a, ha⟩ v, ?_⟩
        simp [Fin.prod_univ_succ]
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    exact key x ihx

theorem span_prodL_eq_top (hgen : GeneratedInDegreeOne κ D) (m : ℕ) :
    Submodule.span κ (Set.range (prodL κ : (Fin m → L κ ((1 : ℕ) • D)) → L κ (m • D))) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have h := mem_span_prod κ hgen m y y.2
  have : (y : X.functionField) ∈ Submodule.map (L κ (m • D)).subtype
      (Submodule.span κ (Set.range (prodL κ : (Fin m → L κ ((1 : ℕ) • D)) → L κ (m • D)))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact h
  obtain ⟨z, hz, hzy⟩ := this
  exact (Subtype.ext hzy : z = y) ▸ hz

end Span

section Mul

variable (κX κY : Type u) [Field κX] [Algebra κX X.functionField] [Field κY]
  [Algebra κY Y.functionField] {D : Div X} {D' : Div Y}

/-- Multiplication `L(mD) × L(nD) → L((m+n)D)`. -/
def mulL {m n : ℕ} (f : L κX (m • D)) (g : L κX (n • D)) : L κX ((m + n) • D) :=
  ⟨(f : X.functionField) * g, by rw [add_smul]; exact mul_mem_L κX f.2 g.2⟩

theorem mulL_prodL {m n : ℕ} (v : Fin m → L κX ((1 : ℕ) • D)) (w : Fin n → L κX ((1 : ℕ) • D)) :
    mulL κX (prodL κX v) (prodL κX w) = prodL κX (Fin.append v w) := by
  apply Subtype.ext
  simp only [mulL, coe_prodL, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Multiplicativity on the whole section ring from multiplicativity on products of degree-one
elements. -/
theorem mul_compat (hgen : GeneratedInDegreeOne κX D) (σ : κX ≃+* κY)
    (γ : ∀ m : ℕ, L κX (m • D) →ₛₗ[(σ : κX →+* κY)] L κY (m • D'))
    (φ : L κX ((1 : ℕ) • D) → Y.functionField)
    (hγ : ∀ (m : ℕ) (v : Fin m → L κX ((1 : ℕ) • D)),
      ((γ m (prodL κX v) : L κY (m • D')) : Y.functionField) = ∏ i, φ (v i))
    (m n : ℕ) (f : L κX (m • D)) (g : L κX (n • D)) :
    ((γ (m + n) (mulL κX f g) : L κY ((m + n) • D')) : Y.functionField) =
      ((γ m f : L κY (m • D')) : Y.functionField) * ((γ n g : L κY (n • D')) : Y.functionField) := by
  have hf : f ∈ Submodule.span κX (Set.range (prodL κX : (Fin m → L κX ((1 : ℕ) • D)) →
      L κX (m • D))) := by rw [span_prodL_eq_top κX hgen m]; trivial
  have hg : g ∈ Submodule.span κX (Set.range (prodL κX : (Fin n → L κX ((1 : ℕ) • D)) →
      L κX (n • D))) := by rw [span_prodL_eq_top κX hgen n]; trivial
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨w, rfl⟩ := hg
      rw [mulL_prodL, hγ, hγ, hγ, Fin.prod_univ_add]
      simp [Fin.append_left, Fin.append_right]
    | zero =>
      have : mulL κX (prodL κX v) (0 : L κX (n • D)) = 0 := Subtype.ext (by simp [mulL])
      simp [this]
    | add g g' _ _ hg hg' =>
      have : mulL κX (prodL κX v) (g + g') = mulL κX (prodL κX v) g + mulL κX (prodL κX v) g' :=
        Subtype.ext (by simp [mulL, mul_add])
      rw [this, map_add, map_add, Submodule.coe_add, Submodule.coe_add, hg, hg', mul_add]
    | smul a g _ hg =>
      have : mulL κX (prodL κX v) (a • g) = a • mulL κX (prodL κX v) g :=
        Subtype.ext (by simp [mulL, mul_smul_comm])
      rw [this, map_smulₛₗ, map_smulₛₗ, Submodule.coe_smul, Submodule.coe_smul, hg,
        mul_smul_comm]
  | zero =>
    have : mulL κX (0 : L κX (m • D)) g = 0 := Subtype.ext (by simp [mulL])
    simp [this]
  | add f f' _ _ hf hf' =>
    have : mulL κX (f + f') g = mulL κX f g + mulL κX f' g :=
      Subtype.ext (by simp [mulL, add_mul])
    rw [this, map_add, map_add, Submodule.coe_add, Submodule.coe_add, hf, hf', add_mul]
  | smul a f _ hf =>
    have : mulL κX (a • f) g = a • mulL κX f g :=
      Subtype.ext (by simp [mulL, smul_mul_assoc])
    rw [this, map_smulₛₗ, map_smulₛₗ, Submodule.coe_smul, Submodule.coe_smul, hf,
      smul_mul_assoc]

end Mul

end KLOS

end

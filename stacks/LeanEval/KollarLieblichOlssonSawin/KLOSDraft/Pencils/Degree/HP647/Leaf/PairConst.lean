module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PairDVR
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Classify
import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Local

set_option maxSynthPendingDepth 3

/-!
# Residues of a pencil field at a geometrically integral prime divisor are constants

If `F'` is a pencil field, `y` a geometrically integral prime divisor at which some element of `F'`
vanishes, and `z ∈ F'` has `ord_y z ≥ 0`, then `z ≡ c` modulo the maximal ideal for some `c ∈ k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem algebraMap_mem_V0 (hX : NPVar X k f) (F : PencilField f) (y : CodimOne X) (c : k) :
    letI := functionFieldAlgebra f
    algebraMap k ↥F c ∈ V0 hX F y := by
  letI := functionFieldAlgebra f
  rw [mem_V0_iff]
  by_cases hc : c = 0
  · left; simp [hc]
  · right
    exact (Pcore.ord_algebraMap_k hX c y.1).ge

theorem exists_const_sub (hX : NPVar X k f) (y : CodimOne X) (hy : IsGeomIntegralDiv f y)
    (F : PencilField f) (hF : F.IsPencil f) (w : X.functionField) (hwF : w ∈ F)
    (hw : 0 < X.ord w y.1) (z : X.functionField) (hzF : z ∈ F) (hz0 : z ≠ 0)
    (hz : 0 ≤ X.ord z y.1) :
    ∃ c : k, letI := functionFieldAlgebra f
      algebraMap k X.functionField c - z = 0 ∨
        0 < X.ord (algebraMap k X.functionField c - z) y.1 := by
  letI := functionFieldAlgebra f
  haveI := hX.charZero
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hVtop : V0 hX F y ≠ ⊤ := by
    intro htop
    have : (⟨w, hwF⟩ : ↥F)⁻¹ ∈ V0 hX F y := by rw [htop]; trivial
    rw [mem_V0_iff] at this
    have h1 : ((((⟨w, hwF⟩ : ↥F)⁻¹ : ↥F)) : X.functionField) = w⁻¹ := rfl
    rw [h1, Pcore.ord_inv' hw0] at this
    rcases this with h | h
    · exact inv_ne_zero hw0 h
    · omega
  have hz' : (⟨z, hzF⟩ : ↥F) ∈ V0 hX F y := (mem_V0_iff hX F y _).2 (Or.inr hz)
  obtain ⟨g, hg0, hg⟩ := Pencils.exists_poly_mem_nonunits hF (V0 hX F y) hVtop
    (fun c => algebraMap_mem_V0 hX F y c) hz'
  rw [ValuationSubring.mem_nonunits_iff_or] at hg
  have hgK : (((Polynomial.aeval (⟨z, hzF⟩ : ↥F)) g : ↥F) : X.functionField) =
      Polynomial.aeval z g :=
    (Polynomial.aeval_algHom_apply F.val (⟨z, hzF⟩ : ↥F) g).symm
  -- the element `aeval z g` is zero or has positive order
  have hpos : Polynomial.aeval z g = 0 ∨ 0 < X.ord (Polynomial.aeval z g) y.1 := by
    by_cases h0 : Polynomial.aeval z g = 0
    · left; exact h0
    · right
      rcases hg with h | h
      · exfalso; apply h0; rw [← hgK, h]; rfl
      · rw [mem_V0_iff] at h
        have h0' : (((Polynomial.aeval (⟨z, hzF⟩ : ↥F)) g : ↥F) : X.functionField) ≠ 0 := by
          rw [hgK]; exact h0
        have e : ((((Polynomial.aeval (⟨z, hzF⟩ : ↥F)) g)⁻¹ : ↥F) : X.functionField) =
            (((Polynomial.aeval (⟨z, hzF⟩ : ↥F)) g : ↥F) : X.functionField)⁻¹ := rfl
        rw [e, Pcore.ord_inv' h0', hgK] at h
        push Not at h
        have := h.2
        omega
  -- pass to the stalk
  obtain ⟨a₀, ha₀⟩ := (Pcore.mem_range_stalk_iff hX y hz0).2 hz
  have hg0' : ∀ b : X.presheaf.stalk y.1,
      algebraMap (X.presheaf.stalk y.1) X.functionField (Polynomial.eval₂ (stalkConst f y.1) b g) =
        Polynomial.aeval (algebraMap (X.presheaf.stalk y.1) X.functionField b) g := by
    intro b
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext c
    exact algebraMap_stalkConst y.1 c
  have hmax : Polynomial.eval₂ (stalkConst f y.1) a₀ g ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk y.1) := by
    haveI := Pcore.dvr_stalk hX y
    by_contra hnm
    have hunit : IsUnit (Polynomial.eval₂ (stalkConst f y.1) a₀ g) := by
      by_contra h; exact hnm ((IsLocalRing.mem_maximalIdeal _).2 h)
    have e := hg0' a₀
    rw [ha₀] at e
    rcases hpos with h | h
    · rw [h] at e
      exact hunit.ne_zero ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).1 e)
    · rw [← e] at h
      obtain ⟨w', hw'⟩ := hunit.exists_right_inv
      have hb0 : Polynomial.eval₂ (stalkConst f y.1) a₀ g ≠ 0 := hunit.ne_zero
      have hw0' : w' ≠ 0 := by rintro rfl; simp at hw'
      have o1 := Stacks.BombieriStepanov.ord_algebraMap_nonneg y.2 hw0'
      have o2 := Stacks.BombieriStepanov.ord_algebraMap_nonneg y.2 hb0
      have h3 : algebraMap (X.presheaf.stalk y.1) X.functionField (Polynomial.eval₂ (stalkConst f y.1) a₀ g) *
          algebraMap (X.presheaf.stalk y.1) X.functionField w' = 1 := by
        rw [← map_mul, hw', map_one]
      have hbK : algebraMap (X.presheaf.stalk y.1) X.functionField (Polynomial.eval₂ (stalkConst f y.1) a₀ g) ≠ 0 := by
        simpa using hb0
      have hwK : algebraMap (X.presheaf.stalk y.1) X.functionField w' ≠ 0 := by simpa using hw0'
      have h4 := congrArg (fun t => X.ord t y.1) h3
      simp only [Scheme.ord_mul hbK hwK, Pcore.ord_one', Pi.zero_apply] at h4
      omega
  obtain ⟨c, hc⟩ := exists_const_sub_mem_maximal y hy a₀ g hg0 hmax
  refine ⟨c, ?_⟩
  have e1 : algebraMap k X.functionField c - z = - algebraMap (X.presheaf.stalk y.1) X.functionField
      (a₀ - stalkConst f y.1 c) := by
    rw [map_sub, ha₀, algebraMap_stalkConst]; ring
  by_cases h0 : a₀ - stalkConst f y.1 c = 0
  · left; rw [e1, h0]; simp
  · right
    haveI := Pcore.dvr_stalk hX y
    have := Stacks.BombieriStepanov.one_le_ord_algebraMap y.2 h0 hc
    have hne : algebraMap (X.presheaf.stalk y.1) X.functionField (a₀ - stalkConst f y.1 c) ≠ 0 := by
      exact fun h => h0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).1 h)
    rw [e1, Pcore.ord_neg' hne]
    omega

/-- Orders `≥ n` are closed under addition inside a pencil field (`ord_y π = 1`, `π ∈ F`). -/
theorem ord_add_ge (hX : NPVar X k f) (F : PencilField f) (y : CodimOne X) (π : X.functionField)
    (hπF : π ∈ F) (hπ : X.ord π y.1 = 1) (n : ℕ) (A B : X.functionField) (hA : A ∈ F)
    (hB : B ∈ F) (hA' : A = 0 ∨ (n : ℤ) ≤ X.ord A y.1) (hB' : B = 0 ∨ (n : ℤ) ≤ X.ord B y.1) :
    A + B = 0 ∨ (n : ℤ) ≤ X.ord (A + B) y.1 := by
  letI := functionFieldAlgebra f
  by_cases hAB : A + B = 0
  · left; exact hAB
  right
  have hπ0 : π ≠ 0 := by rintro rfl; simp at hπ
  have hpn : π ^ n ≠ 0 := pow_ne_zero n hπ0
  have hpnF : π ^ n ∈ F := pow_mem hπF n
  have key : ∀ C : X.functionField, ∀ hC : C ∈ F, (C = 0 ∨ (n : ℤ) ≤ X.ord C y.1) →
      (⟨C / π ^ n, F.div_mem hC hpnF⟩ : ↥F) ∈ V0 hX F y := by
    intro C hC hC'
    rw [mem_V0_iff]
    simp only
    rcases hC' with h | h
    · left; simp [h]
    · by_cases hC0 : C = 0
      · left; simp [hC0]
      · right
        rw [div_eq_mul_inv, Scheme.ord_mul hC0 (inv_ne_zero hpn), Pcore.ord_inv' hpn,
          ord_pow_pair hπ0, hπ]
        omega
  have h1 := (V0 hX F y).add_mem _ _ (key A hA hA') (key B hB hB')
  rw [mem_V0_iff] at h1
  have e : ((⟨A / π ^ n, F.div_mem hA hpnF⟩ + ⟨B / π ^ n, F.div_mem hB hpnF⟩ : ↥F) : X.functionField)
      = (A + B) / π ^ n := by
    simp [add_div]
  rw [e] at h1
  rcases h1 with h | h
  · exfalso
    rw [div_eq_zero_iff] at h
    rcases h with h | h
    · exact hAB h
    · exact hpn h
  · rw [div_eq_mul_inv, Scheme.ord_mul hAB (inv_ne_zero hpn), Pcore.ord_inv' hpn,
      ord_pow_pair hπ0, hπ] at h
    omega

end KLOS.HP647.Leaf

end

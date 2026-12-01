module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.PencilOrd
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.RelClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PairResidue

set_option maxSynthPendingDepth 3

/-!
# The discrete valuation ring `F ∩ 𝒪_{X,y}` of a pencil field with `ord_y u = 1`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- `F ∩ 𝒪_{X,y}` as a valuation subring of `F`. -/
def V0 (hX : NPVar X k f) (F : PencilField f) (y : CodimOne X) : ValuationSubring ↥F where
  toSubring := (pRing f F y.1).comap (algebraMap ↥F X.functionField)
  mem_or_inv_mem' a := by
    by_cases ha : a = 0
    · left; subst ha; exact Subring.zero_mem _
    have ha' : (a : X.functionField) ≠ 0 := by simpa using ha
    have h1 := Pcore.mem_pRing_iff hX F y ha'
    have h2 := Pcore.mem_pRing_iff hX F y (inv_ne_zero ha')
    have h3 := Pcore.ord_inv' ha' y.1
    show (a : X.functionField) ∈ pRing f F y.1 ∨ ((a⁻¹ : ↥F) : X.functionField) ∈ pRing f F y.1
    rw [h1, show ((a⁻¹ : ↥F) : X.functionField) = (a : X.functionField)⁻¹ from rfl, h2, h3]
    have := a.2
    simp only [this, true_and, inv_mem_iff]
    omega

theorem mem_V0_iff (hX : NPVar X k f) (F : PencilField f) (y : CodimOne X) (a : ↥F) :
    a ∈ V0 hX F y ↔ (a : X.functionField) = 0 ∨ 0 ≤ X.ord (a : X.functionField) y.1 := by
  by_cases ha : a = 0
  · subst ha; simp only [ZeroMemClass.coe_zero, true_or, iff_true]; exact Subring.zero_mem _
  have ha' : (a : X.functionField) ≠ 0 := by simpa using ha
  show (a : X.functionField) ∈ pRing f F y.1 ↔ _
  rw [Pcore.mem_pRing_iff hX F y ha']
  simp [ha', a.2]

theorem ord_pow_pair {a : X.functionField} (ha : a ≠ 0) (m : ℕ) (y : X) :
    X.ord (a ^ m) y = m * X.ord a y := by
  induction m with
  | zero => simp [Pcore.ord_one']
  | succ m ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero m ha) ha, ih]; push_cast; ring

section DVR

variable (hX : NPVar X k f) (F : PencilField f) (y : CodimOne X)

theorem V0_isUnit_of_ord_eq_zero (z : V0 hX F y) (hz : ((z : ↥F) : X.functionField) ≠ 0)
    (h0 : X.ord ((z : ↥F) : X.functionField) y.1 = 0) : IsUnit z := by
  have hzF : (z : ↥F) ≠ 0 := by intro h; apply hz; simp [h]
  have hinv : (z : ↥F)⁻¹ ∈ V0 hX F y := by
    rw [mem_V0_iff]
    right
    rw [show (((z : ↥F)⁻¹ : ↥F) : X.functionField) = ((z : ↥F) : X.functionField)⁻¹ from rfl,
      Pcore.ord_inv' hz, h0]; simp
  refine isUnit_iff_exists_inv.2 ⟨⟨(z : ↥F)⁻¹, hinv⟩, ?_⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ hzF

theorem V0_ord_eq_zero_of_isUnit (z : V0 hX F y) (hz : IsUnit z) :
    X.ord ((z : ↥F) : X.functionField) y.1 = 0 := by
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hz
  have hz0 : ((z : ↥F) : X.functionField) ≠ 0 := by
    intro h
    have := congrArg (fun a : V0 hX F y => ((a : ↥F) : X.functionField)) hw
    simp [h] at this
  have hw0 : ((w : ↥F) : X.functionField) ≠ 0 := by
    intro h
    have := congrArg (fun a : V0 hX F y => ((a : ↥F) : X.functionField)) hw
    simp [h] at this
  have h1 := congrArg (fun a : V0 hX F y => X.ord ((a : ↥F) : X.functionField) y.1) hw
  have h2 : ((z * w : V0 hX F y) : ↥F) = (z : ↥F) * (w : ↥F) := rfl
  rw [show ((z * w : V0 hX F y) : X.functionField) = ((z : ↥F) : X.functionField) *
      ((w : ↥F) : X.functionField) from rfl, Scheme.ord_mul hz0 hw0] at h1
  have h3 : ((1 : V0 hX F y) : X.functionField) = 1 := rfl
  rw [h3, Pcore.ord_one'] at h1
  have a1 := (mem_V0_iff hX F y z).1 z.2
  have a2 := (mem_V0_iff hX F y w).1 w.2
  simp only [hz0, hw0, false_or] at a1 a2
  simp only [Pi.zero_apply] at h1
  omega

theorem isDVR_V0 (π : ↥F) (hπ : X.ord (π : X.functionField) y.1 = 1) :
    IsDiscreteValuationRing ↥(V0 hX F y) := by
  have hπ0 : (π : X.functionField) ≠ 0 := by
    intro h; rw [h] at hπ; simp at hπ
  have hπV : π ∈ V0 hX F y := (mem_V0_iff hX F y π).2 (Or.inr (by omega))
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨⟨π, hπV⟩, ?_, ?_⟩
  · refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := V0_ord_eq_zero_of_isUnit hX F y _ hu
      simp only at this
      omega
    · have hab' : (π : X.functionField) = ((a : ↥F) : X.functionField) *
          ((b : ↥F) : X.functionField) := congrArg (fun z : V0 hX F y => ((z : ↥F) : X.functionField)) hab
      have ha0 : ((a : ↥F) : X.functionField) ≠ 0 := by
        intro h; rw [h, zero_mul] at hab'; exact hπ0 hab'
      have hb0 : ((b : ↥F) : X.functionField) ≠ 0 := by
        intro h; rw [h, mul_zero] at hab'; exact hπ0 hab'
      have h1 : X.ord (π : X.functionField) y.1 = X.ord ((a : ↥F) : X.functionField) y.1 +
          X.ord ((b : ↥F) : X.functionField) y.1 := by
        rw [hab', Scheme.ord_mul ha0 hb0]
      have a1 := (mem_V0_iff hX F y a).1 a.2
      have a2 := (mem_V0_iff hX F y b).1 b.2
      simp only [ha0, hb0, false_or] at a1 a2
      by_cases h : X.ord ((a : ↥F) : X.functionField) y.1 = 0
      · exact Or.inl (V0_isUnit_of_ord_eq_zero hX F y a ha0 h)
      · exact Or.inr (V0_isUnit_of_ord_eq_zero hX F y b hb0 (by omega))
  · intro x hx
    have hxF : (x : ↥F) ≠ 0 := fun h => hx (Subtype.ext h)
    have hxK : ((x : ↥F) : X.functionField) ≠ 0 := by simpa using hxF
    have hx1 := (mem_V0_iff hX F y x).1 x.2
    simp only [hxK, false_or] at hx1
    refine ⟨((X.ord ((x : ↥F) : X.functionField) y.1).toNat), ?_⟩
    have hπF : π ≠ 0 := by intro h; apply hπ0; simp [h]
    set n := (X.ord ((x : ↥F) : X.functionField) y.1).toNat with hn
    have hnx : (n : ℤ) = X.ord ((x : ↥F) : X.functionField) y.1 := by omega
    have e : (((x : ↥F) / π ^ n : ↥F) : X.functionField) =
        ((x : ↥F) : X.functionField) * ((π : X.functionField) ^ n)⁻¹ := by
      simp [div_eq_mul_inv]
    have hw0 : (((x : ↥F) / π ^ n : ↥F) : X.functionField) ≠ 0 := by
      rw [e]; exact mul_ne_zero hxK (inv_ne_zero (pow_ne_zero n hπ0))
    have hword : X.ord (((x : ↥F) / π ^ n : ↥F) : X.functionField) y.1 = 0 := by
      rw [e, Scheme.ord_mul hxK (inv_ne_zero (pow_ne_zero n hπ0)), Pcore.ord_inv' (pow_ne_zero n hπ0),
        ord_pow_pair hπ0, hπ]
      omega
    have hwV : ((x : ↥F) / π ^ n : ↥F) ∈ V0 hX F y := (mem_V0_iff hX F y _).2 (Or.inr (by omega))
    have hu := V0_isUnit_of_ord_eq_zero hX F y ⟨_, hwV⟩ hw0 hword
    refine ⟨hu.unit, ?_⟩
    apply Subtype.ext
    show (π ^ n : ↥F) * ((x : ↥F) / π ^ n) = (x : ↥F)
    have : (π ^ n : ↥F) ≠ 0 := pow_ne_zero _ hπF
    field_simp

end DVR

end KLOS.HP647.Leaf

end

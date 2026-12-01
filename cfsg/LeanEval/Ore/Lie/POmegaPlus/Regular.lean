module

public import LeanEval.Ore.Lie.POmegaPlus.RegularAux
public import LeanEval.Ore.Lie.POmegaPlus.RegularField
public import LeanEval.Ore.Lie.G2.Regular

/-!
# A regular torus element of `Ω⁺_{2n}(K)`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

variable {n : ℕ} {K : Type} [Field K]

theorem torusFn_ne (t : Fin n → Kˣ) (ht : ∀ i j, i ≠ j → t i ≠ t j ∧ t i ≠ (t j)⁻¹)
    (a b : Fin n ⊕ Fin n) (hab : a ≠ b) (hnp : ¬ Paired a b) : torusFn t a ≠ torusFn t b := by
  rcases a with i | i <;> rcases b with j | j
  · have : i ≠ j := fun h => hab (by rw [h])
    exact (ht i j this).1
  · have : i ≠ j := fun h => hnp ((paired_inl_inr i j).2 h)
    exact (ht i j this).2
  · have : i ≠ j := fun h => hnp ((paired_inr_inl i j).2 h)
    intro h
    exact (ht j i (Ne.symm this)).2 (by simpa [torusFn] using h.symm)
  · have : i ≠ j := fun h => hab (by rw [h])
    intro h
    exact (ht i j this).1 (by simpa [torusFn] using h)

theorem centralizer_entry_zero (t : Fin n → Kˣ) (ht : ∀ i j, i ≠ j → t i ≠ t j ∧ t i ≠ (t j)⁻¹)
    (A : GL (Fin n ⊕ Fin n) K) (hc : torus t * A = A * torus t) (a b : Fin n ⊕ Fin n)
    (hab : a ≠ b) (hnp : ¬ Paired a b) : (A : Matrix _ _ K) a b = 0 := by
  by_contra hx
  have e := congrArg (fun M : GL (Fin n ⊕ Fin n) K => (M : Matrix _ _ K) a b) hc
  simp only [torus_apply, diag_mul_apply, mul_diag_apply] at e
  have : (torusFn t a : K) = torusFn t b :=
    mul_right_cancel₀ hx (by rw [e]; ring)
  exact torusFn_ne t ht a b hab hnp (Units.ext this)

theorem torus_conj_triRel (t : Fin n → Kˣ) (r : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop)
    (A : GL (Fin n ⊕ Fin n) K) (hA : triRel r (A : Matrix _ _ K)) :
    triRel r ((torus t * A * (torus t)⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) := by
  have key : ∀ a b, ((torus t * A * (torus t)⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) a b =
      torusFn t a * (A : Matrix _ _ K) a b * ((torusFn t b)⁻¹ : Kˣ) := by
    intro a b
    rw [torus_apply]; exact diag_conj_apply _ _ _ _
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · rw [key, hA.1]; simp
  · rw [key, hA.2 a b hab]; simp

theorem torus_centralizer_trivial_isom (t : Fin n → Kˣ)
    (ht : ∀ i j, i ≠ j → t i ≠ t j ∧ t i ≠ (t j)⁻¹) (A : GL (Fin n ⊕ Fin n) K)
    (hI : A ∈ isomSub (StatedQuadPlus n K))
    (hd : ∀ i, (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i i = 1)
    (hc : torus t * A = A * torus t) : A = 1 :=
  Units.ext (eq_one_of_isom (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) hI hd
    fun a b hab hnp => centralizer_entry_zero t ht A hc a b hab hnp)

theorem torus_centralizer_trivial (t : Fin n → Kˣ)
    (ht : ∀ i j, i ≠ j → t i ≠ t j ∧ t i ≠ (t j)⁻¹) (A : GL (Fin n ⊕ Fin n) K)
    (hΩ : A ∈ StatedOmega (StatedQuadPlus n K))
    (hd : ∀ i, (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i i = 1)
    (hc : torus t * A = A * torus t) : A = 1 :=
  torus_centralizer_trivial_isom t ht A (statedOmega_le_isomSub _ hΩ) hd hc

/-- **Piece 1 (regular torus), field-theoretic version.** -/
theorem exists_regular_torus_omega (hn : 2 ≤ n) [Finite K] (hq : 2 * n + 1 ≤ Nat.card K) :
    ∃ h : GL (Fin n ⊕ Fin n) K, h ∈ StatedOmega (StatedQuadPlus n K) ∧
      (∀ u ∈ uSet n K, ∃ x ∈ StatedOmega (StatedQuadPlus n K), u = x⁻¹ * h * x * h⁻¹) ∧
      (∀ v ∈ vSet n K, ∃ y ∈ StatedOmega (StatedQuadPlus n K), v = h * y * h⁻¹ * y⁻¹) := by
  obtain ⟨t, ht, hsq⟩ := exists_regular_torus n hn K hq
  have hΩ : (torus t : GL (Fin n ⊕ Fin n) K) ∈ StatedOmega (StatedQuadPlus n K) :=
    torus_mem_omega hn t hsq
  have hnorm : ∀ u : GL (Fin n ⊕ Fin n) K, u ∈ StatedOmega (StatedQuadPlus n K) →
      torus t * u * (torus t)⁻¹ ∈ StatedOmega (StatedQuadPlus n K) := fun u hu =>
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hΩ hu) (Subgroup.inv_mem _ hΩ)
  refine ⟨torus t, hΩ, ?_, ?_⟩
  · have := exists_regU (uGrp n K) (torus t)
      (fun u hu => mem_uGrp.2 ⟨hnorm u (mem_uGrp.1 hu).1,
        torus_conj_triRel t (fun a b => hypPos n a < hypPos n b) u (mem_uGrp.1 hu).2⟩)
      (fun u hu hc => torus_centralizer_trivial t ht u (mem_uGrp.1 hu).1 (mem_uGrp.1 hu).2.1 hc)
    intro u hu
    obtain ⟨x, hx, e⟩ := this u (mem_uGrp.2 hu)
    exact ⟨x, (mem_uGrp.1 hx).1, e⟩
  · have := exists_regV (vGrp n K) (torus t)
      (fun u hu => mem_vGrp.2 ⟨hnorm u (mem_vGrp.1 hu).1,
        torus_conj_triRel t (fun a b => hypPos n b < hypPos n a) u (mem_vGrp.1 hu).2⟩)
      (fun u hu hc => torus_centralizer_trivial t ht u (mem_vGrp.1 hu).1 (mem_vGrp.1 hu).2.1 hc)
    intro v hv
    obtain ⟨x, hx, e⟩ := this v (mem_vGrp.2 hv)
    exact ⟨x, (mem_vGrp.1 hx).1, e⟩

end CFSG.LeanEval.Ore

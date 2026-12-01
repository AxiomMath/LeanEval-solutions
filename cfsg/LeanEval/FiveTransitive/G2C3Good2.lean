module

public import LeanEval.FiveTransitive.G2C3Irr2

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

namespace HD

variable {K F : Type} [Group K] [Field F] {D : HD K F} [Fintype F] [Finite K]

/-- `g` acts on the radical, on coordinates, by `T`. -/
@[expose] def Good2 (hinj : Function.Injective D.ι) (g : K) (T : F × F →+ F × F) : Prop :=
  ∀ x ∈ D.Ez, g * x * g⁻¹ ∈ D.Ez ∧ D.prf (g * x * g⁻¹) = T (D.prf x)

theorem Good.good2 (hinj : Function.Injective D.ι) {g : K} {μ ν φ ψ : F →+ F}
    (h : D.Good g μ ν φ ψ) : Good2 hinj g (Tmap μ ν φ ψ) :=
  fun _ hx => (h.Ez_le_Pg hinj hx).2

theorem Good2.mul {hinj : Function.Injective D.ι} {g1 g2 : K} {T1 T2 : F × F →+ F × F}
    (h1 : Good2 hinj g1 T1) (h2 : Good2 hinj g2 T2) : Good2 hinj (g1 * g2) (T1.comp T2) := by
  intro x hx
  have e : g1 * g2 * x * (g1 * g2)⁻¹ = g1 * (g2 * x * g2⁻¹) * g1⁻¹ := by group
  obtain ⟨a, b⟩ := h2 x hx
  obtain ⟨c, d⟩ := h1 _ a
  rw [e]
  exact ⟨c, by rw [d, b]; rfl⟩

theorem exists_Az_form (hinj : Function.Injective D.ι) {y : K} (hy : y ∈ D.Ez) :
    ∃ e ∈ D.Az, y = D.X 0 (D.prf y).1 * D.X 3 (D.prf y).2 * e := by
  refine ⟨(D.X 0 (D.prf y).1 * D.X 3 (D.prf y).2)⁻¹ * y, ?_, by group⟩
  have hm : D.X 0 (D.prf y).1 * D.X 3 (D.prf y).2 ∈ D.Ez := D.Ez.mul_mem (X0_mem _) (X3_mem _)
  have hmem : (D.X 0 (D.prf y).1 * D.X 3 (D.prf y).2)⁻¹ * y ∈ D.Ez := D.Ez.mul_mem (D.Ez.inv_mem hm) hy
  rw [← prf_eq_zero_iff hinj hmem, prf_mul hinj (D.Ez.inv_mem hm) hy, prf_inv hinj hm,
    prf_mul hinj (X0_mem _) (X3_mem _), prf_X0 hinj, prf_X3 hinj]
  ext <;> simp

theorem Good2.toGood {hinj : Function.Injective D.ι} {g : K} {μ ν φ ψ : F →+ F}
    (h : Good2 hinj g (Tmap μ ν φ ψ)) (hZ : ∀ c, ∃ c', g * D.Zc c * g⁻¹ = D.Zc c') :
    D.Good g μ ν φ ψ := by
  refine ⟨fun a => ?_, fun b => ?_, fun a => ?_, fun a => ?_, hZ⟩
  · obtain ⟨hy, hp⟩ := h _ (X0_mem a)
    obtain ⟨e, he, hy'⟩ := exists_Az_form hinj hy
    rw [hp, prf_X0 hinj] at hy'
    refine ⟨e, he, ?_⟩
    rw [hy']; simp [Tmap_apply]
  · obtain ⟨hy, hp⟩ := h _ (X3_mem b)
    obtain ⟨e, he, hy'⟩ := exists_Az_form hinj hy
    rw [hp, prf_X3 hinj] at hy'
    refine ⟨e, he, ?_⟩
    rw [hy']; simp [Tmap_apply]
  · obtain ⟨hy, hp⟩ := h _ (D.Az_le_Ez (X1_mem a))
    rw [prf_Az hinj (X1_mem a), map_zero] at hp
    exact (prf_eq_zero_iff hinj hy).1 hp
  · obtain ⟨hy, hp⟩ := h _ (D.Az_le_Ez (X2_mem a))
    rw [prf_Az hinj (X2_mem a), map_zero] at hp
    exact (prf_eq_zero_iff hinj hy).1 hp

end HD

end CFSG.Applications.LeanEval.FiveTransitive

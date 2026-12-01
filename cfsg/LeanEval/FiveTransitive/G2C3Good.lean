module

public import LeanEval.FiveTransitive.G2C3Irr

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

namespace HD

variable {K F : Type} [Group K] [Field F] (D : HD K F)

/-- An element acting on the radical modulo `A` by a `2 × 2` unipotent-type matrix. -/
@[expose] def Good (g : K) (μ ν φ ψ : F →+ F) : Prop :=
  (∀ a, ∃ e ∈ D.Az, g * D.X 0 a * g⁻¹ = D.X 0 (μ a) * D.X 3 (φ a) * e) ∧
  (∀ b, ∃ e ∈ D.Az, g * D.X 3 b * g⁻¹ = D.X 0 (ψ b) * D.X 3 (ν b) * e) ∧
  (∀ a, g * D.X 1 a * g⁻¹ ∈ D.Az) ∧ (∀ a, g * D.X 2 a * g⁻¹ ∈ D.Az) ∧
  (∀ c, ∃ c', g * D.Zc c * g⁻¹ = D.Zc c')

/-- The induced map on coordinates. -/
@[expose] def Tmap (μ ν φ ψ : F →+ F) : F × F →+ F × F :=
  AddMonoidHom.mk' (fun v => (μ v.1 + ψ v.2, ν v.2 + φ v.1)) (by
    intro a b; ext <;> simp <;> ring)

theorem Tmap_apply (μ ν φ ψ : F →+ F) (v : F × F) :
    Tmap μ ν φ ψ v = (μ v.1 + ψ v.2, ν v.2 + φ v.1) := rfl

variable {D}

/-- The subgroup of elements of the radical compatible with the coordinate action of `g`. -/
@[expose] def Pg (hinj : Function.Injective D.ι) (g : K) (T : F × F →+ F × F) : Subgroup K where
  carrier := {x | x ∈ D.Ez ∧ g * x * g⁻¹ ∈ D.Ez ∧ D.prf (g * x * g⁻¹) = T (D.prf x)}
  one_mem' := by
    refine ⟨D.Ez.one_mem, by simpa using D.Ez.one_mem, ?_⟩
    simp [prf_one hinj]
  mul_mem' := fun {x y} hx hy => by
    have e : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    refine ⟨D.Ez.mul_mem hx.1 hy.1, ?_, ?_⟩
    · rw [e]; exact D.Ez.mul_mem hx.2.1 hy.2.1
    · rw [e, prf_mul hinj hx.2.1 hy.2.1, hx.2.2, hy.2.2, prf_mul hinj hx.1 hy.1, map_add]
  inv_mem' := fun {x} hx => by
    have e : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    refine ⟨D.Ez.inv_mem hx.1, ?_, ?_⟩
    · rw [e]; exact D.Ez.inv_mem hx.2.1
    · rw [e, prf_inv hinj hx.2.1, prf_inv hinj hx.1, hx.2.2, map_neg]

theorem mem_Pg {hinj : Function.Injective D.ι} {g : K} {T : F × F →+ F × F} {x : K} :
    x ∈ Pg hinj g T ↔ x ∈ D.Ez ∧ g * x * g⁻¹ ∈ D.Ez ∧ D.prf (g * x * g⁻¹) = T (D.prf x) := Iff.rfl

theorem Zc_mem_Ez (c : F) : D.Zc c ∈ D.Ez := D.Az_le_Ez (D.Zc_mem_Az c)

theorem prf_Az (hinj : Function.Injective D.ι) {x : K} (hx : x ∈ D.Az) : D.prf x = 0 :=
  (prf_eq_zero_iff hinj (D.Az_le_Ez hx)).2 hx

theorem Pg_of_Az (hinj : Function.Injective D.ι) {g : K} {T : F × F →+ F × F} {x : K}
    (hx : x ∈ D.Az) (hgx : g * x * g⁻¹ ∈ D.Az) : x ∈ Pg hinj g T := by
  refine ⟨D.Az_le_Ez hx, D.Az_le_Ez hgx, ?_⟩
  rw [prf_Az hinj hx, prf_Az hinj hgx, map_zero]

variable [Fintype F] [Finite K]

theorem Good.Ez_le_Pg (hinj : Function.Injective D.ι) {g : K} {μ ν φ ψ : F →+ F} (h : D.Good g μ ν φ ψ) :
    D.Ez ≤ Pg hinj g (Tmap μ ν φ ψ) := by
  rintro _ ⟨p, rfl⟩
  rw [ι_pair]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_) (Subgroup.mul_mem _ ?_ ?_)
  · -- X0
    obtain ⟨e, he, hx⟩ := h.1 p.1.a
    refine ⟨X0_mem _, ?_, ?_⟩
    · rw [hx]
      exact D.Ez.mul_mem (D.Ez.mul_mem (X0_mem _) (X3_mem _)) (D.Az_le_Ez he)
    · rw [hx, prf_mul hinj (D.Ez.mul_mem (X0_mem _) (X3_mem _)) (D.Az_le_Ez he),
        prf_mul hinj (X0_mem _) (X3_mem _), prf_Az hinj he]
      simp only [prf_X0 hinj, prf_X3 hinj, Tmap_apply, map_zero]
      ext <;> simp
  · obtain ⟨e, he, hx⟩ := h.2.1 p.1.b
    refine ⟨X3_mem _, ?_, ?_⟩
    · rw [hx]
      exact D.Ez.mul_mem (D.Ez.mul_mem (X0_mem _) (X3_mem _)) (D.Az_le_Ez he)
    · rw [hx, prf_mul hinj (D.Ez.mul_mem (X0_mem _) (X3_mem _)) (D.Az_le_Ez he),
        prf_mul hinj (X0_mem _) (X3_mem _), prf_Az hinj he]
      simp only [prf_X0 hinj, prf_X3 hinj, Tmap_apply, map_zero]
      ext <;> simp
  · refine Pg_of_Az hinj (D.Zc_mem_Az _) ?_
    obtain ⟨c', hc'⟩ := h.2.2.2.2 p.1.c
    rw [hc']; exact D.Zc_mem_Az _
  · exact Pg_of_Az hinj (X1_mem _) (h.2.2.1 _)
  · exact Pg_of_Az hinj (X2_mem _) (h.2.2.2.1 _)

theorem Good.conj_Ez (hinj : Function.Injective D.ι) {g : K} {μ ν φ ψ : F →+ F} (h : D.Good g μ ν φ ψ)
    {x : K} (hx : x ∈ D.Ez) : g * x * g⁻¹ ∈ D.Ez :=
  (h.Ez_le_Pg hinj hx).2.1

theorem Good.prf_conj (hinj : Function.Injective D.ι) {g : K} {μ ν φ ψ : F →+ F} (h : D.Good g μ ν φ ψ)
    {x : K} (hx : x ∈ D.Ez) : D.prf (g * x * g⁻¹) = Tmap μ ν φ ψ (D.prf x) :=
  (h.Ez_le_Pg hinj hx).2.2

theorem Good.conj_Az (hinj : Function.Injective D.ι) {g : K} {μ ν φ ψ : F →+ F} (h : D.Good g μ ν φ ψ)
    {x : K} (hx : x ∈ D.Az) : g * x * g⁻¹ ∈ D.Az := by
  have h1 := h.conj_Ez hinj (D.Az_le_Ez hx)
  rw [← prf_eq_zero_iff hinj h1, h.prf_conj hinj (D.Az_le_Ez hx), prf_Az hinj hx, map_zero]

end HD

end CFSG.Applications.LeanEval.FiveTransitive

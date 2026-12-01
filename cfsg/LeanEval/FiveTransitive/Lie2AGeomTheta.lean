module

public import LeanEval.FiveTransitive.Lie2AGeomCount

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

/-- `g v₀ - v₀` for `g` in the unipotent radical. -/
@[expose] def ygv (σ : K ≃+* K) (e v0 : Fin n → K) (g : Eg σ e) : Fin n → K := g.1 • v0 - v0

theorem ygv_perp (hσ : ∀ c, σ (σ c) = c) (v0 : Fin n → K) (g : Eg σ e) :
    herm σ e (ygv σ e v0 g) = 0 := by
  have := (mem_Eg.mp g.2).1
  rw [ygv, herm_sub_right, ← herm_smul_smul σ g.1 e v0, this, sub_self]

theorem ygv_mul (hσ : ∀ c, σ (σ c) = c) (v0 : Fin n → K) (g h : Eg σ e) :
    ∃ c : K, ygv σ e v0 (g * h) = ygv σ e v0 g + ygv σ e v0 h + c • e := by
  obtain ⟨-, hg'⟩ := mem_Eg.mp g.2
  obtain ⟨c, hc⟩ := hg' (ygv σ e v0 h) (ygv_perp hσ v0 h)
  refine ⟨c, ?_⟩
  have h1 : h.1 • v0 = v0 + ygv σ e v0 h := by simp [ygv]
  show (g.1 * h.1) • v0 - v0 = (g.1 • v0 - v0) + (h.1 • v0 - v0) + c • e
  rw [mul_smul]
  have h2 : g.1 • (h.1 • v0) = g.1 • v0 + (ygv σ e v0 h + c • e) := by
    rw [h1, smul_add, hc]
  rw [h2, h1]
  simp only [ygv]
  abel

/-- `ygv` as an element of `e^⊥`. -/
@[expose] def ygP (hσ : ∀ c, σ (σ c) = c) (v0 : Fin n → K) (g : Eg σ e) : perp σ e :=
  ⟨ygv σ e v0 g, mem_perp.mpr (ygv_perp hσ v0 g)⟩

/-- The line `Ke` inside `e^⊥` (as a submodule of the subtype). -/
@[expose] def lineP (σ : K ≃+* K) (e : Fin n → K) : Submodule K (perp σ e) :=
  (Submodule.span K {e}).comap (perp σ e).subtype

/-- The homomorphism `E → E/Z ≅ Y`, `g ↦ π(g v₀ - v₀)`. -/
@[expose] noncomputable def thetaHom (hσ : ∀ c, σ (σ c) = c) (he : herm σ e e = 0) (v0 : Fin n → K)
    (q : Submodule K (perp σ e)) (hq : IsCompl q (lineP σ e)) : Eg σ e →* Multiplicative q where
  toFun g := Multiplicative.ofAdd (q.projectionOnto (lineP σ e) hq (ygP hσ v0 g))
  map_one' := by
    have : ygP hσ v0 (1 : Eg σ e) = 0 := by
      apply Subtype.ext
      simp [ygP, ygv]
    simp [this]
  map_mul' g h := by
    obtain ⟨c, hc⟩ := ygv_mul hσ v0 g h
    have hperp : herm σ e (c • e) = 0 := by rw [herm_smul_right, he, mul_zero]
    have hmem : (⟨c • e, mem_perp.mpr hperp⟩ : perp σ e) ∈ lineP σ e :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    have hker : (⟨c • e, mem_perp.mpr hperp⟩ : perp σ e) ∈
        LinearMap.ker (q.projectionOnto (lineP σ e) hq) := by
      rw [Submodule.linearProjOfIsCompl_ker]; exact hmem
    have hsum : ygP hσ v0 (g * h) = ygP hσ v0 g + ygP hσ v0 h + ⟨c • e, mem_perp.mpr hperp⟩ := by
      apply Subtype.ext
      simp only [ygP, Submodule.coe_add]
      exact hc
    have hπ : q.projectionOnto (lineP σ e) hq (ygP hσ v0 (g * h)) =
        q.projectionOnto (lineP σ e) hq (ygP hσ v0 g) +
        q.projectionOnto (lineP σ e) hq (ygP hσ v0 h) := by
      rw [hsum, map_add, map_add, LinearMap.mem_ker.mp hker, add_zero]
    show Multiplicative.ofAdd (q.projectionOnto (lineP σ e) hq (ygP hσ v0 (g * h))) =
      Multiplicative.ofAdd (q.projectionOnto (lineP σ e) hq (ygP hσ v0 g)) *
      Multiplicative.ofAdd (q.projectionOnto (lineP σ e) hq (ygP hσ v0 h))
    rw [hπ]; rfl

theorem thetaHom_apply (hσ : ∀ c, σ (σ c) = c) (he : herm σ e e = 0) (v0 : Fin n → K)
    (q : Submodule K (perp σ e)) (hq : IsCompl q (lineP σ e)) (g : Eg σ e) :
    thetaHom hσ he v0 q hq g =
      Multiplicative.ofAdd (q.projectionOnto (lineP σ e) hq (ygP hσ v0 g)) := rfl

theorem thetaHom_eq_one_iff (hσ : IsUnitaryInvolution σ) (he : herm σ e e = 0) (he0 : e ≠ 0)
    {v0 : Fin n → K} (hv0 : herm σ e v0 = 1)
    (q : Submodule K (perp σ e)) (hq : IsCompl q (lineP σ e)) (g : Eg σ e) :
    thetaHom hσ.invol he v0 q hq g = 1 ↔ g.1 ∈ Zg σ e he := by
  rw [thetaHom_apply]
  have hmemk : ∀ x, x ∈ lineP σ e ↔ q.projectionOnto (lineP σ e) hq x = 0 := fun x => by
    rw [← LinearMap.mem_ker, Submodule.linearProjOfIsCompl_ker]
  have hiff : Multiplicative.ofAdd (q.projectionOnto (lineP σ e) hq (ygP hσ.invol v0 g)) = 1 ↔
      ygP hσ.invol v0 g ∈ lineP σ e := by
    rw [hmemk]; exact Iff.rfl
  rw [hiff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (show (ygP hσ.invol v0 g : Fin n → K) ∈
      Submodule.span K {e} from h)
    obtain ⟨hge, hg'⟩ := mem_Eg.mp g.2
    refine mem_Zg_of_forall hσ he he0 (fun v => ?_)
    have hv' : herm σ e (v - herm σ e v • v0) = 0 := by
      rw [herm_sub_right, herm_smul_right, hv0, mul_one, sub_self]
    obtain ⟨c', hc'⟩ := hg' _ hv'
    refine ⟨herm σ e v * a + c', ?_⟩
    have ha' : a • e = g.1 • v0 - v0 := ha
    have h1 : g.1 • v0 = v0 + a • e := by rw [ha']; abel
    have h2 : g.1 • (v - herm σ e v • v0) = (v - herm σ e v • v0) + c' • e := hc'
    rw [smul_sub, smul_comm g.1 (herm σ e v) v0, h1] at h2
    generalize g.1 • v = X at h2 ⊢
    linear_combination (norm := module) h2
  · intro h
    obtain ⟨c, hc, hz⟩ := mem_Zg.mp h
    show (ygP hσ.invol v0 g : Fin n → K) ∈ Submodule.span K {e}
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    have : (ygP hσ.invol v0 g : Fin n → K) = g.1 • v0 - v0 := rfl
    rw [this, hz v0, hv0, mul_one]
    abel

end CFSG.Applications.LeanEval.FiveTransitive

module

public import LeanEval.FiveTransitive.Lie2AGeomStruct
public import LeanEval.FiveTransitive.Lie2AFieldCount
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {K : Type*} [Field K] {σ : K ≃+* K} {n : ℕ} {e : Fin n → K}

/-- The orthogonal complement `e^⊥` of `e`. -/
@[expose] def perp (σ : K ≃+* K) (e : Fin n → K) : Submodule K (Fin n → K) :=
  LinearMap.ker (hermL σ e)

theorem mem_perp {v : Fin n → K} : v ∈ perp σ e ↔ herm σ e v = 0 := by
  simp [perp, LinearMap.mem_ker]

theorem finrank_perp (hv0 : ∃ v0 : Fin n → K, herm σ e v0 = 1) :
    Module.finrank K (perp σ e) + 1 = n := by
  obtain ⟨v0, hv0⟩ := hv0
  have h := LinearMap.finrank_range_add_finrank_ker (hermL σ e)
  have hr : LinearMap.range (hermL σ e) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    exact ⟨t • v0, by simp [hv0]⟩
  rw [hr, finrank_top, Module.finrank_self] at h
  simp only [Module.finrank_fin_fun] at h
  show Module.finrank K (LinearMap.ker (hermL σ e)) + 1 = n
  omega

/-- A complement `Y` of `Ke` inside `e^⊥`. -/
theorem exists_complement (he : herm σ e e = 0) (he0 : e ≠ 0)
    (hv0 : ∃ v0 : Fin n → K, herm σ e v0 = 1) :
    ∃ Y : Submodule K (Fin n → K), Y ≤ perp σ e ∧ Y ⊓ Submodule.span K {e} = ⊥ ∧
      Module.finrank K Y + 2 = n := by
  have hspan : Submodule.span K {e} ≤ perp σ e := by
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]; exact mem_perp.mpr he
  set p : Submodule K (perp σ e) := (Submodule.span K {e}).comap (perp σ e).subtype with hp
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  refine ⟨q.map (perp σ e).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨⟨u, hu, rfl⟩, hx⟩
    have hup : u ∈ p := hx
    have : u ∈ p ⊓ q := ⟨hup, hu⟩
    rw [hq.inf_eq_bot] at this
    have h0 : u = 0 := this
    rw [h0]; simp
  · have h1 := Submodule.finrank_add_eq_of_isCompl hq
    have h2 : Module.finrank K p = 1 := by
      rw [← Submodule.finrank_map_subtype_eq, hp, Submodule.map_comap_subtype,
        inf_eq_right.mpr hspan, finrank_span_singleton he0]
    rw [Submodule.finrank_map_subtype_eq]
    have h3 := finrank_perp hv0
    omega

/-- The Eichler transformation attached to `(y, c)` lies in the unipotent radical. -/
theorem eichler_mem_Eg (hσ : ∀ c, σ (σ c) = c) (he : herm σ e e = 0) {y : Fin n → K}
    (hey : herm σ e y = 0) {c : K} (hc : c + σ c = -herm σ y y) :
    eichler hσ he hey hc ∈ Eg σ e := by
  refine mem_Eg.mpr ⟨eichler_smul_self hσ he hey hc, fun v hv => ?_⟩
  refine ⟨-herm σ y v, ?_⟩
  rw [eichler_smul, hv]; simp only [zero_smul, add_zero, neg_smul]; abel

theorem eichler_smul_v0 (hσ : ∀ c, σ (σ c) = c) (he : herm σ e e = 0) {y : Fin n → K}
    (hey : herm σ e y = 0) {c : K} (hc : c + σ c = -herm σ y y) {v0 : Fin n → K}
    (hv0 : herm σ e v0 = 1) :
    eichler hσ he hey hc • v0 = v0 + y + (c - herm σ y v0) • e := by
  rw [eichler_smul, hv0, one_smul]; module

end CFSG.Applications.LeanEval.FiveTransitive

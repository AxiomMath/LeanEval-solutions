module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic

set_option maxSynthPendingDepth 3

/-!
# Transport of linear systems along a homeomorphism preserving principal divisors (KLOS N3.0)

`Φ : X ≃ₜ Y` with `PreservesPrincipal Φ` maps `|D|` bijectively onto `|Φ D|`, compatibly with sums
and supports. These are statements about divisors only (no linearity).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y]

theorem Div.map_add (Φ : X ≃ₜ Y) (D D' : Div X) : (D + D').map Φ = D.map Φ + D'.map Φ := rfl

theorem Div.map_smul (Φ : X ≃ₜ Y) (m : ℕ) (D : Div X) : (m • D).map Φ = m • D.map Φ := rfl

theorem codimOneEquiv_symm_apply (Φ : X ≃ₜ Y) (y : CodimOne Y) :
    ((codimOneEquiv Φ).symm y).1 = Φ.symm y.1 := by
  rw [Homeomorph.eq_symm_apply]
  exact (congrArg Subtype.val ((codimOneEquiv Φ).apply_symm_apply y)).symm ▸ rfl

theorem Div.map_map_symm (Φ : X ≃ₜ Y) (E : Div Y) : (E.map Φ.symm).map Φ = E := by
  funext y
  simp only [Div.map, Function.comp]
  congr 1
  apply Subtype.ext
  rw [codimOneEquiv_symm_apply, codimOneEquiv_symm_apply]
  simp

theorem Div.isEffective_map_iff (Φ : X ≃ₜ Y) (D : Div X) : (D.map Φ).IsEffective ↔ D.IsEffective := by
  constructor
  · intro h x
    have := h (codimOneEquiv Φ x)
    simpa [Div.map] using this
  · intro h y
    exact h _

theorem Div.supp_map (Φ : X ≃ₜ Y) (D : Div X) : (D.map Φ).supp = Φ '' D.supp := by
  unfold Div.supp
  rw [Set.image_iUnion₂]
  ext z
  simp only [Set.mem_iUnion, Function.mem_support, exists_prop]
  constructor
  · rintro ⟨y, hy, hz⟩
    refine ⟨(codimOneEquiv Φ).symm y, by simpa [Div.map] using hy, ?_⟩
    rw [Φ.image_closure, Set.image_singleton, ← codimOneEquiv_apply, Equiv.apply_symm_apply]
    exact hz
  · rintro ⟨x, hx, hz⟩
    refine ⟨codimOneEquiv Φ x, by simpa [Div.map] using hx, ?_⟩
    rw [Φ.image_closure, Set.image_singleton] at hz
    exact hz

theorem Div.map_sub (Φ : X ≃ₜ Y) (D D' : Div X) : (D - D').map Φ = D.map Φ - D'.map Φ := rfl

theorem LinEquiv.map_iff {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) (D D' : Div X) :
    LinEquiv Y (D.map Φ) (D'.map Φ) ↔ LinEquiv X D D' := by
  unfold LinEquiv
  rw [← Div.map_sub]
  exact (hΦ _).symm

/-- `|D| ≃ |Φ D|`. -/
def LinSys.mapEquiv {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) (D : Div X) :
    LinSys X D ≃ LinSys Y (D.map Φ) where
  toFun E := ⟨E.1.map Φ, (Div.isEffective_map_iff Φ _).2 E.2.1, (LinEquiv.map_iff hΦ _ _).2 E.2.2⟩
  invFun E := ⟨E.1.map Φ.symm, (Div.isEffective_map_iff Φ.symm _).2 E.2.1, by
      rw [← LinEquiv.map_iff hΦ, Div.map_map_symm]; exact E.2.2⟩
  left_inv E := Subtype.ext (Div.map_map_symm Φ.symm E.1)
  right_inv E := Subtype.ext (Div.map_map_symm Φ E.1)

theorem LinSys.mapEquiv_apply {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) (D : Div X)
    (E : LinSys X D) : (LinSys.mapEquiv hΦ D E).1 = E.1.map Φ := rfl

end KLOS

end

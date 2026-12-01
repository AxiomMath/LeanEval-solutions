module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Definable

set_option maxSynthPendingDepth 3

/-!
# Definable linear subspaces and their transport (KLOS 3.3.1, N3.3)

`projMap hΦ` : the bijection `ℙ(L_X(D)) ≃ ℙ(L_Y(Φ D))` induced by `Φ` on complete linear systems.
A line `l ⊆ L(D)` is *definable* if it is the set of sections whose divisor contains a given subset
`Z ⊆ |X|`. For `D` ample (hence Cartier), the images of definable subspaces are linear subspaces.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y] [IsNormal X] [IsNormal Y]

/-- An ample divisor is Cartier everywhere: base-point freeness gives a local equation. -/
theorem isCartierAt_of_isBasisAmple {D : Div X} (hD : IsBasisAmple X D) (z : X) :
    IsCartierAt D z := by
  obtain ⟨E, hzE⟩ := hD.2.1 1 le_rfl z
  obtain ⟨h, h0, hh⟩ := E.2.2
  refine ⟨h⁻¹, inv_ne_zero h0, fun y hy => ?_⟩
  have hEy : E.1 y = 0 := by
    by_contra hne
    exact hzE ((mem_supp_iff E.1 z).2 ⟨y, hne, hy⟩)
  rw [ord_inv h0]
  have := hh y
  simp only [Pi.sub_apply, one_nsmul] at this
  omega

/-- A subspace of `L(D)` is definable if it consists of the sections whose divisor contains `Z`. -/
def IsDefinable (κ : Type u) [Field κ] [Algebra κ X.functionField] (D : Div X)
    (l : Submodule κ (L κ D)) : Prop :=
  ∃ Z : Set X, (l : Set (L κ D)) = {f : L κ D | f = 0 ∨ Z ⊆ (divisorOf (f : X.functionField) + D).supp}

variable (κX κY : Type u) [Field κX] [Algebra κX X.functionField] [Field κY]
  [Algebra κY Y.functionField] (hκX : IsConstantField X κX) (hκY : IsConstantField Y κY)

/-- The bijection of projective spaces induced by `Φ` on complete linear systems. -/
def projMap {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) (D : Div X) :
    Projectivization κX (L κX D) ≃ Projectivization κY (L κY (D.map Φ)) :=
  (linSysEquiv κX hκX D).trans ((LinSys.mapEquiv hΦ D).trans (linSysEquiv κY hκY _).symm)

theorem projMap_mk {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) (D : Div X) (f : L κX D) (hf : f ≠ 0)
    (g : L κY (D.map Φ)) (hg : g ≠ 0) :
    projMap κX κY hκX hκY hΦ D (Projectivization.mk κX f hf) = Projectivization.mk κY g hg ↔
      divisorOf (g : Y.functionField) + D.map Φ = (divisorOf (f : X.functionField) + D).map Φ := by
  unfold projMap
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq]
  rw [show ∀ a b : LinSys Y (D.map Φ), a = b ↔ a.1 = b.1 from fun a b => Subtype.ext_iff,
    LinSys.mapEquiv_apply, linSysEquiv_mk κX hκX, linSysEquiv_mk κY hκY]
  exact eq_comm

section Core

variable {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) {D : Div X}

theorem subset_supp_iff {f : L κX D} {g : L κY (D.map Φ)} (Z : Set X)
    (h : divisorOf (g : Y.functionField) + D.map Φ = (divisorOf (f : X.functionField) + D).map Φ) :
    Z ⊆ (divisorOf (f : X.functionField) + D).supp ↔
      Φ '' Z ⊆ (divisorOf (g : Y.functionField) + D.map Φ).supp := by
  rw [h, Div.supp_map]
  exact (Set.image_subset_image_iff Φ.injective).symm

theorem rep_mem_iff {V : Type*} [AddCommGroup V] {k : Type*} [Field k] [Module k V]
    (p : Projectivization k V) (l : Submodule k V) : p.submodule ≤ l ↔ p.rep ∈ l := by
  rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]

/-- Under `projMap`, membership in a definable subspace is transported to membership in the
corresponding definable subspace. -/
theorem projMap_mem_iff (hD : IsBasisAmple X D) (Z : Set X) (p : Projectivization κX (L κX D)) :
    p.submodule ≤ definableSubmodule κX hκX D (fun z => isCartierAt_of_isBasisAmple hD z) Z ↔
      (projMap κX κY hκX hκY hΦ D p).submodule ≤
        definableSubmodule κY hκY (D.map Φ)
          (fun z => isCartierAt_of_isBasisAmple (isAmpleDiv_map hΦ hD) z) (Φ '' Z) := by
  rw [rep_mem_iff, rep_mem_iff]
  have hf := p.rep_nonzero
  have hg := (projMap κX κY hκX hκY hΦ D p).rep_nonzero
  have hp : Projectivization.mk κX p.rep hf = p := Projectivization.mk_rep p
  have hmk := (projMap_mk κX κY hκX hκY hΦ D p.rep hf _ hg).1 (by
    rw [hp]; exact (Projectivization.mk_rep _).symm)
  change (p.rep = 0 ∨ _) ↔ (_ = 0 ∨ _)
  simp only [hf, hg, false_or]
  exact subset_supp_iff κX κY Z hmk

end Core

/-- KLOS N3.3: for `D` ample, `Φ` maps definable subspaces onto linear subspaces. -/
theorem projMap_image_definable {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) {D : Div X}
    (hD : IsBasisAmple X D) (l : Submodule κX (L κX D)) (hl : IsDefinable κX D l) :
    ∃ T : Submodule κY (L κY (D.map Φ)),
      projMap κX κY hκX hκY hΦ D '' projPoints l = projPoints T := by
  obtain ⟨Z, hZ⟩ := hl
  have hlZ : l = definableSubmodule κX hκX D (fun z => isCartierAt_of_isBasisAmple hD z) Z :=
    SetLike.coe_injective hZ
  subst hlZ
  refine ⟨definableSubmodule κY hκY (D.map Φ)
    (fun z => isCartierAt_of_isBasisAmple (isAmpleDiv_map hΦ hD) z) (Φ '' Z), ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (projMap_mem_iff κX κY hκX hκY hΦ hD Z p).1 hp
  · intro hq
    refine ⟨(projMap κX κY hκX hκY hΦ D).symm q, ?_, Equiv.apply_symm_apply _ _⟩
    refine (projMap_mem_iff κX κY hκX hκY hΦ hD Z _).2 ?_
    rw [Equiv.apply_symm_apply]
    exact hq

/-- KLOS N3.3 for the inverse map. -/
theorem projMap_symm_image_definable {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) {D : Div X}
    (hD : IsBasisAmple X D) (l : Submodule κY (L κY (D.map Φ))) (hl : IsDefinable κY (D.map Φ) l) :
    ∃ T : Submodule κX (L κX D),
      (projMap κX κY hκX hκY hΦ D).symm '' projPoints l = projPoints T := by
  obtain ⟨Z, hZ⟩ := hl
  have hlZ : l = definableSubmodule κY hκY (D.map Φ)
      (fun z => isCartierAt_of_isBasisAmple (isAmpleDiv_map hΦ hD) z) Z :=
    SetLike.coe_injective hZ
  subst hlZ
  have hZ' : Φ '' (Φ.symm '' Z) = Z := by ext; simp
  refine ⟨definableSubmodule κX hκX D (fun z => isCartierAt_of_isBasisAmple hD z) (Φ.symm '' Z), ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have := (projMap_mem_iff κX κY hκX hκY hΦ hD (Φ.symm '' Z)
      ((projMap κX κY hκX hκY hΦ D).symm q)).2
    rw [hZ', Equiv.apply_symm_apply] at this
    exact this hq
  · intro hp
    refine ⟨projMap κX κY hκX hκY hΦ D p, ?_, Equiv.symm_apply_apply _ _⟩
    have := (projMap_mem_iff κX κY hκX hκY hΦ hD (Φ.symm '' Z) p).1 hp
    rwa [hZ'] at this

end KLOS

end

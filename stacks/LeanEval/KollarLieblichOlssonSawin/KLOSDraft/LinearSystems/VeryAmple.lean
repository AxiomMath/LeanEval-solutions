module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.VeryAmpleAux

set_option maxSynthPendingDepth 3

/-!
# `KLOS.exists_veryAmpleModel`

Proof of the statement of `SheafBridge.lean` (which cannot import this file, as `SheafODModel`
imports `SheafBridge`; the statement there is to be replaced by this theorem).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs
  Stacks.Ample Stacks.ProjectiveFromSections

universe u

namespace KLOS.VeryAmpleAux

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {κ : Type u} [Field κ]
  [Algebra κ X.functionField]

/-- Transport of a basis of the complete linear system of `M^{⊗m}` along `β : M^{⊗m} ≅ Mm.M`
and `Mm.e` gives a basis of `L κ E` with the same morphism to projective space. -/
theorem exists_veryAmple_of_iso (S : KStr X κ) {E : Div X} (Mm : SheafModel S E)
    {M : X.Modules} [IsInvertibleModule X M] {n : ℤ} (β : tensorPowModule X M n ≅ Mm.M)
    {p : ℕ}
    (b : Module.Basis (Fin (p + 1)) κ (Stacks.Bertini.globalSections κ S.g (tensorPowModule X M n)))
    (hb : GeneratesStalks (fun i => (b i : Γ(tensorPowModule X M n, ⊤))))
    (him : IsImmersion (toProjectiveSpaceOver (fun i => (b i : Γ(tensorPowModule X M n, ⊤))) hb S.g)) :
    Nonempty (VeryAmpleModel S E) := by
  let φ : Γ(tensorPowModule X M n, ⊤) ≃+ Γ(Mm.M, ⊤) :=
    { toFun := Scheme.Modules.Hom.app β.hom ⊤
      invFun := Scheme.Modules.Hom.app β.inv ⊤
      left_inv := fun x => by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]; simp [Scheme.Modules.Hom.id_app]
      right_inv := fun x => by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]; simp [Scheme.Modules.Hom.id_app]
      map_add' := fun x y => by simp }
  let ψ : Stacks.Bertini.globalSections κ S.g (tensorPowModule X M n) ≃ₗ[κ] L κ E :=
    { φ.trans Mm.e.symm with
      map_smul' := fun c x => by
        apply Mm.e.injective
        rw [RingHom.id_apply, Mm.e_smul]
        show Mm.e (Mm.e.symm (φ (c • x))) = _
        rw [Mm.e.apply_symm_apply]
        show _ = S.alg κ c • Mm.e (Mm.e.symm (φ x))
        rw [Mm.e.apply_symm_apply]
        exact Scheme.Modules.Hom.app_smul β.hom (S.alg κ c)
          (show Γ(tensorPowModule X M n, ⊤) from x) }
  have hψ : ∀ x, Mm.e (ψ x) = Scheme.Modules.Hom.app β.hom ⊤ x := fun x => Mm.e.apply_symm_apply _
  have ht' := Stacks.ProductFamilyTwist.generatesStalks_congr β hb
  have heq : (fun i => Mm.e (b.map ψ i)) =
      (fun j => Scheme.Modules.Hom.app β.hom ⊤ (b j : Γ(tensorPowModule X M n, ⊤))) :=
    funext fun i => by rw [Module.Basis.map_apply]; exact hψ _
  have hb' : GeneratesStalks (fun i => Mm.e (b.map ψ i)) := heq ▸ ht'
  refine ⟨{ toSheafModel := Mm
            N := p
            b := b.map ψ
            generates := hb'
            immersion := ?_ }⟩
  show IsImmersion (toProjectiveSpaceOver (fun i => Mm.e (b.map ψ i)) hb' S.g)
  have hfam : ∀ (s s' : Fin (p + 1) → Γ(Mm.M, ⊤)) (h : s = s') (hs : GeneratesStalks s)
      (hs' : GeneratesStalks s'),
      toProjectiveSpaceOver s hs S.g = toProjectiveSpaceOver s' hs' S.g := by
    rintro _ _ rfl _ _; rfl
  rw [hfam _ _ heq hb' ht',
    Stacks.AmpleFibreNeighbourhood.toProjectiveSpaceOver_congr S.g β _ hb ht']
  exact him

theorem exists_veryAmpleModel' (S : KStr X κ) (hnorm : IsNormalScheme X)
    (hc : IsConstantField X κ) {D : Div X} (hD : IsBasisAmple X D) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ n : ℕ, 1 ≤ n → Nonempty (VeryAmpleModel S ((n * d₀) • D)) := by
  obtain ⟨Mo⟩ := exists_sheafModel S hnorm hc hD
  haveI : IsProper S.g := isProper_of_isProjectiveHom S.isProjective
  haveI : Nonempty X := inferInstance
  obtain ⟨n₀, h⟩ := exists_complete_system_immersion S.g Mo.M
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X Mo.M).2 Mo.isAmple)
  refine ⟨max 1 n₀.toNat, le_max_left _ _, fun n hn => ?_⟩
  have hm : n₀ ≤ ((n * max 1 n₀.toNat : ℕ) : ℤ) := by
    have h1 : n₀.toNat ≤ n * max 1 n₀.toNat :=
      (le_max_right 1 n₀.toNat).trans (Nat.le_mul_of_pos_left _ hn)
    have := Int.self_le_toNat n₀
    omega
  obtain ⟨p, b, hb, him⟩ := h _ hm
  obtain ⟨Mm, ⟨β⟩⟩ := exists_sheafModel_tensorPow S hnorm hc hD Mo (n * max 1 n₀.toNat)
    (Nat.mul_pos hn (lt_of_lt_of_le one_pos (le_max_left _ _)))
  exact exists_veryAmple_of_iso S Mm β b hb him

end KLOS.VeryAmpleAux

end

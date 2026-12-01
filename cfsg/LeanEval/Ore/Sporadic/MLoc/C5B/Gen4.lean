module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gen3

/-!
# C(5B), generic group theory IV: bounding an abelian `r`-subgroup with a Klein four group of automorphisms
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {M : Type*} [Group M]

/-- fixed points of an automorphism, as a subgroup of `M` -/
@[expose] def fixAut (α : M ≃* M) : Subgroup M := MonoidHom.eqLocus α.toMonoidHom (MonoidHom.id M)

/-- Membership in the fixed subgroup `fixAut α`. -/
theorem mem_fixAut {α : M ≃* M} {x : M} : x ∈ fixAut α ↔ α x = x := Iff.rfl

/-- restriction of an automorphism preserving a subgroup `P` -/
@[expose] def resHom (P : Subgroup M) (α : M ≃* M) (hα : ∀ x ∈ P, α x ∈ P) : P →* P :=
  (α.toMonoidHom.comp P.subtype).codRestrict P fun x => hα x x.2

/-- `resHom` is the restriction of the automorphism to `P`. -/
@[simp] theorem resHom_apply (P : Subgroup M) (α : M ≃* M) (hα : ∀ x ∈ P, α x ∈ P) (x : P) :
    ((resHom P α hα x : P) : M) = α x := rfl

/-- Cardinality of the fixed subgroup of the restriction to an invariant subgroup `P`. -/
theorem card_fixSub'_resHom (P : Subgroup M) (α : M ≃* M) (hα : ∀ x ∈ P, α x ∈ P) :
    Nat.card (fixSub' (resHom P α hα)) = Nat.card ↥(P ⊓ fixAut α) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, Subgroup.mem_inf.2 ⟨x.1.2, ?_⟩⟩
      invFun := fun y => ⟨⟨y.1, (Subgroup.mem_inf.1 y.2).1⟩, ?_⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  · have := x.2
    exact congrArg Subtype.val this
  · exact Subtype.ext (Subgroup.mem_inf.1 y.2).2

/-- For an abelian odd-order subgroup `P` stable under commuting involutive automorphisms `α`, `β`: `|P| ≤ |P ∩ Fix α| · |P ∩ Fix β| · |P ∩ Fix (β.trans α)|`. -/
theorem abelian_sylow_bound [Finite M] (P : Subgroup M) (hPab : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x)
    (hPodd : ∀ x ∈ P, Odd (orderOf x)) (α β : M ≃* M)
    (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x) (hαβ : ∀ x, α (β x) = β (α x))
    (hαP : ∀ x ∈ P, α x ∈ P) (hβP : ∀ x ∈ P, β x ∈ P) :
    Nat.card P ≤ Nat.card ↥(P ⊓ fixAut α) * Nat.card ↥(P ⊓ fixAut β) *
      Nat.card ↥(P ⊓ fixAut (β.trans α)) := by
  have hγP : ∀ x ∈ P, (β.trans α) x ∈ P := fun x hx => hαP _ (hβP x hx)
  have key := card_le_prod_fixed' (B := P) (fun x y => Subtype.ext (hPab x x.2 y y.2))
    (resHom P α hαP) (resHom P β hβP)
    (fun x => Subtype.ext (hα x)) (fun x => Subtype.ext (hβ x)) (fun x => Subtype.ext (hαβ x))
    (fun x => by rw [← Subgroup.orderOf_coe]; exact hPodd x x.2)
  have hc : (resHom P α hαP).comp (resHom P β hβP) = resHom P (β.trans α) hγP := rfl
  rw [hc, card_fixSub'_resHom, card_fixSub'_resHom, card_fixSub'_resHom] at key
  exact key

end CFSG.LeanEval.Ore.M.C5B

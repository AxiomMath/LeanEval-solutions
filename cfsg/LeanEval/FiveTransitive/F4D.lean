module

public import LeanEval.FiveTransitive.F4C
public import CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc.WeylConj

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.ExceptionalCover
open scoped commutatorElement

namespace F4C

variable {F : Type} [Field F] [CharP F 2]

/-- Simple root index `k` (as an element of `Fin Tag.F4.rank`). -/
@[expose] def sidx (k : ℕ) : Fin Tag.F4.rank := ⟨k % 4, Nat.mod_lt _ (by decide)⟩

/-- Weyl element `n_k` in the adjoint group. -/
@[expose] noncomputable def nW (F : Type) [Field F] (k : Fin Tag.F4.rank) : adjointGroup Tag.F4 F :=
  ⟨weylElt Tag.F4 F k 1, weylElt_mem_adjointGroup k 1⟩

theorem nW_conj (k : Fin Tag.F4.rank) {β : Fin Tag.F4.rank → ℤ} (hβ : IsRoot .F4 β) (c : F) :
    nW F k * pinF F β (Multiplicative.ofAdd c) * (nW F k)⁻¹ =
      pinF F (reflect Tag.F4 k β) (Multiplicative.ofAdd c) := by
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, nW, coe_pinF]
  exact CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc.nC_conj_pinnedX k hβ c

/-- Positive roots of the `B3`-Levi. -/
@[expose] def Lpos : Finset ℕ := {25, 27, 28, 30, 33, 34, 35, 37, 40}

/-- Generators of the Levi `B3`: its positive root elements and the Weyl elements of its simple roots. -/
@[expose] noncomputable def Lgens (F : Type) [Field F] : Set (adjointGroup Tag.F4 F) :=
  {g | ∃ p ∈ Lpos, ∃ c : F, g = pinF F (rp p) (Multiplicative.ofAdd c)} ∪
    {g | ∃ k : ℕ, k < 3 ∧ g = nW F (sidx k)}

/-- The Levi `B3` of the parabolic `P4`. -/
@[expose] noncomputable def L1 (F : Type) [Field F] : Subgroup (adjointGroup Tag.F4 F) := Subgroup.closure (Lgens F)

theorem pinF_mem_L1 {p : ℕ} (hp : p ∈ Lpos) (c : F) : pinF F (rp p) (Multiplicative.ofAdd c) ∈ L1 F :=
  Subgroup.subset_closure (Or.inl ⟨p, hp, c, rfl⟩)

theorem nW_mem_L1 {k : ℕ} (hk : k < 3) : nW F (sidx k) ∈ L1 F :=
  Subgroup.subset_closure (Or.inr ⟨k, hk, rfl⟩)

/-- Torus elements in the adjoint group. -/
@[expose] noncomputable def torK (t : Fin Tag.F4.rank → Fˣ) : adjointGroup Tag.F4 F :=
  ⟨torusVec Tag.F4 F t, torusVec_mem_adjointGroup t⟩

theorem torK_conj (t : Fin Tag.F4.rank → Fˣ) {α : Fin Tag.F4.rank → ℤ} (hα : IsRoot .F4 α) (c : F) :
    torK t * pinF F α (Multiplicative.ofAdd c) * (torK t)⁻¹ =
      pinF F α (Multiplicative.ofAdd ((rootChar F α t : F) * c)) := by
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, torK, coe_pinF]
  exact torusVec_conj_pinnedX hα t c

theorem rootChar_single (k : Fin Tag.F4.rank) (lam : Fˣ) (α : Fin Tag.F4.rank → ℤ) :
    rootChar F α (Pi.mulSingle k lam) = lam ^ (∑ j, Tag.F4.cartan k j * α j) := by
  rw [rootChar_apply]
  rw [Finset.prod_eq_single k]
  · simp [cartanCoord]
  · intro j _ hj
    simp [Pi.mulSingle_eq_of_ne hj]
  · simp

theorem cartan_Z1 : (∑ j, Tag.F4.cartan (sidx 3) j * (rp 44) j) = 1 := by decide +kernel
theorem cartan_Z2 : (∑ j, Tag.F4.cartan (sidx 1) j * (rp 40) j) = 1 := by decide +kernel

end F4C

end CFSG.Applications.LeanEval.FiveTransitive

module

public import LeanEval.FiveTransitive.F4D

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.ExceptionalCover
open scoped commutatorElement

namespace F4C

variable {F : Type} [Field F] [CharP F 2]

/-- Position of the simple root `k < 3` of the Levi. -/
@[expose] def spos (k : ℕ) : ℕ := if k = 0 then 33 else if k = 1 then 27 else 25

theorem rp_spos : ∀ k : Fin 3, rp (spos k.val) = Pi.single (sidx k.val) 1 := by decide +kernel

theorem spos_mem : ∀ k : Fin 3, spos k.val ∈ Lpos := by decide +kernel

/-- Simple root element `x_{α_k}(c)`. -/
@[expose] noncomputable def Xs (F : Type) [Field F] (k : Fin Tag.F4.rank) (c : F) :
    adjointGroup Tag.F4 F := ⟨xUnit Tag.F4 F k c, xUnit_mem_adjointGroup k c⟩

/-- Simple negative root element `x_{-α_k}(c)`. -/
@[expose] noncomputable def Ys (F : Type) [Field F] (k : Fin Tag.F4.rank) (c : F) :
    adjointGroup Tag.F4 F := ⟨yUnit Tag.F4 F k c, yUnit_mem_adjointGroup k c⟩

theorem Xs_eq (k : Fin 3) (c : F) :
    Xs F (sidx k.val) c = pinF F (rp (spos k.val)) (Multiplicative.ofAdd c) := by
  refine Subtype.ext ?_
  rw [coe_pinF, rp_spos]
  exact (pinnedX_single _ _ _ _).symm

theorem Xs_mem (k : Fin 3) (c : F) : Xs F (sidx k.val) c ∈ L1 F := by
  rw [Xs_eq]; exact pinF_mem_L1 (spos_mem k) c

theorem reflect_single : ∀ k : Fin 3, reflect Tag.F4 (sidx k.val) (Pi.single (sidx k.val) 1) =
    -Pi.single (sidx k.val) 1 := by decide +kernel

theorem isRoot_single (k : Fin Tag.F4.rank) : IsRoot .F4 (Pi.single k 1) := IsRoot.basis k

theorem Ys_eq (k : Fin 3) (c : F) :
    Ys F (sidx k.val) c = nW F (sidx k.val) * Xs F (sidx k.val) c * (nW F (sidx k.val))⁻¹ := by
  rw [Xs_eq, nW_conj _ (by rw [rp_spos]; exact isRoot_single _), rp_spos, reflect_single]
  refine Subtype.ext ?_
  rw [coe_pinF]
  exact (pinnedX_neg_single _ _ _ _).symm

theorem Ys_mem (k : Fin 3) (c : F) : Ys F (sidx k.val) c ∈ L1 F := by
  rw [Ys_eq]
  exact (L1 F).mul_mem ((L1 F).mul_mem (nW_mem_L1 k.2) (Xs_mem k c)) ((L1 F).inv_mem (nW_mem_L1 k.2))

/-- `weylElt` as an element of the adjoint group. -/
@[expose] noncomputable def nWt (F : Type) [Field F] (k : Fin Tag.F4.rank) (t : Fˣ) :
    adjointGroup Tag.F4 F := ⟨weylElt Tag.F4 F k t, weylElt_mem_adjointGroup k t⟩

theorem nWt_eq (k : Fin Tag.F4.rank) (t : Fˣ) :
    nWt F k t = Xs F k t * Ys F k (-((t⁻¹ : Fˣ) : F)) * Xs F k t :=
  Subtype.ext (weylElt_eq_xUnit_mul k t)

theorem nWt_mem (k : Fin 3) (t : Fˣ) : nWt F (sidx k.val) t ∈ L1 F := by
  rw [nWt_eq]
  exact (L1 F).mul_mem ((L1 F).mul_mem (Xs_mem k _) (Ys_mem k _)) (Xs_mem k _)

theorem torK_single (k : Fin Tag.F4.rank) (t : Fˣ) :
    torK (F := F) (Pi.mulSingle k t) = nWt F k t * nWt F k (-1) := by
  refine Subtype.ext ?_
  simp only [torK, nWt, Subgroup.coe_mul]
  rw [torusVec_mulSingle]
  rfl

theorem torK_single_mem (k : Fin 3) (t : Fˣ) : torK (F := F) (Pi.mulSingle (sidx k.val) t) ∈ L1 F := by
  rw [torK_single]
  exact (L1 F).mul_mem (nWt_mem k t) (nWt_mem k (-1))

end F4C

end CFSG.Applications.LeanEval.FiveTransitive

module

public import LeanEval.Ore.Lie.POmegaPlus.Peel.LeviDec
public import CFSG.ClassicalInvolution.Orders.OrthogonalIndex
public import CFSG.LieType.Universal.SpinOmega.Range
public import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Corpus bridge for the plus model, the embedding `ψ` of orthogonal groups, and its action on reflections
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin

variable {K : Type} [Field K]

/-- The matrix isometry group of `StatedQuadPlus n K` is the corpus orthogonal group. -/
@[expose] noncomputable def ogEquivP (n : ℕ) :
    isoGrp (StatedQuadPlus n K) ≃* TauCeti.QuadraticMap.orthogonalGroup (quadPlus n K) where
  toFun g := ⟨toLinEquiv (Fin n ⊕ Fin n) K g.1, by
    rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
    intro v
    rw [toLinEquiv_apply, coe_quadPlus]
    exact (mem_isoGrp_iff _ _).1 g.2 v⟩
  invFun o := ⟨(toLinEquiv (Fin n ⊕ Fin n) K).symm o.1, by
    rw [mem_isoGrp_iff]
    intro v
    have h := toLinEquiv_apply ((toLinEquiv (Fin n ⊕ Fin n) K).symm o.1) v
    rw [MulEquiv.apply_symm_apply] at h
    rw [← h, ← coe_quadPlus]
    exact TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp o.2 v⟩
  left_inv g := by ext1; simp
  right_inv o := by ext1; simp
  map_mul' g h := by ext1; simp

theorem ogEquivP_coe (n : ℕ) (g : isoGrp (StatedQuadPlus n K)) :
    ((ogEquivP n g : TauCeti.QuadraticMap.orthogonalGroup (quadPlus n K)) :
      (Fin n ⊕ Fin n → K) ≃ₗ[K] (Fin n ⊕ Fin n → K)) = toLinEquiv (Fin n ⊕ Fin n) K g.1 := rfl

/-- The block embedding restricted to isometry groups. -/
@[expose] noncomputable def embIsoP (n : ℕ) :
    isoGrp (StatedQuadPlus n K) →* isoGrp (StatedQuadPlus (n + 1) K) :=
  ((embGLP n).comp (isoGrp (StatedQuadPlus n K)).subtype).codRestrict _
    (fun g => embGLP_mem_iso n g.2)

/-- The block embedding on corpus orthogonal groups. -/
@[expose] noncomputable def psiP (n : ℕ) :
    TauCeti.QuadraticMap.orthogonalGroup (quadPlus n K) →*
      TauCeti.QuadraticMap.orthogonalGroup (quadPlus (n + 1) K) :=
  (ogEquivP (n + 1)).toMonoidHom.comp ((embIsoP n).comp (ogEquivP n).symm.toMonoidHom)

theorem psiP_coe (n : ℕ) (o : TauCeti.QuadraticMap.orthogonalGroup (quadPlus n K)) :
    ((psiP n o : TauCeti.QuadraticMap.orthogonalGroup (quadPlus (n + 1) K)) :
      (Fin (n + 1) ⊕ Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) ⊕ Fin (n + 1) → K)) =
      toLinEquiv (Fin (n + 1) ⊕ Fin (n + 1)) K (embGLP n ((ogEquivP n).symm o).1) := rfl

theorem toLinEquiv_symm_ogEquivP (n : ℕ) (o : TauCeti.QuadraticMap.orthogonalGroup (quadPlus n K))
    (y : Fin n ⊕ Fin n → K) :
    (((ogEquivP n).symm o).1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ y =
      (o : (Fin n ⊕ Fin n → K) ≃ₗ[K] (Fin n ⊕ Fin n → K)) y := by
  have h := ogEquivP_coe n ((ogEquivP n).symm o)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]; rfl

theorem polar_quadPlus_eq_Bp (n : ℕ) (v w : Fin n ⊕ Fin n → K) :
    QuadraticMap.polar (quadPlus n K) v w = Bp n v w := by
  rw [polar_quadPlus]
  unfold Bp
  exact Finset.sum_congr rfl fun i _ => by ring

theorem quadPlus_apply' (n : ℕ) (v : Fin n ⊕ Fin n → K) : quadPlus n K v = StatedQuadPlus n K v :=
  congrFun (coe_quadPlus n K) v

theorem embGLP_mulVec_decomp (n : ℕ) (g : GL (Fin n ⊕ Fin n) K)
    (x : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    (embGLP n g : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ x =
      extV n ((g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ epV n x) +
        x (.inl 0) • e0P n + x (.inr 0) • f0P n := by
  conv_lhs => rw [vec_decomp n x]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    embGLP_mulVec_extV]
  have h3 : (embGLP n g : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ
      (Pi.single (.inl 0) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) = Pi.single (.inl 0) 1 :=
    embGLP_mulVec_e0 n g
  have h4 : (embGLP n g : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ
      (Pi.single (.inr 0) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) = Pi.single (.inr 0) 1 :=
    embGLP_mulVec_f0 n g
  rw [h3, h4]
  rfl

theorem extV_sub_smul (n : ℕ) (a b : Fin n ⊕ Fin n → K) (c : K) :
    extV n (a - c • b) = extV n a - c • extV n b := by
  funext t
  simp only [extV, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases splitP n t with u | u <;> simp

theorem psiP_reflection (n : ℕ) (v : Fin n ⊕ Fin n → K)
    [Invertible (quadPlus n K v)] [Invertible (quadPlus (n + 1) K (extV n v))] :
    psiP n (TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus n K) v) =
      TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus (n + 1) K) (extV n v) := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  rw [psiP_coe, TauCeti.QuadraticMap.coe_reflectionOrthogonal,
    TauCeti.QuadraticMap.reflection_apply_eq_sub_div, polar_quadPlus_eq_Bp, toLinEquiv_apply,
    embGLP_mulVec_decomp, toLinEquiv_symm_ogEquivP, TauCeti.QuadraticMap.coe_reflectionOrthogonal,
    TauCeti.QuadraticMap.reflection_apply_eq_sub_div, polar_quadPlus_eq_Bp]
  have hQ : quadPlus (n + 1) K (extV n v) = quadPlus n K v := by
    rw [quadPlus_apply', quadPlus_apply', Q_extV]
  rw [hQ, Bp_comm (n + 1), Bp_extV_right, Bp_comm n (epV n x) v, extV_sub_smul]
  conv_rhs => arg 1; rw [vec_decomp n x]
  unfold e0P f0P
  module

end CFSG.LeanEval.Ore

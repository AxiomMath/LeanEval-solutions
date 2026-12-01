module

public import CFSG.Adapters.TauCetiExceptional.BigCellNative
public import CFSG.LieType.Steinberg.Adjoint.BaseChange
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# `y_j`-conjugation matrix entries are polynomials of uniformly bounded degree
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Steinberg.Adjoint Polynomial

variable {τ : Tag}

variable (τ) in
/-- The universal `y_j(X)` matrix over `ℤ[X]`. -/
@[expose] def Ay (j : Fin τ.rank) : Matrix (Fin (nLab τ)) (Fin (nLab τ)) ℤ[X] :=
  natMat τ ℤ[X] (yOp τ ℤ[X] j X)

theorem natMat_yUnit {K : Type} [Field K] (j : Fin τ.rank) (w : K) (a b : Fin (nLab τ)) :
    natMat τ K (yUnit τ K j w : Module.End K (RootModule τ K)) a b =
      (Ay τ j a b).eval₂ (Int.castRingHom K) w := by
  have h := BaseChange.yOp (τ := τ) (f := Polynomial.eval₂RingHom (Int.castRingHom K) w) j X
  have h2 := natMat_of_baseChange h
  have : (Polynomial.eval₂RingHom (Int.castRingHom K) w) X = w := by simp
  rw [this] at h2
  change natMat τ K (yOp τ K j w) a b = _
  rw [h2]
  simp [Ay, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem exists_polySup (τ : Tag) :
    ∃ S : ℕ, ∀ (j : Fin τ.rank) (a b : Fin (nLab τ)), (Ay τ j a b).natDegree ≤ S := by
  obtain ⟨S, hS⟩ := (Set.finite_range fun p : Fin τ.rank × Fin (nLab τ) × Fin (nLab τ) =>
    (Ay τ p.1 p.2.1 p.2.2).natDegree).bddAbove
  exact ⟨S, fun j a b => hS ⟨(j, a, b), rfl⟩⟩

variable (τ) in
/-- Least uniform degree bound for the entries of the universal `y_j(X)` matrix. -/
def polySup : ℕ := @Nat.find _ (Classical.decPred _) (exists_polySup τ)

theorem natDegree_Ay_le (j : Fin τ.rank) (a b : Fin (nLab τ)) :
    (Ay τ j a b).natDegree ≤ polySup τ :=
  @Nat.find_spec _ (Classical.decPred _) (exists_polySup τ) j a b

theorem polySup_le {S : ℕ}
    (h : ∀ (j : Fin τ.rank) (a b : Fin (nLab τ)), (Ay τ j a b).natDegree ≤ S) :
    polySup τ ≤ S :=
  @Nat.find_min' _ (Classical.decPred _) (exists_polySup τ) S h

theorem y_conj_poly {K : Type} [Field K] (j : Fin τ.rank) (q : ModGL τ K) (r c : Fin (nLab τ)) :
    ∃ R : K[X], R.natDegree ≤ 2 * polySup τ ∧ ∀ w : K,
      natMat τ K ((yUnit τ K j (-w) * q * yUnit τ K j w : ModGL τ K) :
        Module.End K (RootModule τ K)) r c = R.eval w := by
  classical
  set PA : Fin (nLab τ) → Fin (nLab τ) → K[X] := fun a b => (Ay τ j a b).map (Int.castRingHom K)
    with hPA
  have hdeg : ∀ a b, (PA a b).natDegree ≤ polySup τ := fun a b =>
    (natDegree_map_le).trans (natDegree_Ay_le j a b)
  have hev : ∀ a b (w : K), (PA a b).eval w =
      natMat τ K (yUnit τ K j w : Module.End K (RootModule τ K)) a b := by
    intro a b w
    rw [natMat_yUnit, hPA]
    simp only [eval_map]
  set Q := natMat τ K (q : Module.End K (RootModule τ K))
  refine ⟨∑ b, ∑ a, (PA r a).comp (-X) * C (Q a b) * PA b c, ?_, fun w => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    refine (natDegree_mul_le).trans ?_
    have h1 : ((PA r a).comp (-X) * C (Q a b)).natDegree ≤ polySup τ := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, add_zero, natDegree_comp]
      simpa using hdeg r a
    have h2 := hdeg b c
    omega
  · simp only [Units.val_mul, map_mul, Matrix.mul_apply, eval_finset_sum, eval_mul, eval_comp,
      eval_neg, eval_X, eval_C, hev]
    simp only [Finset.sum_mul]
    rfl


variable (τ) in
/-- The universal `x_j(X)` matrix over `ℤ[X]` (also defined in `GaussH2Defs`). -/
@[expose] def AxP (j : Fin τ.rank) : Matrix (Fin (nLab τ)) (Fin (nLab τ)) ℤ[X] :=
  natMat τ ℤ[X] (xOp τ ℤ[X] j X)

theorem exists_polySupX (τ : Tag) :
    ∃ S : ℕ, ∀ (j : Fin τ.rank) (a b : Fin (nLab τ)), (AxP τ j a b).natDegree ≤ S := by
  obtain ⟨S, hS⟩ := (Set.finite_range fun p : Fin τ.rank × Fin (nLab τ) × Fin (nLab τ) =>
    (AxP τ p.1 p.2.1 p.2.2).natDegree).bddAbove
  exact ⟨S, fun j a b => hS ⟨(j, a, b), rfl⟩⟩

variable (τ) in
/-- Least uniform degree bound for the entries of the universal `x_j(X)` matrix. -/
def polySupX : ℕ := @Nat.find _ (Classical.decPred _) (exists_polySupX τ)

theorem natDegree_AxP_le (j : Fin τ.rank) (a b : Fin (nLab τ)) :
    (AxP τ j a b).natDegree ≤ polySupX τ :=
  @Nat.find_spec _ (Classical.decPred _) (exists_polySupX τ) j a b

theorem polySupX_le {S : ℕ}
    (h : ∀ (j : Fin τ.rank) (a b : Fin (nLab τ)), (AxP τ j a b).natDegree ≤ S) :
    polySupX τ ≤ S :=
  @Nat.find_min' _ (Classical.decPred _) (exists_polySupX τ) S h

end CFSG.LeanEval.Ore.Chev

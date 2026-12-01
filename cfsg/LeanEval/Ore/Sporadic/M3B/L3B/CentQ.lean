module

public import LeanEval.Ore.Sporadic.M3B.Core
public import LeanEval.Ore.Sporadic.M3B.StepTM

/-!
# L3B: `C_Q(y) = Z` for `y` with `ρ(y)` fixed-point-free on `Q/Z`

* `mfix_neg_one`: `-1` has no fixed vector.
* `rowfix_zero`: if `mfix A = 0` then `v A = v` forces `v = 0`.
* `cent_Q_le_Z`: `q ∈ Q` commuting with `y ∈ H0` with `mfix (ρ y) = 0` lies in `⟨tbw⟩`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned Module UPure Matrix

/-- `v` lies in the fixed subspace of the linear map of `A` iff `A *ᵥ v = v`. -/
theorem mem_fixS_toLin (A : GL (Fin 12) K) (v : Fin 12 → K) :
    v ∈ fixS (Matrix.GeneralLinearGroup.toLin A : (Fin 12 → K) →ₗ[K] (Fin 12 → K)) ↔
      (A : Matrix (Fin 12) (Fin 12) K) *ᵥ v = v := by
  rw [mem_fixS, Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply]

/-- `mfix A = 0` (no fixed vector of `A` on `K¹²`) iff `A v = v` forces `v = 0`. -/
theorem mfix_zero_iff (A : GL (Fin 12) K) :
    mfix A = 0 ↔ ∀ v : Fin 12 → K, (A : Matrix (Fin 12) (Fin 12) K) *ᵥ v = v → v = 0 := by
  unfold mfix
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  constructor
  · intro h v hv
    exact h v ((mem_fixS_toLin A v).2 hv)
  · intro h v hv
    exact h v ((mem_fixS_toLin A v).1 hv)

/-- The scalar matrix `-1` has no nonzero fixed vector (characteristic `≠ 2`). -/
theorem mfix_neg_one : mfix (-1 : GL (Fin 12) K) = 0 := by
  rw [mfix_zero_iff]
  intro v hv
  simp only [Units.val_neg, Units.val_one, neg_mulVec, one_mulVec] at hv
  exact eq_zero_of_add_self (by rw [← neg_eq_iff_add_eq_zero]; exact hv)

/-- row vectors fixed by a matrix without fixed column vectors vanish -/
theorem rowfix_zero {A : GL (Fin 12) K} (h : mfix A = 0) (v : Fin 12 → K)
    (hv : v ᵥ* (A : Matrix (Fin 12) (Fin 12) K) = v) : v = 0 := by
  rw [mfix_zero_iff] at h
  by_contra hne
  have hdet : ((A : Matrix (Fin 12) (Fin 12) K) - 1).det ≠ 0 := by
    intro hd
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    apply hw
    apply h
    have : (A : Matrix (Fin 12) (Fin 12) K) *ᵥ w - w = 0 := by
      rw [← hw0, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_zero.mp this
  apply hdet
  exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hne, by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, hv, sub_self]⟩

/-- An element of `Q = 3^{1+12}` with vanishing `Q/Z`-coordinate lies in the centre `Z = ⟨tbw⟩`. -/
theorem coord_zero_mem {q : Gmat} (hq : q ∈ QQ)
    (h0 : CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM q = 0) : q ∈ Subgroup.zpowers tbw := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hD := tbCommData
  have hpsi : CFSG.Monster.B.Pinned.psi 3 tbq tbw q = 0 := by
    have h1 := congrArg (fun w => w ᵥ* tbM) h0
    simp only [CFSG.Monster.B.Pinned.coord, Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h1
    rwa [Matrix.nonsing_inv_mul _ hD.isUnit_det, Matrix.vecMul_one] at h1
  have hmem : (⟨q, hq⟩ : Subgroup.closure (Set.range tbq)) ∈ hD.psiHom.ker := by
    rw [MonoidHom.mem_ker, CFSG.Monster.B.Pinned.CommData.psiHom_apply]
    show Multiplicative.ofAdd _ = 1
    rw [hpsi]; rfl
  rw [hD.ker_psiHom] at hmem
  exact Subgroup.mem_subgroupOf.mp hmem

/-- **`C_Q(y) ⊆ ⟨tbw⟩`** for `y ∈ H0` with `ρ(y)` fixed-point-free. -/
theorem cent_Q_le_Z {y : H0} (hy : mfix (rhoH0 y) = 0) {q : Gmat} (hq : q ∈ QQ)
    (hc : q * (y : Gmat) = y * q) : q ∈ Subgroup.zpowers tbw := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hD := tbCommData
  have e : (y : Gmat)⁻¹ * q * y = q := by
    calc (y : Gmat)⁻¹ * q * y = (y : Gmat)⁻¹ * (q * y) := by group
      _ = q := by rw [hc]; group
  have hb : ∀ i, (y : Gmat)⁻¹ * tbq i * y ∈ Subgroup.closure (Set.range tbq) :=
    fun i => tbL_conj _ y.2.1 _ (tbq_mem i)
  have h1 := hD.coord_conj hb hq
  rw [e] at h1
  have hmat : (rhoH0 y : Matrix (Fin 12) (Fin 12) K) =
      CFSG.Monster.B.Pinned.CommData.actMat 3 tbq tbw tbM y := by
    rw [rhoH0_apply y y.2.1, coe_rhoL]
  rw [← hmat] at h1
  exact coord_zero_mem hq (rowfix_zero hy _ h1.symm)

end CFSG.LeanEval.Ore.M3B

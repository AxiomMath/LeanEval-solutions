module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeU.UnitaryHeis
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeA.Witness
public import CFSG.LieType.Steinberg.CentralExt.UnitaryPerfect
public import CFSG.LieType.Steinberg.CentralExt.SUEvenFieldTwo

/-!
# `δ*`, type U: the witness in `SU_n(q)` (node `qs-dstar-typeU-witness`)
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeU

open Matrix CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits CFSG.Open
  NikolovSegal.Quasisimple.DStar.TypeA
open scoped commutatorElement

section Embed

variable {F : Type*} [Field F] (σ : F ≃+* F)

theorem emb_conjTr (d m : ℕ) (X : Matrix (Fin d) (Fin d) F) :
    conjTr σ (emb d m X) = emb d m (conjTr σ X) := by
  ext i j
  simp only [conjTr_apply, emb, submatrix_apply, kroneckerMap_apply, one_apply]
  by_cases h : (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm i).2
  · rw [if_pos h, if_pos h.symm, mul_one, mul_one]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero, mul_zero, map_zero]

theorem uni_emb (d m : ℕ) {X : Matrix (Fin d) (Fin d) F} (hX : conjTr σ X * X = 1) :
    conjTr σ (emb d m X) * emb d m X = 1 := by
  rw [emb_conjTr, ← emb_mul, hX, emb_one]

end Embed

variable {F : Type} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime] [CharP F p]

theorem mem_statedSU_iff (hF : Nat.card F = (p ^ f) ^ 2) {n : ℕ} (B : GL (Fin n) F) :
    B ∈ StatedSU n (p ^ f) F ↔ (B : Matrix (Fin n) (Fin n) F).det = 1 ∧
      conjTr (unitaryInvolution F p f) (B : Matrix (Fin n) (Fin n) F) *
        (B : Matrix (Fin n) (Fin n) F) = 1 := by
  rw [← SUid_eq_statedSU hF n]; exact mem_SUid

/-- Centre of `SU_n(q)` scalar data: a generator of the scalar subgroup. -/
theorem statedSU_center_gen (hF : Nat.card F = (p ^ f) ^ 2) (n : ℕ) [NeZero n] :
    ∃ (d m : ℕ) (ζ : F), n = d * m ∧ 0 < d ∧ IsPrimitiveRoot ζ d ∧ ζ ^ (p ^ f + 1) = 1 ∧
      ∃ z : StatedSU n (p ^ f) F, ((z : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = ζ • 1 ∧
        z ∈ Subgroup.center (StatedSU n (p ^ f) F) ∧
        (StatedScalars (Fin n) F).subgroupOf (StatedSU n (p ^ f) F) ≤ Subgroup.zpowers z := by
  classical
  obtain ⟨hcyc, -⟩ := CFSG.LieType.Steinberg.isCyclic_scalars_statedSU hF (n := n) (NeZero.pos n)
  obtain ⟨z0, hz0⟩ := IsCyclic.exists_generator
    (α := (StatedScalars (Fin n) F).subgroupOf (StatedSU n (p ^ f) F))
  have hz0m := Subgroup.mem_subgroupOf.1 z0.2
  obtain ⟨c, hc⟩ : ∃ c : Fˣ, Matrix.GeneralLinearGroup.scalar (Fin n) c =
      ((z0 : StatedSU n (p ^ f) F) : GL (Fin n) F) := hz0m
  have hmat : (((z0 : StatedSU n (p ^ f) F) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      (c : F) • 1 := by
    rw [← hc, Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    simp [Matrix.scalar_apply, diagonal_apply, one_apply]
  have hmem := (mem_statedSU_iff hF _).1 (z0 : StatedSU n (p ^ f) F).2
  obtain ⟨hdet, hunit⟩ := hmem
  rw [hmat] at hdet hunit
  have hζn : (c : F) ^ n = 1 := by simpa [det_smul] using hdet
  have hζσ : unitaryInvolution F p f c * (c : F) = 1 := by
    have := congrFun (congrFun hunit ⟨0, NeZero.pos n⟩) ⟨0, NeZero.pos n⟩
    simpa [conjTr, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using this
  have hζq : (c : F) ^ (p ^ f + 1) = 1 := by
    rw [unitaryInvolution_apply] at hζσ
    rw [pow_succ]; exact hζσ
  have hpos : 0 < orderOf (c : F) :=
    orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, NeZero.pos n, hζn⟩)
  obtain ⟨m, hm⟩ := orderOf_dvd_of_pow_eq_one hζn
  refine ⟨orderOf (c : F), m, c, hm, hpos, IsPrimitiveRoot.orderOf _, hζq,
    (z0 : StatedSU n (p ^ f) F), hmat, ?_, ?_⟩
  · exact CFSG.LieType.Steinberg.CentralExt.SUEvenTwo.statedScalars_subgroupOf_le_center n _ F z0.2
  · intro w hw
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hz0 ⟨w, hw⟩)
    exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩

/-- (`qs-dstar-typeU-witness`) -/
theorem statedSU_witness (hF : Nat.card F = (p ^ f) ^ 2) (n : ℕ) [NeZero n] :
    ∃ A B : StatedSU n (p ^ f) F, ⁅A, B⁆ ∈ Subgroup.center (StatedSU n (p ^ f) F) ∧
      (StatedScalars (Fin n) F).subgroupOf (StatedSU n (p ^ f) F) ≤ Subgroup.zpowers ⁅A, B⁆ := by
  obtain ⟨d, m, ζ, hn, hd, hζ, hζq, z, hz, hzc, hzgen⟩ := statedSU_center_gen hF n
  subst hn
  haveI : NeZero d := ⟨hd.ne'⟩
  have hq : 2 ≤ p ^ f := by
    by_contra hlt
    have h1 : p ^ f ≤ 1 := by omega
    have h2 : Nat.card F ≤ 1 := by rw [hF]; nlinarith [Nat.zero_le (p ^ f)]
    have h3 : 1 < Nat.card F := by
      haveI := Fintype.ofFinite F
      rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    omega
  obtain ⟨A, B, hA, hB, hAu, hBu, hBA⟩ := uheis_pair (d := d) hF hq
    (unitaryInvolution F p f) (fun x => unitaryInvolution_apply F p f x) ζ hζ hζq
  let A' : GL (Fin (d * m)) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (emb d m A) (by rw [emb_det, hA]; simp)
  let B' : GL (Fin (d * m)) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (emb d m B) (by rw [emb_det, hB]; simp)
  have hA' : A' ∈ StatedSU (d * m) (p ^ f) F :=
    (mem_statedSU_iff hF _).2 ⟨by change (emb d m A).det = 1; rw [emb_det, hA, one_pow],
      uni_emb _ d m hAu⟩
  have hB' : B' ∈ StatedSU (d * m) (p ^ f) F :=
    (mem_statedSU_iff hF _).2 ⟨by change (emb d m B).det = 1; rw [emb_det, hB, one_pow],
      uni_emb _ d m hBu⟩
  have hcomm : ⁅(⟨B', hB'⟩ : StatedSU (d * m) (p ^ f) F), ⟨A', hA'⟩⁆ = z := by
    apply commutatorElement_eq_of_mul_eq
    apply Subtype.ext
    apply Units.ext
    change emb d m B * emb d m A = (((z : GL (Fin (d * m)) F) : Matrix _ _ F)) *
      (emb d m A * emb d m B)
    rw [← emb_mul, ← emb_mul, hBA, emb_smul, hz, smul_mul_assoc, Matrix.one_mul]
  exact ⟨⟨B', hB'⟩, ⟨A', hA'⟩, hcomm ▸ hzc, hcomm ▸ hzgen⟩

end NikolovSegal.Quasisimple.DStar.TypeU

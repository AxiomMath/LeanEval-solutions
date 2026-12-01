module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Solve
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Sur
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.CoverUtil

/-!
# The Siegel radical `P⁺ = {u(S)}` is covered with ONE scalar per automorphism (node `lfU-radical`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `u(M)` for a matrix `M` with `M* = -M`. -/
@[expose] noncomputable def uM (σ : F ≃+* F) (M : Matrix ι ι F) (hM : cj σ M = -M) : UH σ ι :=
  uPl σ ⟨M, (mem_skew σ).mpr hM⟩

theorem uM_mul (M N : Matrix ι ι F) (hM : cj σ M = -M) (hN : cj σ N = -N) :
    uM σ M hM * uM σ N hN = uM σ (M + N) (by rw [cj_add, hM, hN, neg_add]) := by
  unfold uM
  exact uPl_mul σ _ _

theorem uM_inv (M : Matrix ι ι F) (hM : cj σ M = -M) :
    (uM σ M hM)⁻¹ = uM σ (-M) (by rw [cj_neg, hM]) := by
  unfold uM
  exact uPl_neg σ _

theorem uM_zero : uM σ (0 : Matrix ι ι F) (by rw [cj_zero, neg_zero]) = 1 := by
  unfold uM
  exact uPl_zero σ

theorem cj_sum' {L : ℕ} (Y : Fin L → Matrix ι ι F) :
    cj σ (∑ k, Y k) = ∑ k, cj σ (Y k) := by
  induction L with
  | zero => simp [cj_zero]
  | succ L ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, cj_add, ih (fun k => Y k.succ)]

theorem cj_sum_neg {L : ℕ} (Y : Fin L → Matrix ι ι F) (hY : ∀ k, cj σ (Y k) = - Y k) :
    cj σ (∑ k, Y k) = - ∑ k, Y k := by
  rw [cj_sum']; simp [hY, Finset.sum_neg_distrib]

theorem prodFin_uM : ∀ {L : ℕ} (Y : Fin L → Matrix ι ι F) (hY : ∀ k, cj σ (Y k) = - Y k),
    prodFin (fun k => uM σ (Y k) (hY k)) = uM σ (∑ k, Y k) (cj_sum_neg Y hY) := by
  intro L
  induction L with
  | zero => intro Y hY; simp [prodFin, uM_zero]
  | succ L ih =>
    intro Y hY
    have h1 : prodFin (fun k => uM σ (Y k) (hY k)) =
        uM σ (Y 0) (hY 0) * prodFin (fun k : Fin L => uM σ (Y k.succ) (hY k.succ)) := by
      simp [prodFin, List.ofFn_succ]
    rw [h1, ih (fun k => Y k.succ) (fun k => hY k.succ), uM_mul]
    congr 1
    rw [Fin.sum_univ_succ]

section Conj

variable {m : ℕ}

/-- `diag(u, 1, …, 1)`. -/
@[expose] noncomputable def dU (u : Fˣ) : GL (Fin (m + 1)) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (diagonal (dvec (u : F) : Fin (m + 1) → F)) (by
    rw [det_diagonal]
    unfold dvec
    rw [Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp)

theorem dU_coe (u : Fˣ) : ((dU u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
    diagonal (dvec (u : F) : Fin (m + 1) → F) := rfl

/-- The scalar Levi element `diag(λ, λ̄⁻¹)` for `λ ∈ Fix σ`. -/
@[expose] noncomputable def scLevi (hσ : IsUnitaryInvolution σ) (lam : F) (hlam : σ lam = lam)
    (hne : lam ≠ 0) : UH σ (Fin (m + 1)) :=
  levi hσ (Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) (Units.mk0 lam hne)) (by
    simp [Matrix.GeneralLinearGroup.coe_scalar, det_smul, hlam])

theorem scLevi_uM (hσ : IsUnitaryInvolution σ) (lam : F) (hlam : σ lam = lam) (hne : lam ≠ 0)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hM : cj σ M = -M) :
    scLevi hσ lam hlam hne * uM σ M hM * (scLevi hσ lam hlam hne)⁻¹ =
      uM σ (lam ^ 2 • M) (by rw [cj_smul, hM, map_pow, hlam, smul_neg]) := by
  rw [mul_inv_eq_iff_eq_mul]
  unfold uM scLevi
  rw [levi_mul_uPl]
  congr 2
  apply Subtype.ext
  simp only [skewConj_coe, Matrix.GeneralLinearGroup.coe_scalar, Units.val_mk0, Matrix.scalar_apply,
    cj_diagonal, Function.comp_def, hlam]
  ext p q
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
  ring

theorem cj_twM (hσ : ∀ x, σ (σ x) = x) (d : Fin (m + 1) → F) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hM : cj σ M = -M) :
    cj σ (twM σ d φ M) = - twM σ d φ M := by
  unfold twM
  rw [cj_mul, cj_mul, cj_cj hσ, cj_map φ hφ, hM, Matrix.map_neg _ (fun a => map_neg φ a)]
  simp [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]

theorem stdAut_uM (hσ : IsUnitaryInvolution σ) (u : Fˣ) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hM : cj σ M = -M) :
    stdAut hσ.invol (dU u) φ hφ (uM σ M hM) =
      uM σ (twM σ (dvec (u : F)) φ M) (cj_twM hσ.invol _ φ hφ M hM) := by
  unfold uM
  rw [stdAut_uPl hσ (dU u) φ hφ]
  congr 1

theorem conjStd_uM (hσ : IsUnitaryInvolution σ) (lam : F) (hlam : σ lam = lam) (hne : lam ≠ 0)
    (u : Fˣ) (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x))
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hM : cj σ M = -M) :
    ((MulAut.conj (scLevi hσ lam hlam hne) * stdAut hσ.invol (dU u) φ hφ :
      MulAut (UH σ (Fin (m + 1))))) (uM σ M hM) =
      uM σ (lam ^ 2 • twM σ (dvec (u : F)) φ M)
        (by rw [cj_smul, cj_twM hσ.invol _ φ hφ M hM, map_pow, hlam, smul_neg]) := by
  rw [MulAut.mul_apply, stdAut_uM hσ u φ hφ M hM, MulAut.conj_apply, scLevi_uM]

theorem uM_congr {A B : Matrix ι ι F} (h : A = B) (hA : cj σ A = -A) (hB : cj σ B = -B) :
    uM σ A hA = uM σ B hB := by subst h; rfl

theorem twComm_uM (β : MulAut (UH σ ι)) {M A : Matrix ι ι F} (hM : cj σ M = -M)
    (hA : cj σ A = -A) (h : β (uM σ M hM) = uM σ A hA) :
    twComm β (uM σ M hM) = uM σ (-M + A) (by rw [cj_add, cj_neg, hM, hA]; abel) := by
  unfold twComm
  rw [h, uM_inv, uM_mul]

/-- The `ι`-indexed scalar Levi elements as a family. -/
theorem radical_off_cover (hσ : IsUnitaryInvolution σ) {m L : ℕ} (u : Fin L → Fˣ)
    (φ : Fin L → F ≃+* F) (hφ : ∀ k x, φ k (σ x) = σ (φ k x)) (lam : Fin L → F)
    (hlam : ∀ k, σ (lam k) = lam k ∧ lam k ≠ 0)
    (H : ∀ a b : Fin (m + 1), a < b → ∀ y : F, ∃ t : Fin L → F,
      y = ∑ k, ((dvec (u k : F) : Fin (m + 1) → F) a * σ ((dvec (u k : F) : Fin (m + 1) → F) b) *
        lam k ^ 2 * φ k (t k) - t k))
    (y : Fin (m + 1) → Fin (m + 1) → F) :
    ∃ t : Fin L → Fin (m + 1) → Fin (m + 1) → F,
      uM σ (skewOff σ y) (cj_skewOff hσ.invol y) =
        prodFin fun k => twComm (MulAut.conj (scLevi hσ (lam k) (hlam k).1 (hlam k).2) *
          stdAut hσ.invol (dU (u k)) (φ k) (hφ k)) (uM σ (skewOff σ (t k)) (cj_skewOff hσ.invol _))
              := by
  obtain ⟨t, ht⟩ := off_solve hσ.invol (fun k => dvec (u k : F)) φ hφ lam (fun k => (hlam k).1) H y
  refine ⟨t, ?_⟩
  have hk : ∀ k, twComm (MulAut.conj (scLevi hσ (lam k) (hlam k).1 (hlam k).2) *
          stdAut hσ.invol (dU (u k)) (φ k) (hφ k)) (uM σ (skewOff σ (t k)) (cj_skewOff hσ.invol _))
              =
      uM σ (lam k ^ 2 • twM σ (dvec (u k : F)) (φ k) (skewOff σ (t k)) - skewOff σ (t k))
        (by
          rw [cj_sub, cj_smul, cj_twM hσ.invol _ _ (hφ k) _ (cj_skewOff hσ.invol _),
            cj_skewOff hσ.invol, map_pow, (hlam k).1]
          simp only [smul_neg]; abel) := by
    intro k
    rw [twComm_uM _ (cj_skewOff hσ.invol _) _ (conjStd_uM hσ (lam k) (hlam k).1 (hlam k).2
      (u k) (φ k) (hφ k) _ (cj_skewOff hσ.invol _))]
    apply uM_congr
    abel
  simp only [hk]
  rw [prodFin_uM]
  apply uM_congr
  exact ht.symm

theorem radical_diag_cover (hσ : IsUnitaryInvolution σ) {m L : ℕ} (u : Fin L → Fˣ)
    (φ : Fin L → F ≃+* F) (hφ : ∀ k x, φ k (σ x) = σ (φ k x)) (lam : Fin L → F)
    (hlam : ∀ k, σ (lam k) = lam k ∧ lam k ≠ 0)
    (H : ∀ a : Fin (m + 1), ∀ z : F, σ z = - z → ∃ t : Fin L → F, (∀ k, σ (t k) = - t k) ∧
      z = ∑ k, ((dvec (u k : F) : Fin (m + 1) → F) a * σ ((dvec (u k : F) : Fin (m + 1) → F) a) *
        lam k ^ 2 * φ k (t k) - t k))
    (z : Fin (m + 1) → F) (hz : ∀ a, σ (z a) = - z a) :
    ∃ t : Fin L → Fin (m + 1) → F, ∃ ht : ∀ k a, σ (t k a) = - t k a,
      uM σ (skewDiag z) (cj_skewDiag hσ.invol z hz) =
        prodFin fun k => twComm (MulAut.conj (scLevi hσ (lam k) (hlam k).1 (hlam k).2) *
          stdAut hσ.invol (dU (u k)) (φ k) (hφ k))
            (uM σ (skewDiag (t k)) (cj_skewDiag hσ.invol _ (ht k))) := by
  obtain ⟨t, ht1, ht2⟩ := diag_solve (fun k => dvec (u k : F)) φ lam H z hz
  refine ⟨t, ht1, ?_⟩
  have hk : ∀ k, twComm (MulAut.conj (scLevi hσ (lam k) (hlam k).1 (hlam k).2) *
          stdAut hσ.invol (dU (u k)) (φ k) (hφ k))
            (uM σ (skewDiag (t k)) (cj_skewDiag hσ.invol _ (ht1 k))) =
      uM σ (lam k ^ 2 • twM σ (dvec (u k : F)) (φ k) (skewDiag (t k)) - skewDiag (t k))
        (by
          rw [cj_sub, cj_smul, cj_twM hσ.invol _ _ (hφ k) _ (cj_skewDiag hσ.invol _ (ht1 k)),
            cj_skewDiag hσ.invol _ (ht1 k), map_pow, (hlam k).1]
          simp only [smul_neg]; abel) := by
    intro k
    rw [twComm_uM _ (cj_skewDiag hσ.invol _ (ht1 k)) _ (conjStd_uM hσ (lam k) (hlam k).1
      (hlam k).2 (u k) (φ k) (hφ k) _ (cj_skewDiag hσ.invol _ (ht1 k)))]
    apply uM_congr
    abel
  simp only [hk]
  rw [prodFin_uM]
  apply uM_congr
  exact ht2.symm

open Pointwise in
/-- **The Siegel radical of `SU_{2m+2}` is covered**: one scalar Levi element per standard
automorphism, for every `m` (absolute number `L` of automorphisms). -/
theorem radical_cover : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F → ∀ (m : ℕ) (u : Fin L → Fˣ)
    (φ : Fin L → (F ≃+* F)) (hφ : ∀ k x, φ k (σ x) = σ (φ k x)),
    ∃ c : Fin L → UH σ (Fin (m + 1)),
      CoverSet (Set.range (uPl σ)) (Set.range (uPl σ))
        (fun k => MulAut.conj (c k) * stdAut hσ.invol (dU (u k)) (φ k) (hφ k)) := by
  obtain ⟨K₁, L₀, hoff⟩ := off_lam
  obtain ⟨K₂, L₁, hdiag⟩ := diag_lam
  refine ⟨max K₁ K₂, 2 * L₀ + 2 * L₁, fun F _ _ σ hσ hK m u φ hφ => ?_⟩
  obtain ⟨lamA, hlamA, HA⟩ := hoff F σ hσ (lt_of_le_of_lt (le_max_left _ _) hK) m
    (fun k => u (Fin.castAdd _ k)) (fun k => φ (Fin.castAdd _ k))
  obtain ⟨lamB, hlamB, HB⟩ := hdiag F σ hσ (lt_of_le_of_lt (le_max_right _ _) hK) m
    (fun k => u (Fin.natAdd _ k)) (fun k => φ (Fin.natAdd _ k)) (fun k => hφ _)
  let lam : Fin (2 * L₀ + 2 * L₁) → F := Fin.append lamA lamB
  have hlam : ∀ k, σ (lam k) = lam k ∧ lam k ≠ 0 := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simpa [lam] using hlamA j
    · simpa [lam] using hlamB j
  refine ⟨fun k => scLevi hσ (lam k) (hlam k).1 (hlam k).2, ?_⟩
  -- the two families
  have CA : CoverSet {g : UH σ (Fin (m + 1)) | ∃ y, g = uM σ (skewOff σ y) (cj_skewOff hσ.invol y)}
      (Set.range (uPl σ))
      (fun k : Fin (2 * L₀) => MulAut.conj (scLevi hσ (lam (Fin.castAdd _ k)) (hlam _).1 (hlam _).2)
          *
        stdAut hσ.invol (dU (u (Fin.castAdd _ k))) (φ (Fin.castAdd _ k)) (hφ _ )) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨t, ht⟩ := radical_off_cover hσ (fun k : Fin (2 * L₀) => u (Fin.castAdd _ k))
      (fun k => φ (Fin.castAdd _ k)) (fun k => hφ _) (fun k => lam (Fin.castAdd _ k))
      (fun k => hlam _) (by
        intro a b hab y'
        obtain ⟨t, ht⟩ := HA a b hab y'
        refine ⟨t, ?_⟩
        simpa [lam] using ht) y
    exact ⟨fun k => uM σ (skewOff σ (t k)) (cj_skewOff hσ.invol _), fun k => ⟨_, rfl⟩, ht⟩
  have CB : CoverSet {g : UH σ (Fin (m + 1)) | ∃ (z : Fin (m + 1) → F) (hz : ∀ a, σ (z a) = - z a),
      g = uM σ (skewDiag z) (cj_skewDiag hσ.invol z hz)} (Set.range (uPl σ))
      (fun k : Fin (2 * L₁) => MulAut.conj (scLevi hσ (lam (Fin.natAdd _ k)) (hlam _).1 (hlam _).2)
          *
        stdAut hσ.invol (dU (u (Fin.natAdd _ k))) (φ (Fin.natAdd _ k)) (hφ _)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht1, ht⟩ := radical_diag_cover hσ (fun k : Fin (2 * L₁) => u (Fin.natAdd _ k))
      (fun k => φ (Fin.natAdd _ k)) (fun k => hφ _) (fun k => lam (Fin.natAdd _ k))
      (fun k => hlam _) (by
        intro a z' hz'
        obtain ⟨t, ht1, ht⟩ := HB a z' hz'
        refine ⟨t, ht1, ?_⟩
        simpa [lam] using ht) z hz
    exact ⟨fun k => uM σ (skewDiag (t k)) (cj_skewDiag hσ.invol _ (ht1 k)), fun k => ⟨_, rfl⟩, ht⟩
  have hmul := CA.mul CB
  have hfun : (fun k : Fin (2 * L₀ + 2 * L₁) =>
      (MulAut.conj (scLevi hσ (lam k) (hlam k).1 (hlam k).2) *
      stdAut hσ.invol (dU (u k)) (φ k) (hφ k) : MulAut (UH σ (Fin (m + 1))))) = Fin.append
      (fun k : Fin (2 * L₀) =>
        (MulAut.conj (scLevi hσ (lam (Fin.castAdd _ k)) (hlam _).1 (hlam _).2) *
        stdAut hσ.invol (dU (u (Fin.castAdd _ k))) (φ (Fin.castAdd _ k)) (hφ _) :
          MulAut (UH σ (Fin (m + 1)))))
      (fun k : Fin (2 * L₁) =>
        (MulAut.conj (scLevi hσ (lam (Fin.natAdd _ k)) (hlam _).1 (hlam _).2) *
        stdAut hσ.invol (dU (u (Fin.natAdd _ k))) (φ (Fin.natAdd _ k)) (hφ _) :
          MulAut (UH σ (Fin (m + 1))))) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp
  rw [hfun]
  refine hmul.mono ?_ subset_rfl
  rintro _ ⟨S, rfl⟩
  have hS := (mem_skew σ).1 S.2
  have hz : ∀ a, σ ((S : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a) =
      - (S : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a := fun a => by
    have := congrFun (congrFun hS a) a
    simpa [cj] using this
  refine ⟨uM σ (skewOff σ (fun a b => (S : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b))
      (cj_skewOff hσ.invol _), ⟨_, rfl⟩,
    uM σ (skewDiag (fun a => (S : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a))
      (cj_skewDiag hσ.invol _ hz), ⟨_, hz, rfl⟩, ?_⟩
  show _ * _ = _
  rw [uM_mul]
  unfold uM
  congr 1
  apply Subtype.ext
  exact (skew_decomp hσ.invol (S : Matrix (Fin (m + 1)) (Fin (m + 1)) F) hS).symm

end Conj

end NikolovSegal.Quasisimple.LargeField.U

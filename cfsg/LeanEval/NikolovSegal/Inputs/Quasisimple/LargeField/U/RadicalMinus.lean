module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Radical

/-!
# The opposite Siegel radical `P⁻ = {l(T)}` (node `lfU-radical-minus`)

Mirror of `Radical.lean`: the inner element is `scLevi (λ⁻¹)` and the standard automorphism acts by
`twM` with the unit `(σ u)⁻¹`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `l(M)` for a matrix `M` with `M* = -M`. -/
@[expose] noncomputable def lM (σ : F ≃+* F) (M : Matrix ι ι F) (hM : cj σ M = -M) : UH σ ι :=
  lMi σ ⟨M, (mem_skew σ).mpr hM⟩

theorem lM_mul (M N : Matrix ι ι F) (hM : cj σ M = -M) (hN : cj σ N = -N) :
    lM σ M hM * lM σ N hN = lM σ (M + N) (by rw [cj_add, hM, hN, neg_add]) := by
  unfold lM
  exact lMi_mul σ _ _

theorem lM_inv (M : Matrix ι ι F) (hM : cj σ M = -M) :
    (lM σ M hM)⁻¹ = lM σ (-M) (by rw [cj_neg, hM]) := by
  unfold lM
  exact lMi_neg σ _

theorem lM_zero : lM σ (0 : Matrix ι ι F) (by rw [cj_zero, neg_zero]) = 1 := by
  unfold lM
  exact lMi_zero σ

theorem prodFin_lM : ∀ {L : ℕ} (Y : Fin L → Matrix ι ι F) (hY : ∀ k, cj σ (Y k) = - Y k),
    prodFin (fun k => lM σ (Y k) (hY k)) = lM σ (∑ k, Y k) (cj_sum_neg Y hY) := by
  intro L
  induction L with
  | zero => intro Y hY; simp [prodFin, lM_zero]
  | succ L ih =>
    intro Y hY
    have h1 : prodFin (fun k => lM σ (Y k) (hY k)) =
        lM σ (Y 0) (hY 0) * prodFin (fun k : Fin L => lM σ (Y k.succ) (hY k.succ)) := by
      simp [prodFin, List.ofFn_succ]
    rw [h1, ih (fun k => Y k.succ) (fun k => hY k.succ), lM_mul]
    congr 1
    rw [Fin.sum_univ_succ]

theorem lM_congr {A B : Matrix ι ι F} (h : A = B) (hA : cj σ A = -A) (hB : cj σ B = -B) :
    lM σ A hA = lM σ B hB := by subst h; rfl

theorem twComm_lM (β : MulAut (UH σ ι)) {M A : Matrix ι ι F} (hM : cj σ M = -M)
    (hA : cj σ A = -A) (h : β (lM σ M hM) = lM σ A hA) :
    twComm β (lM σ M hM) = lM σ (-M + A) (by rw [cj_add, cj_neg, hM, hA]; abel) := by
  unfold twComm
  rw [h, lM_inv, lM_mul]

section Conj

variable {m : ℕ}

theorem scLevi_lM (hσ : IsUnitaryInvolution σ) (lam : F) (hlam : σ lam = lam) (hne : lam ≠ 0)
    (hlam' : σ lam⁻¹ = lam⁻¹) (hne' : lam⁻¹ ≠ 0)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hM : cj σ M = -M) :
    scLevi hσ lam⁻¹ hlam' hne' * lM σ M hM * (scLevi hσ lam⁻¹ hlam' hne')⁻¹ =
      lM σ (lam ^ 2 • M) (by rw [cj_smul, hM, map_pow, hlam, smul_neg]) := by
  rw [mul_inv_eq_iff_eq_mul]
  unfold lM scLevi
  rw [levi_mul_lMi]
  congr 2
  apply Subtype.ext
  have e : (Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) (Units.mk0 lam⁻¹ hne'))⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) (Units.mk0 lam hne) := by
    rw [← map_inv]; congr 1; ext; simp
  simp only [skewConj'_coe, e, Matrix.GeneralLinearGroup.coe_scalar, Units.val_mk0,
      Matrix.scalar_apply,
    cj_diagonal, Function.comp_def, hlam]
  ext p q
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
  ring

theorem dU_inv_coe (u : Fˣ) : (((dU u : GL (Fin (m + 1)) F)⁻¹ : GL (Fin (m + 1)) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F) = diagonal (dvec ((u⁻¹ : Fˣ) : F) : Fin (m + 1) → F) := by
  have h : (dU u : GL (Fin (m + 1)) F) * dU u⁻¹ = 1 := by
    apply Units.ext
    show (diagonal (dvec (u : F) : Fin (m + 1) → F)) * diagonal (dvec ((u⁻¹ : Fˣ) : F)) = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases hi : i = 0
    · subst hi; simp [dvec_zero]
    · simp [dvec_ne _ hi]
  rw [inv_eq_of_mul_eq_one_right h]
  rfl

theorem cj_dvec (x : F) (hσ : ∀ x, σ (σ x) = x) :
    (σ ∘ (dvec x : Fin (m + 1) → F)) = dvec (σ x) := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [dvec_zero]
  · simp [dvec_ne _ hi]

theorem stdAut_lM (hσ : IsUnitaryInvolution σ) (u : Fˣ) (φ : F ≃+* F)
    (hφ : ∀ x, φ (σ x) = σ (φ x)) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hM : cj σ M = -M) :
    stdAut hσ.invol (dU u) φ hφ (lM σ M hM) =
      lM σ (twM σ (dvec ((σ (u : F))⁻¹)) φ M) (cj_twM hσ.invol _ φ hφ M hM) := by
  apply UH.ext_mat
  have hl : (UH.mat (lM σ M hM)) = fromBlocks 1 0 M 1 := lMi_mat σ _
  have hl2 : (UH.mat (lM σ (twM σ (dvec ((σ (u : F))⁻¹)) φ M) (cj_twM hσ.invol _ φ hφ M hM))) =
      fromBlocks 1 0 (twM σ (dvec ((σ (u : F))⁻¹)) φ M) 1 := lMi_mat σ _
  rw [hl2]
  show ((leviGL σ (dU u) * glMap φ ((lM σ M hM : UH σ (Fin (m + 1))) :
    GL (Fin (m + 1) ⊕ Fin (m + 1)) F) * (leviGL σ (dU u))⁻¹ :
    GL (Fin (m + 1) ⊕ Fin (m + 1)) F) : Matrix (Fin (m + 1) ⊕ Fin (m + 1))
      (Fin (m + 1) ⊕ Fin (m + 1)) F) = _
  rw [leviGL_inv hσ.invol]
  have hl' : (((lM σ M hM : UH σ (Fin (m + 1))) : GL (Fin (m + 1) ⊕ Fin (m + 1)) F) :
      Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) F) = fromBlocks 1 0 M 1 :=
    lMi_mat σ _
  have hinv : (((dU u : GL (Fin (m + 1)) F)⁻¹ : GL (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) = diagonal (dvec ((u⁻¹ : Fˣ) : F)) := dU_inv_coe u
  have hc : cj σ (diagonal (dvec ((u⁻¹ : Fˣ) : F) : Fin (m + 1) → F)) =
      diagonal (dvec ((σ (u : F))⁻¹) : Fin (m + 1) → F) := by
    rw [cj_diagonal, cj_dvec _ hσ.invol, Units.val_inv_eq_inv_val, map_inv₀]
  have hc' : cj σ (diagonal (dvec ((σ (u : F))⁻¹) : Fin (m + 1) → F)) =
      diagonal (dvec ((u⁻¹ : Fˣ) : F) : Fin (m + 1) → F) := by
    rw [cj_diagonal, cj_dvec _ hσ.invol, map_inv₀, hσ.invol, Units.val_inv_eq_inv_val]
  have hinv2 : (cj σ (((dU u : GL (Fin (m + 1)) F)⁻¹ : GL (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F)) = diagonal (dvec ((σ (u : F))⁻¹) : Fin (m + 1) → F) :=
          by
    rw [hinv, hc]
  have hdu : (((dU u : GL (Fin (m + 1)) F)) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      diagonal (dvec (u : F)) := dU_coe u
  have h1 : ((dU u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
      (((dU u : GL (Fin (m + 1)) F)⁻¹ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
          = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1' : (((dU u : GL (Fin (m + 1)) F)⁻¹ : GL (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) * ((dU u : GL (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h3 : cj σ (((dU u : GL (Fin (m + 1)) F)⁻¹ : GL (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) * cj σ ((dU u : GL (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) = 1 := by
    rw [← cj_mul, h1, cj_one]
  simp only [Units.val_mul, leviGL_val, glMap_val, hl', leviMat, inv_inv]
  rw [Matrix.fromBlocks_map, Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_zero _
      (map_zero φ)]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add, h1, h1', h3]
  simp only [twM, hinv2, hinv, hc', hc]


/-- The unit `(σ u)⁻¹`. -/
@[expose] noncomputable def uBar (σ : F ≃+* F) (u : Fˣ) : Fˣ :=
  Units.mk0 ((σ (u : F))⁻¹) (inv_ne_zero ((map_ne_zero σ).mpr (Units.ne_zero u)))

theorem hlamI (hσ : IsUnitaryInvolution σ) {L : ℕ} (lam : Fin L → F)
    (hlam : ∀ k, σ (lam k) = lam k ∧ lam k ≠ 0) (k : Fin L) :
    σ (lam k)⁻¹ = (lam k)⁻¹ ∧ (lam k)⁻¹ ≠ 0 :=
  ⟨by rw [map_inv₀, (hlam k).1], inv_ne_zero (hlam k).2⟩

theorem conjStd_lM (hσ : IsUnitaryInvolution σ) (lam : F) (hlam : σ lam = lam) (hne : lam ≠ 0)
    (hlam' : σ lam⁻¹ = lam⁻¹) (hne' : lam⁻¹ ≠ 0)
    (u : Fˣ) (φ : F ≃+* F) (hφ : ∀ x, φ (σ x) = σ (φ x))
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hM : cj σ M = -M) :
    ((MulAut.conj (scLevi hσ lam⁻¹ hlam' hne') * stdAut hσ.invol (dU u) φ hφ :
      MulAut (UH σ (Fin (m + 1))))) (lM σ M hM) =
      lM σ (lam ^ 2 • twM σ (dvec ((uBar σ u : Fˣ) : F)) φ M)
        (by rw [cj_smul, cj_twM hσ.invol _ φ hφ M hM, map_pow, hlam, smul_neg]) := by
  rw [MulAut.mul_apply, stdAut_lM hσ u φ hφ M hM, MulAut.conj_apply, scLevi_lM hσ lam hlam hne]
  rfl

/-- The `ι`-indexed scalar Levi elements as a family. -/
theorem radical_off_cover_minus (hσ : IsUnitaryInvolution σ) {m L : ℕ} (u : Fin L → Fˣ)
    (φ : Fin L → F ≃+* F) (hφ : ∀ k x, φ k (σ x) = σ (φ k x)) (lam : Fin L → F)
    (hlam : ∀ k, σ (lam k) = lam k ∧ lam k ≠ 0)
    (H : ∀ a b : Fin (m + 1), a < b → ∀ y : F, ∃ t : Fin L → F,
      y = ∑ k, ((dvec ((uBar σ (u k) : Fˣ) : F) : Fin (m + 1) → F) a * σ
          ((dvec ((uBar σ (u k) : Fˣ) : F) : Fin (m + 1) → F) b) *
        lam k ^ 2 * φ k (t k) - t k))
    (y : Fin (m + 1) → Fin (m + 1) → F) :
    ∃ t : Fin L → Fin (m + 1) → Fin (m + 1) → F,
      lM σ (skewOff σ y) (cj_skewOff hσ.invol y) =
        prodFin fun k => twComm (MulAut.conj (scLevi hσ (lam k)⁻¹ (hlamI hσ lam hlam k).1
            (hlamI hσ lam hlam k).2) *
          stdAut hσ.invol (dU (u k)) (φ k) (hφ k)) (lM σ (skewOff σ (t k)) (cj_skewOff hσ.invol _))
              := by
  obtain ⟨t, ht⟩ := off_solve hσ.invol (fun k => dvec ((uBar σ (u k) : Fˣ) : F)) φ hφ lam
      (fun k => (hlam k).1) H y
  refine ⟨t, ?_⟩
  have hk : ∀ k, twComm (MulAut.conj (scLevi hσ (lam k)⁻¹ (hlamI hσ lam hlam k).1
      (hlamI hσ lam hlam k).2) *
          stdAut hσ.invol (dU (u k)) (φ k) (hφ k)) (lM σ (skewOff σ (t k)) (cj_skewOff hσ.invol _))
              =
      lM σ (lam k ^ 2 • twM σ (dvec ((uBar σ (u k) : Fˣ) : F)) (φ k) (skewOff σ (t k)) - skewOff σ
          (t k))
        (by
          rw [cj_sub, cj_smul, cj_twM hσ.invol _ _ (hφ k) _ (cj_skewOff hσ.invol _),
            cj_skewOff hσ.invol, map_pow, (hlam k).1]
          simp only [smul_neg]; abel) := by
    intro k
    rw [twComm_lM _ (cj_skewOff hσ.invol _) _ (conjStd_lM hσ (lam k) (hlam k).1 (hlam k).2
        (hlamI hσ lam hlam k).1 (hlamI hσ lam hlam k).2
      (u k) (φ k) (hφ k) _ (cj_skewOff hσ.invol _))]
    apply lM_congr
    abel
  simp only [hk]
  rw [prodFin_lM]
  apply lM_congr
  exact ht.symm

theorem radical_diag_cover_minus (hσ : IsUnitaryInvolution σ) {m L : ℕ} (u : Fin L → Fˣ)
    (φ : Fin L → F ≃+* F) (hφ : ∀ k x, φ k (σ x) = σ (φ k x)) (lam : Fin L → F)
    (hlam : ∀ k, σ (lam k) = lam k ∧ lam k ≠ 0)
    (H : ∀ a : Fin (m + 1), ∀ z : F, σ z = - z → ∃ t : Fin L → F, (∀ k, σ (t k) = - t k) ∧
      z = ∑ k, ((dvec ((uBar σ (u k) : Fˣ) : F) : Fin (m + 1) → F) a * σ
          ((dvec ((uBar σ (u k) : Fˣ) : F) : Fin (m + 1) → F) a) *
        lam k ^ 2 * φ k (t k) - t k))
    (z : Fin (m + 1) → F) (hz : ∀ a, σ (z a) = - z a) :
    ∃ t : Fin L → Fin (m + 1) → F, ∃ ht : ∀ k a, σ (t k a) = - t k a,
      lM σ (skewDiag z) (cj_skewDiag hσ.invol z hz) =
        prodFin fun k => twComm (MulAut.conj (scLevi hσ (lam k)⁻¹ (hlamI hσ lam hlam k).1
            (hlamI hσ lam hlam k).2) *
          stdAut hσ.invol (dU (u k)) (φ k) (hφ k))
            (lM σ (skewDiag (t k)) (cj_skewDiag hσ.invol _ (ht k))) := by
  obtain ⟨t, ht1, ht2⟩ := diag_solve (fun k => dvec ((uBar σ (u k) : Fˣ) : F)) φ lam H z hz
  refine ⟨t, ht1, ?_⟩
  have hk : ∀ k, twComm (MulAut.conj (scLevi hσ (lam k)⁻¹ (hlamI hσ lam hlam k).1
      (hlamI hσ lam hlam k).2) *
          stdAut hσ.invol (dU (u k)) (φ k) (hφ k))
            (lM σ (skewDiag (t k)) (cj_skewDiag hσ.invol _ (ht1 k))) =
      lM σ (lam k ^ 2 • twM σ (dvec ((uBar σ (u k) : Fˣ) : F)) (φ k) (skewDiag (t k)) - skewDiag
          (t k))
        (by
          rw [cj_sub, cj_smul, cj_twM hσ.invol _ _ (hφ k) _ (cj_skewDiag hσ.invol _ (ht1 k)),
            cj_skewDiag hσ.invol _ (ht1 k), map_pow, (hlam k).1]
          simp only [smul_neg]; abel) := by
    intro k
    rw [twComm_lM _ (cj_skewDiag hσ.invol _ (ht1 k)) _ (conjStd_lM hσ (lam k) (hlam k).1
      (hlam k).2 (hlamI hσ lam hlam k).1 (hlamI hσ lam hlam k).2 (u k) (φ k) (hφ k) _
          (cj_skewDiag hσ.invol _ (ht1 k)))]
    apply lM_congr
    abel
  simp only [hk]
  rw [prodFin_lM]
  apply lM_congr
  exact ht2.symm

open Pointwise in
/-- **The Siegel radical of `SU_{2m+2}` is covered**: one scalar Levi element per standard
automorphism, for every `m` (absolute number `L` of automorphisms). -/
theorem radical_cover_minus : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F] (σ : F ≃+* F)
    (hσ : IsUnitaryInvolution σ), K₀ < Nat.card F → ∀ (m : ℕ) (u : Fin L → Fˣ)
    (φ : Fin L → (F ≃+* F)) (hφ : ∀ k x, φ k (σ x) = σ (φ k x)),
    ∃ c : Fin L → UH σ (Fin (m + 1)),
      CoverSet (Set.range (lMi σ)) (Set.range (lMi σ))
        (fun k => MulAut.conj (c k) * stdAut hσ.invol (dU (u k)) (φ k) (hφ k)) := by
  obtain ⟨K₁, L₀, hoff⟩ := off_lam
  obtain ⟨K₂, L₁, hdiag⟩ := diag_lam
  refine ⟨max K₁ K₂, 2 * L₀ + 2 * L₁, fun F _ _ σ hσ hK m u φ hφ => ?_⟩
  obtain ⟨lamA, hlamA, HA⟩ := hoff F σ hσ (lt_of_le_of_lt (le_max_left _ _) hK) m
    (fun k => uBar σ (u (Fin.castAdd _ k))) (fun k => φ (Fin.castAdd _ k))
  obtain ⟨lamB, hlamB, HB⟩ := hdiag F σ hσ (lt_of_le_of_lt (le_max_right _ _) hK) m
    (fun k => uBar σ (u (Fin.natAdd _ k))) (fun k => φ (Fin.natAdd _ k)) (fun k => hφ _)
  let lam : Fin (2 * L₀ + 2 * L₁) → F := Fin.append lamA lamB
  have hlam : ∀ k, σ (lam k) = lam k ∧ lam k ≠ 0 := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simpa [lam] using hlamA j
    · simpa [lam] using hlamB j
  refine ⟨fun k => scLevi hσ (lam k)⁻¹ (hlamI hσ lam hlam k).1 (hlamI hσ lam hlam k).2, ?_⟩
  -- the two families
  have CA : CoverSet {g : UH σ (Fin (m + 1)) | ∃ y, g = lM σ (skewOff σ y) (cj_skewOff hσ.invol y)}
      (Set.range (lMi σ))
      (fun k : Fin (2 * L₀) => MulAut.conj (scLevi hσ (lam (Fin.castAdd _ k))⁻¹
          (hlamI hσ lam hlam _).1 (hlamI hσ lam hlam _).2) *
        stdAut hσ.invol (dU (u (Fin.castAdd _ k))) (φ (Fin.castAdd _ k)) (hφ _ )) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨t, ht⟩ := radical_off_cover_minus hσ (fun k : Fin (2 * L₀) => u (Fin.castAdd _ k))
      (fun k => φ (Fin.castAdd _ k)) (fun k => hφ _) (fun k => lam (Fin.castAdd _ k))
      (fun k => hlam _) (by
        intro a b hab y'
        obtain ⟨t, ht⟩ := HA a b hab y'
        refine ⟨t, ?_⟩
        simpa [lam] using ht) y
    exact ⟨fun k => lM σ (skewOff σ (t k)) (cj_skewOff hσ.invol _), fun k => ⟨_, rfl⟩, ht⟩
  have CB : CoverSet {g : UH σ (Fin (m + 1)) | ∃ (z : Fin (m + 1) → F) (hz : ∀ a, σ (z a) = - z a),
      g = lM σ (skewDiag z) (cj_skewDiag hσ.invol z hz)} (Set.range (lMi σ))
      (fun k : Fin (2 * L₁) => MulAut.conj (scLevi hσ (lam (Fin.natAdd _ k))⁻¹
          (hlamI hσ lam hlam _).1 (hlamI hσ lam hlam _).2) *
        stdAut hσ.invol (dU (u (Fin.natAdd _ k))) (φ (Fin.natAdd _ k)) (hφ _)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht1, ht⟩ := radical_diag_cover_minus hσ (fun k : Fin (2 * L₁) => u (Fin.natAdd _ k))
      (fun k => φ (Fin.natAdd _ k)) (fun k => hφ _) (fun k => lam (Fin.natAdd _ k))
      (fun k => hlam _) (by
        intro a z' hz'
        obtain ⟨t, ht1, ht⟩ := HB a z' hz'
        refine ⟨t, ht1, ?_⟩
        simpa [lam] using ht) z hz
    exact ⟨fun k => lM σ (skewDiag (t k)) (cj_skewDiag hσ.invol _ (ht1 k)), fun k => ⟨_, rfl⟩, ht⟩
  have hmul := CA.mul CB
  have hfun : (fun k : Fin (2 * L₀ + 2 * L₁) =>
      (MulAut.conj (scLevi hσ (lam k)⁻¹ (hlamI hσ lam hlam k).1 (hlamI hσ lam hlam k).2) *
      stdAut hσ.invol (dU (u k)) (φ k) (hφ k) : MulAut (UH σ (Fin (m + 1))))) = Fin.append
      (fun k : Fin (2 * L₀) =>
        (MulAut.conj (scLevi hσ (lam (Fin.castAdd _ k))⁻¹ (hlamI hσ lam hlam _).1
            (hlamI hσ lam hlam _).2) *
        stdAut hσ.invol (dU (u (Fin.castAdd _ k))) (φ (Fin.castAdd _ k)) (hφ _) :
          MulAut (UH σ (Fin (m + 1)))))
      (fun k : Fin (2 * L₁) =>
        (MulAut.conj (scLevi hσ (lam (Fin.natAdd _ k))⁻¹ (hlamI hσ lam hlam _).1
            (hlamI hσ lam hlam _).2) *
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
  refine ⟨lM σ (skewOff σ (fun a b => (S : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b))
      (cj_skewOff hσ.invol _), ⟨_, rfl⟩,
    lM σ (skewDiag (fun a => (S : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a a))
      (cj_skewDiag hσ.invol _ hz), ⟨_, hz, rfl⟩, ?_⟩
  show _ * _ = _
  rw [lM_mul]
  unfold lM
  congr 1
  apply Subtype.ext
  exact (skew_decomp hσ.invol (S : Matrix (Fin (m + 1)) (Fin (m + 1)) F) hS).symm

end Conj

end NikolovSegal.Quasisimple.LargeField.U

module

public import LeanEval.Ore.Lie.POmegaPlus.Two.Cosets
public import LeanEval.Ore.Lie.POmegaPlus.Peel.LeviOdd
public import LeanEval.Ore.Lie.POmegaPlus.Peel.LeviEven

/-!
# Target rank `2` of the Levi lemma
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin

variable {K : Type} [Field K] [Finite K]

theorem exists_ne_zero_one (hq : 3 ≤ Nat.card K) : ∃ l : K, l ≠ 0 ∧ l ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hsub : (Set.univ : Set K) ⊆ {0, 1} := by
    intro l _
    by_cases h0 : l = 0
    · simp [h0]
    · simp [hcon l h0]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_univ, Set.ncard_pair (zero_ne_one)] at this
  omega

theorem omega_two_le_Nsub' : StatedOmega (StatedQuadPlus 2 K) ≤ (Nsub : Subgroup (GL (Fin 2 ⊕ Fin 2) K)) := by
  rw [statedOmega_eq, Subgroup.commutator_def, Subgroup.closure_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact comm_mem_Nsub x y hx hy

theorem mem_C2_iff (hl : ∃ l : K, l ≠ 0 ∧ l ≠ 1) (g : GL (Fin 2 ⊕ Fin 2) K)
    (hg : g ∈ isoGrp (StatedQuadPlus 2 K)) :
    ogEquivP 2 ⟨g, hg⟩ ∈ commutator (OGP 2 K) ↔ g ∈ (Nsub : Subgroup (GL (Fin 2 ⊕ Fin 2) K)) := by
  rw [comm_mem_iff (quadPlus 2 K) _ rfl, ogEquivP_coe]
  have : g ∈ StatedOmega (StatedQuadPlus 2 K) ↔
      (toLinEquiv (Fin 2 ⊕ Fin 2) K g) ∈ ⁅TauCeti.QuadraticMap.orthogonalGroup (quadPlus 2 K),
        TauCeti.QuadraticMap.orthogonalGroup (quadPlus 2 K)⁆ := by
    rw [statedOmega_eq_comap (coe_quadPlus 2 K), Subgroup.mem_comap]; rfl
  show _ ∈ _ ↔ _
  rw [← this]
  exact ⟨fun h => omega_two_le_Nsub' h, fun h => Nsub_le_omega hl h⟩


theorem Jm_det : (Jm : Matrix (Fin 2) (Fin 2) K).det = 1 := by simp [Jm, Matrix.det_fin_two]

theorem levi_key_two_even [CharP K 2] (hq : 3 ≤ Nat.card K) (h : OGP 2 K)
    (hh : psiP 2 h ∈ commutator (OGP (2 + 1) K)) : h ∈ commutator (OGP 2 K) := by
  have hl := exists_ne_zero_one hq
  have h2 : ringChar K = 2 := ringChar.eq K 2
  obtain ⟨x, rfl⟩ := (ogEquivP (K := K) 2).surjective h
  rcases x with ⟨g, hg⟩
  rcases coset_even h2 hg with hn | hn
  · exact (mem_C2_iff hl g hg).2 hn
  · exfalso
    have hmem := (mem_C2_iff hl (g * tauGL) ((isoGrp _).mul_mem hg tauGL_mem)).2 hn
    have e : (⟨g * tauGL, (isoGrp _).mul_mem hg tauGL_mem⟩ : isoGrp (StatedQuadPlus 2 K)) =
        ⟨g, hg⟩ * ⟨tauGL, tauGL_mem⟩ := rfl
    rw [e, map_mul] at hmem
    have hQ1 : quadPlus 2 K (ofM (Jm : Matrix (Fin 2) (Fin 2) K)) = 1 := by
      rw [quad_ofM_det, Jm_det]
    have hQ2 : quadPlus (2 + 1) K (extV 2 (ofM (Jm : Matrix (Fin 2) (Fin 2) K))) = 1 := by
      rw [quadPlus_apply', Q_extV, ← quadPlus_apply', hQ1]
    haveI : Invertible (quadPlus 2 K (ofM (Jm : Matrix (Fin 2) (Fin 2) K))) := by
      rw [hQ1]; exact invertibleOne
    haveI : Invertible (quadPlus (2 + 1) K (extV 2 (ofM (Jm : Matrix (Fin 2) (Fin 2) K)))) := by
      rw [hQ2]; exact invertibleOne
    rw [tau_eq_reflection (by rw [hQ1]; exact one_ne_zero)] at hmem
    have h3 := psiP_comm_le 2 _ hmem
    rw [map_mul, psiP_reflection] at h3
    apply reflection_not_mem_comm (K := K) (m := 2 + 1) (by omega)
      (extV 2 (ofM (Jm : Matrix (Fin 2) (Fin 2) K))) (by rw [hQ2]; exact one_ne_zero)
    have := (commutator (OGP (2 + 1) K)).mul_mem ((commutator (OGP (2 + 1) K)).inv_mem hh) h3
    simpa using this


section Odd

variable [Invertible (2 : K)]

theorem PhiP_tau : PhiP 2 (ogEquivP (K := K) 2 ⟨tauGL, tauGL_mem⟩) = (-1, 1) := by
  have hQ1 : quadPlus 2 K (ofM (Jm : Matrix (Fin 2) (Fin 2) K)) = 1 := by
    rw [quad_ofM_det, Jm_det]
  haveI : Invertible (quadPlus 2 K (ofM (Jm : Matrix (Fin 2) (Fin 2) K))) := by
    rw [hQ1]; exact invertibleOne
  rw [tau_eq_reflection (by rw [hQ1]; exact one_ne_zero), PhiP,
    CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal]
  have hu : unitOfInvertible (quadPlus 2 K (ofM (Jm : Matrix (Fin 2) (Fin 2) K))) = 1 :=
    Units.ext (by rw [val_unitOfInvertible, hQ1]; rfl)
  rw [hu, map_one]

theorem PhiP_tNu (ν : K) (hν : ν ≠ 0) :
    PhiP 2 (ogEquivP (K := K) 2 ⟨tNu ν hν, tNu_mem ν hν⟩) =
      (1, TauCeti.squareClassHom (Units.mk0 ν hν)) := by
  have hQ1 : quadPlus 2 K (ofM (1 : Matrix (Fin 2) (Fin 2) K)) = 1 := by
    rw [quad_ofM_det]; simp
  have hQ2 : quadPlus 2 K (ofM (!![ν, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K)) = ν := by
    rw [quad_ofM_det]; simp [Matrix.det_fin_two]
  haveI : Invertible (quadPlus 2 K (ofM (1 : Matrix (Fin 2) (Fin 2) K))) := by
    rw [hQ1]; exact invertibleOne
  haveI : Invertible (quadPlus 2 K (ofM (!![ν, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K))) :=
    invertibleOfNonzero (by rw [hQ2]; exact hν)
  rw [tNu_eq_reflections ν hν, map_mul, PhiP,
    CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal,
    CFSG.ClassicalInvolution.detSpinorNorm_reflectionOrthogonal]
  have hu1 : unitOfInvertible (quadPlus 2 K (ofM (1 : Matrix (Fin 2) (Fin 2) K))) = 1 :=
    Units.ext (by rw [val_unitOfInvertible, hQ1]; rfl)
  have hu2 : unitOfInvertible (quadPlus 2 K (ofM (!![ν, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K))) =
      Units.mk0 ν hν := Units.ext (by rw [val_unitOfInvertible, hQ2]; rfl)
  rw [hu1, hu2, map_one]
  ext
  · simp
  · simp


theorem neg_one_ne_one' : (-1 : Kˣ) ≠ 1 := by
  intro h
  have := congrArg Units.val h
  simp only [Units.val_neg, Units.val_one] at this
  apply (Invertible.ne_zero (2 : K))
  linear_combination -this

theorem levi_key_two_odd (hq : 3 ≤ Nat.card K) (h : OGP 2 K)
    (hh : psiP 2 h ∈ commutator (OGP (2 + 1) K)) : h ∈ commutator (OGP 2 K) := by
  have hl := exists_ne_zero_one hq
  have hring : ringChar K ≠ 2 := by
    intro h2
    apply Invertible.ne_zero (2 : K)
    have := ringChar.spec K 2
    exact_mod_cast (this.2 (by rw [h2]))
  obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare hring
  have hν0 : ν ≠ 0 := fun h0 => hν (h0 ▸ ⟨0, by simp⟩)
  have hΦ : PhiP 2 h = 1 := by
    have := comm_le_ker_PhiP (2 + 1) hh
    rwa [detSpinorNorm_psiP] at this
  have hsq : TauCeti.squareClassHom (Units.mk0 ν hν0) ≠ 1 := by
    intro h1
    have : Units.mk0 ν hν0 ∈ (TauCeti.squareClassHom (K := K)).ker := h1
    rw [TauCeti.ker_squareClassHom, Subgroup.mem_square] at this
    obtain ⟨r, hr⟩ := this
    exact hν ⟨r, by simpa using congrArg Units.val hr⟩
  obtain ⟨x, rfl⟩ := (ogEquivP (K := K) 2).surjective h
  rcases x with ⟨g, hg⟩
  have hC : ∀ g' (hg' : g' ∈ isoGrp (StatedQuadPlus 2 K)), g' ∈ (Nsub : Subgroup _) →
      PhiP 2 (ogEquivP 2 ⟨g', hg'⟩) = 1 := fun g' hg' hn =>
    comm_le_ker_PhiP 2 ((mem_C2_iff hl g' hg').2 hn)
  have pt := PhiP_tNu ν hν0
  have pτ := PhiP_tau (K := K)
  rcases coset_odd hν hg with hn | hn | hn | hn
  · exact (mem_C2_iff hl g hg).2 hn
  · exfalso
    have h1 := hC _ ((isoGrp _).mul_mem hg ((isoGrp _).inv_mem (tNu_mem ν hν0))) hn
    have e : (⟨g * (tNu ν hν0)⁻¹, (isoGrp _).mul_mem hg ((isoGrp _).inv_mem (tNu_mem ν hν0))⟩ :
        isoGrp (StatedQuadPlus 2 K)) = ⟨g, hg⟩ * (⟨tNu ν hν0, tNu_mem ν hν0⟩)⁻¹ := rfl
    simp only [e, map_mul, map_inv] at h1
    rw [hΦ, pt, one_mul] at h1
    have := congrArg Prod.snd h1
    simp only [Prod.snd_inv, Prod.snd_one] at this
    exact hsq (by simpa using this)
  · exfalso
    have h1 := hC _ ((isoGrp _).mul_mem hg tauGL_mem) hn
    have e : (⟨g * tauGL, (isoGrp _).mul_mem hg tauGL_mem⟩ : isoGrp (StatedQuadPlus 2 K)) =
        ⟨g, hg⟩ * ⟨tauGL, tauGL_mem⟩ := rfl
    simp only [e, map_mul] at h1
    rw [hΦ, pτ, one_mul] at h1
    exact neg_one_ne_one' (congrArg Prod.fst h1)
  · exfalso
    have h1 := hC _ ((isoGrp _).mul_mem ((isoGrp _).mul_mem hg tauGL_mem)
      ((isoGrp _).inv_mem (tNu_mem ν hν0))) hn
    have e : (⟨g * tauGL * (tNu ν hν0)⁻¹, (isoGrp _).mul_mem ((isoGrp _).mul_mem hg tauGL_mem)
        ((isoGrp _).inv_mem (tNu_mem ν hν0))⟩ : isoGrp (StatedQuadPlus 2 K)) =
        ⟨g, hg⟩ * ⟨tauGL, tauGL_mem⟩ * (⟨tNu ν hν0, tNu_mem ν hν0⟩)⁻¹ := rfl
    simp only [e, map_mul, map_inv] at h1
    rw [hΦ, pt, pτ, one_mul] at h1
    have := congrArg Prod.fst h1
    simp only [Prod.fst_mul, Prod.fst_inv, Prod.fst_one, inv_one, mul_one] at this
    exact neg_one_ne_one' this

end Odd


end CFSG.LeanEval.Ore

module

public import LeanEval.NikolovSegal.Inputs.MS.LieModels.Semilinear
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoAllFields
public import CFSG.RankThree.PartTwo.Sec20.SimsAsc1411L2OddWords
public import CFSG.RankThree.PartTwo.Sec20.SimsAsc1411L2GenTorus
public import CFSG.Dihedral.Glauberman.DicksonMaxNode
public import CFSG.SignalizerFunctorTheorem.NearModels.PSLTwo.Arithmetic
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PGL2Cardinality
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2Cardinality
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.LinearRingEquiv
public import Mathlib.FieldTheory.Finite.GaloisField
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2PerfectOfCard
public import CFSG.LocalAnalysis.ComponentInitial.SteinbergBUProjectivePlaneCoordinateLinear

/-!
# `PSL_2(K)`: the adjoint linear model

`PSL_2(K)` acts faithfully on `M_2(K) ≅ K^4` by conjugation, and every automorphism is induced
by `PΓL_2(K)` (`semilinearAction_surjective`), hence acts semilinearly.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL2

open Matrix CFSG.ComponentClassification.CatalogueSchreierLinearTwo CFSG.GorensteinWalter
  CFSG.RankThree.PartTwo.Sec20

variable {K : Type} [Field K]

/-- Conjugation by an invertible matrix, as an endomorphism of `M_2(K)`. -/
noncomputable def conjEnd : GL (Fin 2) K →* Module.End K (Matrix (Fin 2) (Fin 2) K) where
  toFun A := LinearMap.mulLeft K (A : Matrix (Fin 2) (Fin 2) K) ∘ₗ
    LinearMap.mulRight K ((A⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
  map_one' := by ext; simp
  map_mul' A B := by
    refine LinearMap.ext fun X => ?_
    simp [Matrix.mul_assoc]

theorem conjEnd_apply (A : GL (Fin 2) K) (X : Matrix (Fin 2) (Fin 2) K) :
    conjEnd A X =
      (A : Matrix (Fin 2) (Fin 2) K) * X * ((A⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
  simp [conjEnd, Matrix.mul_assoc]

/-- The conjugation unit. -/
noncomputable def conjHom : GL (Fin 2) K →* (Module.End K (Matrix (Fin 2) (Fin 2) K))ˣ :=
  conjEnd.toHomUnits

theorem conjHom_apply (A : GL (Fin 2) K) (X : Matrix (Fin 2) (Fin 2) K) :
    ((conjHom A : (Module.End K (Matrix (Fin 2) (Fin 2) K))ˣ) : Module.End K _) X =
      (A : Matrix (Fin 2) (Fin 2) K) * X * ((A⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
  simp [conjHom, conjEnd_apply]

theorem conjHom_eq_one_iff (A : GL (Fin 2) K) :
    conjHom A = 1 ↔ ∀ X : Matrix (Fin 2) (Fin 2) K, (A : Matrix (Fin 2) (Fin 2) K) * X = X * A := by
  constructor
  · intro h X
    have := LinearMap.congr_fun (congrArg (fun u : (Module.End K (Matrix (Fin 2) (Fin 2) K))ˣ =>
      (u : Module.End K _)) h) X
    rw [conjHom_apply] at this
    simp only [Units.val_one, Module.End.one_apply] at this
    calc (A : Matrix (Fin 2) (Fin 2) K) * X
        = (A * X * ((A⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) * A := by
          rw [Matrix.mul_assoc _ _ (A : Matrix (Fin 2) (Fin 2) K), Units.inv_mul, Matrix.mul_one]
      _ = X * A := by rw [this]
  · intro h
    apply Units.ext
    refine LinearMap.ext fun X => ?_
    rw [conjHom_apply, h X, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rfl

/-- The adjoint representation of `PSL_2(K)` on `M_2(K)`. -/
noncomputable def adj : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K →*
    (Module.End K (Matrix (Fin 2) (Fin 2) K))ˣ :=
  QuotientGroup.lift (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K))
    (conjHom.comp Matrix.SpecialLinearGroup.toGL) (by
      intro A hA
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, conjHom_eq_one_iff]
      obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
      intro X
      have : (Matrix.SpecialLinearGroup.toGL A : GL (Fin 2) K).val = scalar (Fin 2) r := hr.symm
      rw [this]
      exact (Matrix.scalar_commute r (fun _ => Commute.all _ _) X).eq)

theorem adj_mk (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    adj (QuotientGroup.mk A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) =
      conjHom (Matrix.SpecialLinearGroup.toGL A) := rfl

theorem adj_injective : Function.Injective (adj (K := K)) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with
  | _ A =>
    rw [adj_mk, conjHom_eq_one_iff] at hx
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    intro B
    have := hx (B : Matrix (Fin 2) (Fin 2) K)
    apply Subtype.ext
    exact this.symm


/-- The semilinear map `X ↦ G σ(X) G⁻¹`. -/
noncomputable def psi (G : GL (Fin 2) K) (σ : K ≃+* K) :
    Matrix (Fin 2) (Fin 2) K ≃+ Matrix (Fin 2) (Fin 2) K where
  toFun X := (G : Matrix (Fin 2) (Fin 2) K) * X.map σ
      * ((G⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
  invFun Y := (((G⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Y
      * (G : Matrix (Fin 2) (Fin 2) K)).map σ.symm
  left_inv X := by
    simp only
    have : ∀ Z : Matrix (Fin 2) (Fin 2) K, ((G⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
        ((G : Matrix (Fin 2) (Fin 2) K) * Z * ((G⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) *
          (G : Matrix (Fin 2) (Fin 2) K) = Z := by
      intro Z; simp [Matrix.mul_assoc]
    rw [this]; ext i j; simp
  right_inv Y := by
    simp only
    have : ∀ Z : Matrix (Fin 2) (Fin 2) K, (Z.map σ.symm).map σ = Z := by
      intro Z; ext i j; simp
    rw [this]
    simp [Matrix.mul_assoc]
  map_add' X Y := by
    simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul]

theorem psi_apply (G : GL (Fin 2) K) (σ : K ≃+* K) (X : Matrix (Fin 2) (Fin 2) K) :
    psi G σ X = (G : Matrix (Fin 2) (Fin 2) K) * X.map σ
        * ((G⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) :=
  by simp [psi]

theorem psi_smul (G : GL (Fin 2) K) (σ : K ≃+* K) (a : K) (X : Matrix (Fin 2) (Fin 2) K) :
    psi G σ (a • X) = σ a • psi G σ X := by
  rw [psi_apply, psi_apply]
  simp [Matrix.map_smul', Matrix.mul_smul, Matrix.smul_mul]

theorem conjHom_map (σ : K ≃+* K) (B : GL (Fin 2) K) (X : Matrix (Fin 2) (Fin 2) K) :
    ((conjHom (Matrix.GeneralLinearGroup.map σ.toRingHom B) :
      (Module.End K (Matrix (Fin 2) (Fin 2) K))ˣ) : Module.End K _) (X.map σ) =
      (((conjHom B : (Module.End K (Matrix (Fin 2) (Fin 2) K))ˣ) : Module.End K _) X).map σ := by
  rw [conjHom_apply, conjHom_apply, ← map_inv]
  have h : ∀ C : GL (Fin 2) K, ((Matrix.GeneralLinearGroup.map σ.toRingHom C : GL (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) = (C : Matrix (Fin 2) (Fin 2) K).map σ := fun _ => rfl
  rw [h, h]
  simp only [Matrix.map_mul]

theorem psi_eq (G : GL (Fin 2) K) (σ : K ≃+* K) (X : Matrix (Fin 2) (Fin 2) K) :
    psi G σ X = ((conjHom G : (Module.End K (Matrix (Fin 2) (Fin 2) K))ˣ) : Module.End K _)
      (X.map σ) := by
  rw [psi_apply, conjHom_apply]

/-- Every automorphism of `PSL_2(K)` acts semilinearly on `M_2(K)` for the adjoint action. -/
theorem exists_semilinear [Finite K] (α : MulAut (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K)) :
    ∃ σ : K ≃+* K, ∃ ψ : Matrix (Fin 2) (Fin 2) K ≃+ Matrix (Fin 2) (Fin 2) K,
      (∀ (a : K) v, ψ (a • v) = σ a • ψ v) ∧
      ∀ (s : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) (v : Matrix (Fin 2) (Fin 2) K),
        ((adj (α s) : (Module.End K (Matrix (Fin 2) (Fin 2) K))ˣ) : Module.End K _) (ψ v) =
          ψ (((adj s : (Module.End K (Matrix (Fin 2) (Fin 2) K))ˣ) : Module.End K _) v) := by
  obtain ⟨e, he⟩ := semilinearAction_surjective K α
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective e.left
  refine ⟨e.right, psi G e.right, psi_smul G _, ?_⟩
  have hα : α = pglAction K e.left * psl2FieldAut K e.right := by
    rw [← he]
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right e]
    rw [map_mul, semilinearAction_inl, semilinearAction_inr]
  intro s v
  induction s using QuotientGroup.induction_on with
  | _ X =>
    set σ := e.right
    set X' := Matrix.SpecialLinearGroup.map σ.toRingHom X with hX'
    have hdet : ((G : Matrix (Fin 2) (Fin 2) K) * (X' : Matrix (Fin 2) (Fin 2) K) *
        ((G⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).det = 1 := by
      rw [Matrix.det_units_conj, X'.2]
    let Y : Matrix.SpecialLinearGroup (Fin 2) K := ⟨_, hdet⟩
    have hGY : (G : Matrix (Fin 2) (Fin 2) K) * (X' : Matrix (Fin 2) (Fin 2) K) =
        (Y : Matrix (Fin 2) (Fin 2) K) * G := by
      show _ = G * X' * ((G⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * G
      simp [Matrix.mul_assoc]
    have h1 : α (QuotientGroup.mk X) = QuotientGroup.mk Y := by
      rw [hα, MulAut.mul_apply, psl2FieldAut_mk, ← hG]
      exact pglAction_mk_mk G X' Y hGY
    have h2 : Matrix.SpecialLinearGroup.toGL Y = G * Matrix.GeneralLinearGroup.map σ.toRingHom
        (Matrix.SpecialLinearGroup.toGL X) * G⁻¹ := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul]
      rfl
    rw [h1, adj_mk, adj_mk, h2, map_mul, map_mul, psi_eq, psi_eq]
    simp only [Units.val_mul, Module.End.mul_apply]
    have hc : ∀ w,
        ((conjHom G⁻¹ : (Module.End K (Matrix (Fin 2) (Fin 2) K))ˣ) :
          Module.End K (Matrix (Fin 2) (Fin 2) K))
        (((conjHom G : (Module.End K (Matrix (Fin 2) (Fin 2) K))ˣ) :
          Module.End K (Matrix (Fin 2) (Fin 2) K)) w) = w := by
      intro w
      rw [← Module.End.mul_apply, ← Units.val_mul, ← map_mul, inv_mul_cancel]
      simp
    rw [hc, conjHom_map]

/-- The linear model of `PSL_2(K)`: the adjoint action on `M_2(K) ≅ K^4`. -/
theorem nonempty_linearModel [Finite K] :
    Nonempty (LieC.LinearModel (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) 4 K) := by
  let c : Matrix (Fin 2) (Fin 2) K ≃ₗ[K] (Fin 4 → K) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_matrix])
  exact nonempty_linearModel_of_semilinear c adj adj_injective ⊤ (by simp)
    (fun α _ => exists_semilinear α)

section Cardinality

variable (L : Type) [Field L] [Finite L]

theorem card_psl2_le : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) L)
    ≤ Nat.card L ^ 3 := by
  have h := CFSG.SignalizerFunctorTheorem.NearModels.PSLTwo.card_pgl2_eq_mul L
  rw [CFSG.GorensteinWalter.pgl2_card_formula] at h
  have hpos : 0 < Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) L)) := Nat.card_pos
  have : Nat.card L * (Nat.card L ^ 2 - 1) ≤ Nat.card L ^ 3 := by
    calc _ ≤ Nat.card L * Nat.card L ^ 2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by ring
  have h2 : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) L) ≤
      Nat.card L * (Nat.card L ^ 2 - 1) := by
    rw [h]; exact Nat.le_mul_of_pos_right _ hpos
  omega

theorem card_pgl2_le : Nat.card (Matrix.ProjGenLinGroup (Fin 2) L) ≤ Nat.card L ^ 3 := by
  rw [CFSG.GorensteinWalter.pgl2_card_formula]
  calc _ ≤ Nat.card L * Nat.card L ^ 2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = _ := by ring

theorem card_psl2_ge : Nat.card L * (Nat.card L ^ 2 - 1) ≤
    2 * Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) L) := by
  have h := CFSG.SignalizerFunctorTheorem.NearModels.PSLTwo.card_pgl2_eq_mul L
  rw [CFSG.GorensteinWalter.pgl2_card_formula] at h
  have h2 := CFSG.SignalizerFunctorTheorem.NearModels.PSLTwo.card_center_sl2_le_two L
  rw [h, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

end Cardinality

section MinIndex

theorem card_lt_of_ne_top {G : Type*} [Group G] [Finite G] {H : Subgroup G} (h : H ≠ ⊤) :
    Nat.card H < Nat.card G := by
  rw [← Subgroup.card_top (G := G)]
  exact Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr h)

theorem card_perm_fin_le (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Nat.card H
    ≤ n.factorial := by
  calc Nat.card H ≤ Nat.card (Equiv.Perm (Fin n)) := Subgroup.card_le_card_group H
    _ = n.factorial := by simp [Nat.card_eq_fintype_card, Fintype.card_perm]

variable {F : Type} [Field F] [Finite F]

/-- Every proper subgroup of `PSL_2(F)`, `|F| ≥ 16`, has order at most `|F|²` (Dickson). -/
theorem card_le_sq (hF : 16 ≤ Nat.card F)
    (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) (hH : H ≠ ⊤) :
    Nat.card H ≤ Nat.card F ^ 2 := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨p, _hchar, f, hp, hcard⟩ := FiniteField.card' F
  haveI : Fact p.Prime := ⟨hp⟩
  have hq : Nat.card F = p ^ (f : ℕ) := by rwa [Nat.card_eq_fintype_card]
  have hf0 : (f : ℕ) ≠ 0 := f.ne_zero
  have hp2 : 2 ≤ p := hp.two_le
  have hD := (CFSG.Glauberman.Dickson.dickson_psl2_subgroups_and_maximal_subgroups hq).1 H
  set q := Nat.card F with hqdef
  have hqsq : q ^ 2 = p ^ (2 * (f : ℕ)) := by rw [hq, ← pow_mul, mul_comm]
  have hpow : ∀ n, n ≤ 2 * (f : ℕ) → p ^ n ≤ q ^ 2 := fun n hn => by
    rw [hqsq]; exact Nat.pow_le_pow_right hp.pos hn
  have hq1 : q + 1 ≤ q ^ 2 := by nlinarith
  have hz_le : ∀ z, (z ∣ (p ^ (f : ℕ) + 1) / Nat.gcd 2 (p ^ (f : ℕ) - 1) ∨
      z ∣ (p ^ (f : ℕ) - 1) / Nat.gcd 2 (p ^ (f : ℕ) - 1)) → z ≤ q + 1 := by
    intro z hz
    have hg : Nat.gcd 2 (p ^ (f : ℕ) - 1) ≤ 2 := Nat.gcd_le_left _ (by norm_num)
    have hgp : 0 < Nat.gcd 2 (p ^ (f : ℕ) - 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
    rw [← hq] at hz hg hgp
    rcases hz with hz | hz
    · exact (Nat.le_of_dvd (Nat.div_pos (by omega) hgp) hz).trans
        ((Nat.div_le_self _ _))
    · exact (Nat.le_of_dvd (Nat.div_pos (by omega) hgp) hz).trans
        ((Nat.div_le_self _ _).trans (by omega))
  rcases hD with ⟨m, hm, hc, -⟩ | ⟨z, hz, hcz, -⟩ | ⟨z, hz2, hz, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ |
    ⟨-, ⟨e⟩⟩ | ⟨m, t, hm1, hmf, ht1, ht2, E, C, hEn, hEel, hEc, hCc, hCcard, hdisj, hsup,
      hfaith, φ, hφ, ⟨e⟩⟩ | ⟨m, hmf, ⟨e⟩⟩ | ⟨m, hm2, ⟨e⟩⟩
  · rw [hc]; exact hpow m (by omega)
  · rw [hcz]; exact (hz_le z hz).trans hq1
  · haveI : NeZero z := ⟨by omega⟩
    have h1 : Nat.card H = 2 * z := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
    have h2 := hz_le z hz
    rw [h1]; nlinarith
  · have : Nat.card H ≤ 24 := by
      rw [Nat.card_congr e.toEquiv]
      exact (card_perm_fin_le 4 (alternatingGroup (Fin 4))).trans (by decide)
    nlinarith
  · have : Nat.card H ≤ 24 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
        Fintype.card_fin]
      decide
    nlinarith
  · have : Nat.card H ≤ 120 := by
      rw [Nat.card_congr e.toEquiv]
      exact (card_perm_fin_le 5 (alternatingGroup (Fin 5))).trans (by decide)
    nlinarith
  · have h1 : Nat.card H = p ^ m * t := by
      rw [Nat.card_congr e.toEquiv, SemidirectProduct.card, hEc, hCcard]
    have hpm : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
    have ht : t ≤ p ^ m :=
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hpm) ht1).trans (Nat.sub_le _ _)
    calc Nat.card H = p ^ m * t := h1
      _ ≤ p ^ m * p ^ m := Nat.mul_le_mul_left _ ht
      _ = p ^ (m + m) := (pow_add _ _ _).symm
      _ ≤ q ^ 2 := hpow _ (by omega)
  · have hm0 : m ≠ 0 := by
      rintro rfl
      exact hf0 (zero_dvd_iff.mp hmf)
    have hmc : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm0
    have h1 : Nat.card H =
        Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)) :=
      Nat.card_congr e.toEquiv
    have hmf' : m ≤ (f : ℕ) := Nat.le_of_dvd f.pos hmf
    rcases hmf'.eq_or_lt with h | h
    · exfalso
      have := Fintype.ofFinite (GaloisField p m)
      have hcard' : Fintype.card F = Fintype.card (GaloisField p m) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hmc, h]
        exact hq
      have ε := FiniteField.ringEquivOfCardEq hcard'
      have h2 : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
          Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)) :=
        Nat.card_congr (CFSG.GorensteinWalter.psl2RingEquiv ε).toEquiv
      have := card_lt_of_ne_top hH
      omega
    · obtain ⟨k, hk⟩ := hmf
      have hk2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · interval_cases k <;> simp at hk <;> omega
        · exact hk2
      have h2m : 2 * m ≤ (f : ℕ) := by nlinarith
      have h3 := card_psl2_le (GaloisField p m)
      rw [hmc, ← pow_mul] at h3
      rw [h1]
      exact h3.trans (hpow _ (by omega))
  · have hm0 : m ≠ 0 := by
      rintro rfl
      exact hf0 (by simpa using hm2)
    have hmc : Nat.card (GaloisField p m) = p ^ m := GaloisField.card p m hm0
    have h1 : Nat.card H = Nat.card (Matrix.ProjGenLinGroup (Fin 2) (GaloisField p m)) :=
      Nat.card_congr e.toEquiv
    have h2m : 2 * m ≤ (f : ℕ) := Nat.le_of_dvd f.pos hm2
    have h3 := card_pgl2_le (GaloisField p m)
    rw [hmc, ← pow_mul] at h3
    rw [h1]
    exact h3.trans (hpow _ (by omega))

/-- Every proper subgroup of `PSL_2(F)`, `|F| ≥ 16`, has index at least `|F| / 3`. -/
theorem le_index (hF : 16 ≤ Nat.card F)
    (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) (hH : H ≠ ⊤) :
    Nat.card F / 3 ≤ H.index := by
  have h1 := card_le_sq hF H hH
  have h2 := card_psl2_ge F
  have h3 : Nat.card H * H.index = Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Subgroup.card_mul_index H
  set q := Nat.card F
  by_contra hlt
  rw [not_le] at hlt
  have h4 : 3 * H.index + 3 ≤ q := by omega
  have h5 : q ^ 2 - 1 + 1 = q ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  have h6 : q * (q ^ 2 - 1) ≤ 2 * (q ^ 2 * H.index) := by
    calc q * (q ^ 2 - 1) ≤ 2 * Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := h2
      _ = 2 * (Nat.card H * H.index) := by rw [h3]
      _ ≤ 2 * (q ^ 2 * H.index) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
  have h7 : q ^ 2 - 1 ≤ 2 * (q * H.index) := by
    have : q * (q ^ 2 - 1) ≤ q * (2 * (q * H.index)) := by
      calc _ ≤ _ := h6
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  nlinarith

/-- `PSL_2(F)`, `|F| ≥ 4`, is simple and non-abelian. -/
theorem isSimple_not_commutative (hF : 4 ≤ Nat.card F) :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ∧
      ¬ IsMulCommutative (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
  have hs : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hF
  refine ⟨hs, fun hc => ?_⟩
  have hp := CFSG.GorensteinWalter.psl2_isPerfect_of_card_gt_three F (by omega)
  obtain ⟨a, ha⟩ := exists_ne (1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
  have hbot : commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) = ⊥ := by
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y _
    exact hc.is_comm.comm y x
  have hmem : a ∈ commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
    rw [hp.commutator_eq_top]; exact Subgroup.mem_top a
  rw [hbot, Subgroup.mem_bot] at hmem
  exact ha hmem

end MinIndex

/-- Automorphism groups are bounded by the factorial of the order. -/
theorem card_mulAut_le_factorial (X : Type*) [Group X] [Finite X] :
    Nat.card (MulAut X) ≤ (Nat.card X).factorial := by
  classical
  have := Fintype.ofFinite X
  calc Nat.card (MulAut X) ≤ Nat.card (Equiv.Perm X) :=
        Nat.card_le_card_of_injective (MulAut.toPerm X) (fun a b h => by
          ext x; exact congrArg (fun f => f x) h)
    _ = (Nat.card X).factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]

end NikolovSegal.MS.PSL2

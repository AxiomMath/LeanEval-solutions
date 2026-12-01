module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.KummerCoverPoints
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.CoverMultiplicativity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LevelTraceConstant

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# `χ` of the Kummer covers `t^D = ∏ uᵢ^{bᵢ}` and `s^c = ∏ uᵢ^{bᵢ}` of `X'` (CS-E Steps A + C)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology DirichletWeylBound.CharSum
  DirichletWeylBound.CharSum.Kummer.Cover DirichletWeylBound.CharSum.Assembly

namespace DirichletWeylBound.CharSum

theorem exists_chi_cover (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (β c : ℕ)
    [NeZero c] (hDk : ℓ ^ β * c ∣ p - 1) (b : Fin 5 → ℕ)
    (hb : ∀ ℓ' : ℕ, ℓ'.Prime → ℓ' ∣ ℓ ^ β * c → ¬ ∀ i, ℓ' ∣ b i) :
    ∃ χY χW : ℤ, χY = (ℓ ^ β : ℤ) * χW ∧
      (∀ {κ : Type} [Fintype κ] (cc a : κ → ℂ), (∀ x, a x ≠ 0) →
        (∀ n : ℕ, 1 ≤ n → (kummerCount p n (ℓ ^ β * c) b : ℂ) = ∑ x, cc x * a x ^ n) →
        ∑ x, cc x = χY) ∧
      (∀ {κ : Type} [Fintype κ] (cc a : κ → ℂ), (∀ x, a x ≠ 0) →
        (∀ n : ℕ, 1 ≤ n → (kummerCount p n c b : ℂ) = ∑ x, cc x * a x ^ n) →
        ∑ x, cc x = χW) := by
  classical
  set k := ZMod p with hk
  set A := arrangementRing k with hA
  set m := ℓ ^ β with hm
  set D := m * c with hD
  set U := unitProd k b with hU
  have : NeZero m := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have : NeZero D := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne c)⟩
  have hDk' : D ∣ Fintype.card k - 1 := by simpa [hk] using hDk
  have hcD : c ∣ Fintype.card k - 1 := (Dvd.intro_left m rfl).trans hDk'
  have hmD : m ∣ Fintype.card k - 1 := (Dvd.intro c rfl).trans hDk'
  have hDu : IsUnit (D : A) := isUnit_natCast_of_dvd (k := k) hDk'
  have hcu : IsUnit (c : A) := isUnit_natCast_of_dvd (k := k) hcD
  let Z : Scheme.{0} := Spec (.of (KRing D U))
  let W : Scheme.{0} := Spec (.of (KRing c U))
  let B : BigEtaleSite.{0} := BigEtaleSite.ofSet {Z, W}
  have : Algebra.FiniteType k (KRing D U) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : Algebra.FiniteType k (KRing c U) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : IsNoetherianRing (KRing D U) := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing (KRing c U) := Algebra.FiniteType.isNoetherianRing k _
  have hZB : B.Contains Z := BigEtaleSite.contains_ofSet {Z, W} (by simp)
  have hWB : B.Contains W := BigEtaleSite.contains_ofSet {Z, W} (by simp)
  let Zo : B.Scheme := ⟨Z, hZB⟩
  let Wo : B.Scheme := ⟨W, hWB⟩
  have : IsNoetherian Zo.1 := by change IsNoetherian (Spec (.of (KRing D U))); infer_instance
  have : IsNoetherian Wo.1 := by change IsNoetherian (Spec (.of (KRing c U))); infer_instance
  let fZ : Zo.1 ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k (KRing D U)))
  let fW : Wo.1 ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k (KRing c U)))
  have : LocallyOfFiniteType fZ := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have : LocallyOfFiniteType fW := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have : QuasiCompact fZ := inferInstanceAs (QuasiCompact (Spec.map _))
  have : QuasiCompact fW := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsSeparated fZ := inferInstanceAs (IsSeparated (Spec.map _))
  have : IsSeparated fW := inferInstanceAs (IsSeparated (Spec.map _))
  let jZ : CompactificationOf (Over.mk fZ) := Classical.choice IsCofiltered.nonempty
  let jW : CompactificationOf (Over.mk fW) := Classical.choice IsCofiltered.nonempty
  obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot (D := m) k hmD
  have hUp : ∀ ℓ' : ℕ, ℓ'.Prime → ℓ' ∣ D → ∀ v : FractionRing A,
      v ^ ℓ' ≠ algebraMap A _ (U : A) := fun ℓ' hℓ' hd v =>
    not_pow_unitProd k ℓ' hℓ' b (hb ℓ' hℓ' hd) v
  have hDm : m * c = D := rfl
  have hetale := etale_powSpec (U := U) hDm hDu hcu
  have : IsFinite (powSpec (U := U) hDm) := by
    rw [powSpec, IsFinite.SpecMap_iff]
    let := powAlgebra (U := U) hDm
    have := isScalarTower_pow (U := U) hDm
    have : Module.Finite (KRing c U) (KRing D U) := Module.Finite.of_restrictScalars_finite A _ _
    exact RingHom.finite_algebraMap.2 this
  let G := galoisCovering (U := U) hDm hξ hDk' hUp hDu hcu
  have : ConnectedSpace G.cover.left
    := by have := G.irreducibleSpace; exact IrreducibleSpace.connectedSpace _
  have : IsFinite G.cover.hom := inferInstanceAs (IsFinite (powSpec (U := U) hDm))
  have : IsDomain (KRing D U) := isDomain_kummer hDk' hUp
  have : IsReduced Zo.1 := by
    change IsReduced (Spec (.of (KRing D U))); infer_instance
  let e : Zo.1 ≅ G.cover.left := Iso.refl _
  have he : fZ = e.hom ≫ G.cover.hom ≫ fW := by
    change _ = 𝟙 _ ≫ powSpec (U := U) hDm ≫ _
    have h : CommRingCat.ofHom (algebraMap k (KRing D U)) =
        CommRingCat.ofHom (algebraMap k (KRing c U)) ≫
          CommRingCat.ofHom (powHom (U := U) hDm).toRingHom := by
      ext x
      change algebraMap k (KRing D U) x = powHom (U := U) hDm (algebraMap k (KRing c U) x)
      rw [IsScalarTower.algebraMap_apply k A (KRing c U), AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply]
    rw [Category.id_comp, powSpec, ← Spec.map_comp]
    exact congrArg Spec.map h
  have hcard : Fintype.card k = p ^ 1 := by simp [hk]
  let kbar := AlgebraicClosure k
  have hH : IsPGroup ℓ (Multiplicative (ZMod m)) := by
    refine IsPGroup.of_card (n := β) ?_
    simp [hm]
  have hmul := chi_mul_of_qGroupCover B ℓ kbar p 1 hcard Wo Zo fW jW fZ jZ G e he hH
    (fun n => powExact_etaleLevel_constantSystem B Wo ℓ n)
    (fun n => isPerfect_levelComplex_constantSystem B Wo ℓ fW jW kbar p 1 hcard hℓp n)
    (fun n => powExact_etaleLevel_constantSystem B Zo ℓ n)
    (fun n => isPerfect_levelComplex_constantSystem B Zo ℓ fZ jZ kbar p 1 hcard hℓp n)
    (fun n => hasFiniteLength_constantSheaf_residue B ℓ kbar Wo fW jW n)
  obtain ⟨ι⟩ := Padic.nonempty_ringHom_complex ℓ
  refine ⟨eulerChar B Zo ℓ fZ jZ kbar (LAdicSheaf.constantSystem B Zo ℓ),
    eulerChar B Wo ℓ fW jW kbar (LAdicSheaf.constantSystem B Wo ℓ), ?_, ?_, ?_⟩
  · rw [hmul]
    congr 1
    simp [hm]
  · intro κ _ cc a ha h
    have := chi_eq_totalMult_pointCount B Zo ℓ fZ jZ kbar p 1 hcard hℓp ι cc a ha (fun n hn => by
      rw [pointCountOfDegree_kummer D p b n]
      exact h n (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)))
    rw [this]; rfl
  · intro κ _ cc a ha h
    have := chi_eq_totalMult_pointCount B Wo ℓ fW jW kbar p 1 hcard hℓp ι cc a ha (fun n hn => by
      rw [pointCountOfDegree_kummer c p b n]
      exact h n (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)))
    rw [this]; rfl

end DirichletWeylBound.CharSum

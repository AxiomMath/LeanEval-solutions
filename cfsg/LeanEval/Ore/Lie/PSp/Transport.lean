module

public import CFSG.Open.StatedDefs

/-!
# Transport of `PSp_{2n}(K)` along a field isomorphism
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

/-- The group isomorphism `GL ι K ≃* GL ι K'` induced by a field isomorphism. -/
@[expose] def glEquivOfRingEquiv {ι : Type} [Fintype ι] [DecidableEq ι] {K K' : Type} [Field K] [Field K']
    (e : K ≃+* K') : GL ι K ≃* GL ι K' :=
  Units.mapEquiv (e.mapMatrix : Matrix ι ι K ≃+* Matrix ι ι K').toMulEquiv

theorem glEquivOfRingEquiv_val {ι : Type} [Fintype ι] [DecidableEq ι] {K K' : Type} [Field K]
    [Field K'] (e : K ≃+* K') (A : GL ι K) :
    ((glEquivOfRingEquiv e A : GL ι K') : Matrix ι ι K') = (A : Matrix ι ι K).map e := rfl

theorem glEquivOfRingEquiv_scalar {ι : Type} [Fintype ι] [DecidableEq ι] {K K' : Type} [Field K]
    [Field K'] (e : K ≃+* K') (u : Kˣ) :
    glEquivOfRingEquiv e (Matrix.GeneralLinearGroup.scalar ι u) =
      Matrix.GeneralLinearGroup.scalar ι (Units.map (e : K →* K') u) := by
  ext i j
  simp [glEquivOfRingEquiv_val, Matrix.GeneralLinearGroup.scalar, Matrix.map_apply,
    Matrix.diagonal_apply]
  split_ifs <;> simp

theorem map_statedScalars {ι : Type} [Fintype ι] [DecidableEq ι] {K K' : Type} [Field K]
    [Field K'] (e : K ≃+* K') :
    (StatedScalars ι K).map (glEquivOfRingEquiv e).toMonoidHom = StatedScalars ι K' := by
  unfold StatedScalars
  ext B
  simp only [Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨Units.map (e : K →* K') u, (glEquivOfRingEquiv_scalar e u).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨_, ⟨Units.map (e.symm : K' →* K) u, rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom]
    rw [glEquivOfRingEquiv_scalar]
    congr 1
    ext; simp

theorem gram_map {n : ℕ} {K K' : Type} [Field K] [Field K'] (e : K ≃+* K')
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    (A.map e)ᵀ * (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K') *
        A.map e = Matrix.fromBlocks 0 1 (-1) 0 ↔
      Aᵀ * (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) * A =
        Matrix.fromBlocks 0 1 (-1) 0 := by
  have hJ : (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K').map
      e.symm = Matrix.fromBlocks 0 1 (-1) 0 := by
    simp [Matrix.fromBlocks_map, Matrix.map_neg, Matrix.map_one]
  have hJ' : (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).map e =
      Matrix.fromBlocks 0 1 (-1) 0 := by
    simp [Matrix.fromBlocks_map, Matrix.map_neg, Matrix.map_one]
  have key : (A.map e)ᵀ * (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K') *
        A.map e = (Aᵀ * Matrix.fromBlocks 0 1 (-1) 0 * A).map e := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hJ']
  rw [key, ← hJ']
  exact ⟨fun h => Matrix.map_injective e.injective h, fun h => by rw [h]⟩

theorem map_statedSp {n : ℕ} {K K' : Type} [Field K] [Field K'] (e : K ≃+* K') :
    (StatedSp n K).map (glEquivOfRingEquiv e).toMonoidHom = StatedSp n K' := by
  unfold StatedSp
  rw [MonoidHom.map_closure]
  congr 1
  ext B
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact (gram_map e _).2 hA
  · intro hB
    refine ⟨(glEquivOfRingEquiv e).symm B, ?_, by simp⟩
    have h : (((glEquivOfRingEquiv e).symm B : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
        ((B : GL (Fin n ⊕ Fin n) K') : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K').map e.symm := by
      have := glEquivOfRingEquiv_val e ((glEquivOfRingEquiv e).symm B)
      rw [MulEquiv.apply_symm_apply] at this
      rw [this]
      ext i j; simp
    show _ = _
    rw [h]
    exact (gram_map e.symm _).2 hB

/-- Quotients by corresponding subgroups correspond. -/
def quotEquivOfMap {G G' : Type} [Group G] [Group G'] (f : G ≃* G') (H S : Subgroup G)
    (H' S' : Subgroup G') (hH : H.map f.toMonoidHom = H') (hS : S.map f.toMonoidHom = S')
    [(S.subgroupOf H).Normal] [(S'.subgroupOf H').Normal] :
    (H ⧸ S.subgroupOf H) ≃* (H' ⧸ S'.subgroupOf H') := by
  subst hH hS
  refine QuotientGroup.congr (S.subgroupOf H) (S.map f.toMonoidHom |>.subgroupOf
    (H.map f.toMonoidHom)) (f.subgroupMap H) ?_
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Subgroup.mem_subgroupOf] at hy ⊢
    exact ⟨y, hy, rfl⟩
  · intro hx
    rw [Subgroup.mem_subgroupOf] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    obtain ⟨z, hz, hzx⟩ := x.2
    have hzy : z = y := f.injective (hzx.trans hyx.symm)
    subst hzy
    exact ⟨⟨z, hz⟩, by rw [Subgroup.mem_subgroupOf]; exact hy, Subtype.ext hyx⟩

/-- `PSp_{2n}(K) ≃ PSp_{2n}(K')` for isomorphic fields. -/
@[expose] def statedProjSpEquiv {n : ℕ} {K K' : Type} [Field K] [Field K'] (e : K ≃+* K') :
    StatedProj (StatedSp n K) ≃* StatedProj (StatedSp n K') :=
  quotEquivOfMap (glEquivOfRingEquiv e) _ _ _ _ (map_statedSp e) (map_statedScalars e)

theorem isSimpleGroup_statedProjSp_congr {n : ℕ} {K K' : Type} [Field K] [Field K']
    (e : K ≃+* K') :
    IsSimpleGroup (StatedProj (StatedSp n K)) ↔ IsSimpleGroup (StatedProj (StatedSp n K')) :=
  MulEquiv.isSimpleGroup_congr (statedProjSpEquiv e)

theorem commutatorSet_statedProjSp_congr {n : ℕ} {K K' : Type} [Field K] [Field K']
    (e : K ≃+* K') :
    commutatorSet (StatedProj (StatedSp n K)) = Set.univ ↔
      commutatorSet (StatedProj (StatedSp n K')) = Set.univ := by
  have key : ∀ {G G' : Type} [Group G] [Group G'] (φ : G ≃* G'),
      commutatorSet G = Set.univ → commutatorSet G' = Set.univ := by
    intro G G' _ _ φ h
    refine Set.eq_univ_of_forall fun y => ?_
    have : φ.symm y ∈ commutatorSet G := h ▸ Set.mem_univ _
    obtain ⟨a, b, hab⟩ := this
    exact ⟨φ a, φ b, by rw [← map_commutatorElement, hab, MulEquiv.apply_symm_apply]⟩
  exact ⟨key (statedProjSpEquiv e), key (statedProjSpEquiv e).symm⟩

theorem nonempty_ringEquiv_zmod_two (K : Type) [Field K] [Finite K] (hK : Nat.card K = 2) :
    Nonempty (K ≃+* ZMod 2) := by
  haveI := Fintype.ofFinite K
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨(ZMod.ringEquivOfPrime K Nat.prime_two (by rw [← Nat.card_eq_fintype_card]; exact hK)).symm⟩

theorem isSimpleGroup_statedProjSp_iff_zmod_two {n : ℕ} (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = 2) :
    IsSimpleGroup (StatedProj (StatedSp n K)) ↔ IsSimpleGroup (StatedProj (StatedSp n (ZMod 2))) :=
  have ⟨e⟩ := nonempty_ringEquiv_zmod_two K hK
  isSimpleGroup_statedProjSp_congr e

theorem commutatorSet_statedProjSp_iff_zmod_two {n : ℕ} (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = 2) :
    commutatorSet (StatedProj (StatedSp n K)) = Set.univ ↔
      commutatorSet (StatedProj (StatedSp n (ZMod 2))) = Set.univ :=
  have ⟨e⟩ := nonempty_ringEquiv_zmod_two K hK
  commutatorSet_statedProjSp_congr e

/-- Membership in `StatedSp n K` is the symplectic condition `AᵀJA = J`. -/
theorem mem_statedSp_iff {n : ℕ} {K : Type} [Field K] (A : GL (Fin n ⊕ Fin n) K) :
    A ∈ StatedSp n K ↔
      (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ *
          (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *
          (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = Matrix.fromBlocks 0 1 (-1) 0 := by
  set J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := Matrix.fromBlocks 0 1 (-1) 0
  let S : Subgroup (GL (Fin n ⊕ Fin n) K) :=
    { carrier := {A | A.1ᵀ * J * A.1 = J}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Units.val_mul, Matrix.transpose_mul] at ha hb ⊢
        calc _ = b.1ᵀ * (a.1ᵀ * J * a.1) * b.1 := by simp only [Matrix.mul_assoc]
          _ = J := by rw [ha, hb]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have h1 : (a⁻¹).1ᵀ * a.1ᵀ = 1 := by
          rw [← Matrix.transpose_mul]; simp
        have h2 : a.1 * (a⁻¹).1 = 1 := by simp
        calc (a⁻¹).1ᵀ * J * (a⁻¹).1 = (a⁻¹).1ᵀ * (a.1ᵀ * J * a.1) * (a⁻¹).1 := by rw [ha]
          _ = ((a⁻¹).1ᵀ * a.1ᵀ) * J * (a.1 * (a⁻¹).1) := by simp only [Matrix.mul_assoc]
          _ = J := by rw [h1, h2]; simp }
  have : StatedSp n K = S := by
    unfold StatedSp
    exact le_antisymm ((Subgroup.closure_le S).2 fun _ h => h) Subgroup.subset_closure
  rw [this]; rfl

end CFSG.LeanEval.Ore

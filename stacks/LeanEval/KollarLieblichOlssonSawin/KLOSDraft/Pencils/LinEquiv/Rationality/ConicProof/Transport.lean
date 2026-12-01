module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.Descent

set_option maxSynthPendingDepth 3

/-!
# Conic proof: from `Frac (k' ⊗ F) ≅ k'(X)` to a Galois action on `k'(X)`, and the conic for `F`
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace KLOS.Conic

variable {k F k' : Type*} [Field k] [Field F] [Algebra k F] [Field k'] [Algebra k k']
  [IsDomain (k' ⊗[k] F)]

/-- The embedding `F → k' ⊗ F → Frac (k' ⊗ F) ≅ k'(X)`, `a ↦ e (1 ⊗ a)`. -/
def embed (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') (a : F) : RatFunc k' :=
  e (algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) (1 ⊗ₜ[k] a))

lemma embed_injective (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') :
    Function.Injective (embed e) := by
  intro a b h
  have h1 := e.injective h
  have h2 := IsFractionRing.injective (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) h1
  exact Algebra.TensorProduct.includeRight_injective
    (R := k) (A := k') (B := F) (algebraMap k k').injective h2

lemma embed_add (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') (a b : F) :
    embed e (a + b) = embed e a + embed e b := by
  simp [embed, TensorProduct.tmul_add]

lemma embed_mul (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') (a b : F) :
    embed e (a * b) = embed e a * embed e b := by
  have : (1 : k') ⊗ₜ[k] (a * b) = ((1 : k') ⊗ₜ[k] a) * ((1 : k') ⊗ₜ[k] b) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  unfold embed
  rw [this, map_mul, map_mul]

lemma embed_algebraMap (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') (c : k) :
    embed e (algebraMap k F c) = RatFunc.C (algebraMap k k' c) := by
  have : (1 : k') ⊗ₜ[k] (algebraMap k F c) = algebraMap k' (k' ⊗[k] F) (algebraMap k k' c) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have h2 : algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) (algebraMap k' (k' ⊗[k] F) (algebraMap k k' c))
      = algebraMap k' (FractionRing (k' ⊗[k] F)) (algebraMap k k' c) := (IsScalarTower.algebraMap_apply _ _ _ _).symm
  unfold embed
  rw [this, h2, AlgEquiv.commutes, RatFunc.algebraMap_eq_C]

lemma embed_one (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') : embed e 1 = 1 := by
  simp [embed, ← Algebra.TensorProduct.one_def]

lemma embed_zero (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') : embed e 0 = 0 := by
  simp [embed]

/-- `embed` as a `k`-algebra homomorphism. -/
def embedAlg (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') : F →ₐ[k] RatFunc k' where
  toFun := embed e
  map_one' := embed_one e
  map_mul' := embed_mul e
  map_zero' := embed_zero e
  map_add' := embed_add e
  commutes' := fun c => by
    rw [GalAct.algebraMap_eq_C]; exact embed_algebraMap e c

/-- If `f ∈ F` is not in `k`, then `embed e f` is not a constant of `k'(X)`.  (Apply a `k`-linear
retraction `k' → k` of `k → k'` to the first tensor factor: `1 ⊗ f = c ⊗ 1` would force `f ∈ k`.) -/
lemma embed_nonconst (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') {f : F}
    (hf : f ∉ Set.range (algebraMap k F)) : ∀ c : k', embed e f ≠ RatFunc.C c := by
  intro c hc
  have h1 : algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) (1 ⊗ₜ[k] f) =
      algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) (algebraMap k' (k' ⊗[k] F) c) := by
    apply e.injective
    rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes, RatFunc.algebraMap_eq_C]
    exact hc
  have h2 := IsFractionRing.injective (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) h1
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h2
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k k')
    (LinearMap.ker_eq_bot.mpr (algebraMap k k').injective)
  have hr' : ∀ x : k, r (algebraMap k k' x) = x := fun x => by
    simpa using LinearMap.congr_fun hr x
  have h3 := congrArg (fun t => (TensorProduct.lid k F) (TensorProduct.map r LinearMap.id t)) h2
  apply hf
  refine ⟨r c, ?_⟩
  have h4 : r 1 = 1 := by simpa using hr' 1
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, h4, one_smul] at h3
  simpa [Algebra.algebraMap_eq_smul_one] using h3.symm

/-- `g ⊗ id` on `k' ⊗ F`. -/
def tensorGal (g : k' ≃ₐ[k] k') : (k' ⊗[k] F) ≃+* (k' ⊗[k] F) :=
  (Algebra.TensorProduct.congr g (AlgEquiv.refl : F ≃ₐ[k] F)).toRingEquiv

lemma tensorGal_tmul (g : k' ≃ₐ[k] k') (c : k') (a : F) :
    tensorGal g (c ⊗ₜ[k] a) = g c ⊗ₜ[k] a := by
  simp [tensorGal, Algebra.TensorProduct.congr_apply]

lemma tensorGal_mul (g h : k' ≃ₐ[k] k') (r : k' ⊗[k] F) :
    tensorGal (g * h) r = tensorGal g (tensorGal h r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => simp [tensorGal_tmul]
  | add x y hx hy => simp [hx, hy]

lemma tensorGal_one (r : k' ⊗[k] F) : tensorGal (F := F) (1 : k' ≃ₐ[k] k') r = r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => simp [tensorGal_tmul]
  | add x y hx hy => simp [hx, hy]

/-- `g ⊗ id` extended to the fraction field. -/
def fracGal (g : k' ≃ₐ[k] k') : FractionRing (k' ⊗[k] F) ≃+* FractionRing (k' ⊗[k] F) :=
  IsFractionRing.ringEquivOfRingEquiv (tensorGal (F := F) g)

lemma fracGal_algebraMap (g : k' ≃ₐ[k] k') (r : k' ⊗[k] F) :
    fracGal g (algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) r) =
      algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) (tensorGal g r) :=
  by unfold fracGal; exact IsLocalization.ringEquivOfRingEquiv_eq (S := FractionRing (k' ⊗[k] F)) (Q := FractionRing (k' ⊗[k] F)) _ _

lemma fracGal_mul (g h : k' ≃ₐ[k] k') (x : FractionRing (k' ⊗[k] F)) :
    fracGal (g * h) x = fracGal g (fracGal h x) := by
  have := IsLocalization.ringHom_ext (S := FractionRing (k' ⊗[k] F)) (nonZeroDivisors (k' ⊗[k] F))
    (j := (fracGal (k := k) (F := F) (g * h)).toRingHom)
    (k := (fracGal (k := k) (F := F) g).toRingHom.comp (fracGal h).toRingHom)
    (RingHom.ext fun r => by
      simp [fracGal_algebraMap, tensorGal_mul])
  exact DFunLike.congr_fun this x

lemma fracGal_one (x : FractionRing (k' ⊗[k] F)) : fracGal (F := F) (1 : k' ≃ₐ[k] k') x = x := by
  have := IsLocalization.ringHom_ext (S := FractionRing (k' ⊗[k] F)) (nonZeroDivisors (k' ⊗[k] F))
    (j := (fracGal (k := k) (F := F) 1).toRingHom) (k := RingHom.id _)
    (RingHom.ext fun r => by
      simp [fracGal_algebraMap, tensorGal_one])
  exact DFunLike.congr_fun this x

/-- **T1.**  `Gal(k'/k)` acts on `Frac (k' ⊗ F)` through the first factor; transporting by `e` gives
`A : GalAct k k'` fixing `embed e a` for all `a ∈ F`.  (Construction: `g ⊗ id` on the domain
`k' ⊗ F`, extended to the fraction field by `IsFractionRing.lift`/`FractionRing.mapRingEquiv`;
`τ_g (C c) = C (g c)` because `e` is `k'`-linear.) -/
lemma exists_galAct [FiniteDimensional k k'] [IsGalois k k']
    (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') :
    ∃ A : GalAct k k', ∀ a : F, embed e a ∈ A.fixed := by
  let τ : (k' ≃ₐ[k] k') →* (RatFunc k' ≃+* RatFunc k') :=
    { toFun := fun g => (e.toRingEquiv.symm.trans (fracGal (k := k) (F := F) g)).trans e.toRingEquiv
      map_one' := by
        refine RingEquiv.ext fun x => ?_
        simp [fracGal_one]
      map_mul' := fun g h => by
        refine RingEquiv.ext fun x => ?_
        simp [fracGal_mul] }
  have hτ : ∀ g x, τ g x = e (fracGal (k := k) (F := F) g (e.symm x)) := fun g x => rfl
  have hC : ∀ c : k', RatFunc.C c = e (algebraMap k' (FractionRing (k' ⊗[k] F)) c) := fun c => by
    rw [AlgEquiv.commutes]; rfl
  have hc : ∀ c : k', algebraMap k' (FractionRing (k' ⊗[k] F)) c =
      algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) (c ⊗ₜ[k] 1) := fun c => by
    rw [IsScalarTower.algebraMap_apply k' (k' ⊗[k] F) (FractionRing (k' ⊗[k] F))]
    rfl
  refine ⟨⟨τ, fun g c => ?_⟩, fun a g => ?_⟩
  · rw [hτ, hC, hC, AlgEquiv.symm_apply_apply, hc, hc, fracGal_algebraMap, tensorGal_tmul]
  · rw [hτ]
    unfold embed
    rw [AlgEquiv.symm_apply_apply, fracGal_algebraMap, tensorGal_tmul, map_one]

/-- Generation: `k'(X) = Frac (k' ⊗ F)` is generated by `k'` and the image of `F`. -/
lemma adjoin_embed_eq_top (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') :
    IntermediateField.adjoin
      (IntermediateField.adjoin k (Set.range (embed e)) : IntermediateField k (RatFunc k'))
      (Set.range (RatFunc.C : k' → RatFunc k')) = ⊤ := by
  set M : IntermediateField k (RatFunc k') := IntermediateField.adjoin k (Set.range (embed e))
  set L := IntermediateField.adjoin M (Set.range (RatFunc.C : k' → RatFunc k')) with hL
  have hC : ∀ c : k', RatFunc.C c ∈ L := fun c =>
    IntermediateField.subset_adjoin M _ ⟨c, rfl⟩
  have hE : ∀ a : F, embed e a ∈ L := fun a =>
    L.algebraMap_mem (⟨embed e a, IntermediateField.subset_adjoin k _ ⟨a, rfl⟩⟩ : M)
  have hT : ∀ t : k' ⊗[k] F,
      e (algebraMap (k' ⊗[k] F) (FractionRing (k' ⊗[k] F)) t) ∈ L := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa [map_add] using L.add_mem hx hy
    | tmul c a =>
      have : c ⊗ₜ[k] a = (algebraMap k' (k' ⊗[k] F) c) * ((1 : k') ⊗ₜ[k] a) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul]
        simp
      rw [this, map_mul, map_mul]
      refine L.mul_mem ?_ (hE a)
      rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes, RatFunc.algebraMap_eq_C]
      exact hC c
  rw [eq_top_iff]
  intro z _
  obtain ⟨w, rfl⟩ := e.surjective z
  obtain ⟨t, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := k' ⊗[k] F) w
  rw [map_div₀]
  exact L.div_mem (hT t) (hT s)

/-- **T2.**  If `A` fixes `embed e a` for all `a`, then the image of `F` is exactly the fixed field
(`⊆` by hypothesis; `⊇` from `adjoin_embed_eq_top` and `GalAct.eq_fixed_of_adjoin_eq_top`). -/
lemma range_embed_eq_fixed [FiniteDimensional k k'] [IsGalois k k']
    (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k') (A : GalAct k k')
    (hA : ∀ a : F, embed e a ∈ A.fixed) :
    IntermediateField.adjoin k (Set.range (embed e)) = A.fixed :=
  A.eq_fixed_of_adjoin_eq_top _
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hA)) (adjoin_embed_eq_top e)

/-- **T3 (transport).**  `F` with `Frac (k' ⊗ F) ≅ k'(X)` (and a nonconstant element) is a conic. -/
theorem conic_of_rational [CharZero k] [FiniteDimensional k k'] [IsGalois k k']
    (e : FractionRing (k' ⊗[k] F) ≃ₐ[k'] RatFunc k')
    (hnc : ∃ f : F, ∀ c : k', embed e f ≠ RatFunc.C c) :
    ∃ (a b : k) (x y : F), a ≠ 0 ∧ b ≠ 0 ∧ Transcendental k x ∧
      algebraMap k F a * x ^ 2 + algebraMap k F b * y ^ 2 = 1 ∧
      IntermediateField.adjoin k {x, y} = ⊤ := by
  obtain ⟨A, hA⟩ := exists_galAct (k := k) (F := F) e
  obtain ⟨f, hf⟩ := hnc
  obtain ⟨a, b, x, y, ha, hb, ht, hrel, hgen⟩ := conic_of_galAct A ⟨embed e f, hA f, hf⟩
  set φ : F →ₐ[k] RatFunc k' := embedAlg e with hφ
  have hφinj : Function.Injective φ := embed_injective e
  have hmem : ∀ z : A.fixed, ∃ u : F, φ u = (z : RatFunc k') := fun z => by
    have h1 : (z : RatFunc k') ∈ IntermediateField.adjoin k (Set.range (embed e)) := by
      rw [range_embed_eq_fixed e A hA]; exact z.2
    have h2 : IntermediateField.adjoin k (Set.range (embed e)) ≤ φ.fieldRange :=
      IntermediateField.adjoin_le_iff.2 (fun _ ⟨u, hu⟩ => ⟨u, hu⟩)
    exact h2 h1
  obtain ⟨x', hx'⟩ := hmem x
  obtain ⟨y', hy'⟩ := hmem y
  refine ⟨a, b, x', y', ha, hb, ?_, ?_, ?_⟩
  · have h1 : Transcendental k (x : RatFunc k') := by
      intro h
      exact ht ((isAlgebraic_algHom_iff A.fixed.val Subtype.val_injective).1 h)
    rw [← hx'] at h1
    exact fun h => h1 ((isAlgebraic_algHom_iff φ hφinj).2 h)
  · apply hφinj
    have := congrArg (fun z : A.fixed => (z : RatFunc k')) hrel
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_pow,
      IntermediateField.coe_one] at this
    rw [← hx', ← hy'] at this
    simpa using this
  · refine eq_top_iff.2 fun u _ => ?_
    have h1 : (⟨φ u, by
        have : φ u = embed e u := rfl
        rw [this]; exact hA u⟩ : A.fixed) ∈ IntermediateField.adjoin k {x, y} := by
      rw [hgen]; trivial
    have h2 : φ u ∈ (IntermediateField.adjoin k {x, y}).map A.fixed.val := ⟨_, h1, rfl⟩
    rw [IntermediateField.adjoin_map] at h2
    have h3 : (A.fixed.val '' {x, y} : Set (RatFunc k')) = φ '' {x', y'} := by
      simp [Set.image_pair, hx', hy']
    rw [h3, ← IntermediateField.adjoin_map] at h2
    obtain ⟨v, hv, hvu⟩ := h2
    rwa [← hφinj hvu]

end KLOS.Conic

end

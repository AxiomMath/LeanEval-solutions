module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.KummerCover
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.KummerUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.KummerPointSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.ChiPointCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Point counts `pointCountOfDegree` of the Kummer covers `t ^ D = ∏ uᵢ^{bᵢ}` of `X'`

(notes/CS-E3.md §2.2.)  `pointCountOfDegree_kummer`: for `D ≥ 1` and `b : Fin 5 → ℕ`, the number of
`𝔽_{p^n}`-points of `Spec (𝔽_p[r,w][1/Δ][t]/(t^D - ∏ uᵢ^{bᵢ}))` is `kummerCount p n D b`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial Stacks.EtaleCohomology DirichletWeylBound.CharSum

namespace DirichletWeylBound.CharSum.Kummer.Cover

variable (D : ℕ) [NeZero D] {A : Type} [CommRing A] (U : Aˣ)

section Points

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k A]

/-- The restriction of a `k`-algebra map `A[t]/(t^D - U) → K` to `A`. -/
def restrictA' (φ : KRing D U →ₐ[k] K) : A →ₐ[k] K :=
  φ.comp (IsScalarTower.toAlgHom k A (KRing D U))

omit [NeZero D] in
theorem eval₂_poly' (x : A →ₐ[k] K) (t : K) (ht : t ^ D = x U) :
    eval₂ (x : A →+* K) t (poly D U) = 0 := by
  rw [poly, eval₂_sub, eval₂_X_pow, eval₂_C, ht, sub_eq_zero]
  rfl

/-- The `k`-algebra map `A[t]/(t^D - U) → K` attached to a point `(x, t)` with `t^D = x(U)`. -/
def ofPoint' (x : A →ₐ[k] K) (t : K) (ht : t ^ D = x U) : KRing D U →ₐ[k] K where
  toRingHom := AdjoinRoot.lift (x : A →+* K) t (eval₂_poly' D U x t ht)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply k A (KRing D U)]
    change AdjoinRoot.lift (x : A →+* K) t _ (AdjoinRoot.of _ (algebraMap k A a)) = _
    rw [AdjoinRoot.lift_of]
    exact x.commutes a

/-- **Points of the Kummer cover with values in a `k`-algebra `K`**: `k`-algebra maps
`A[t]/(t^D - U) → K` are the pairs `(x, t)`, `x : A →ₐ[k] K`, `t^D = x(U)`. -/
def pointsEquiv' :
    (KRing D U →ₐ[k] K) ≃ {p : (A →ₐ[k] K) × K // p.2 ^ D = p.1 U} where
  toFun φ := ⟨(restrictA' D U φ, φ (AdjoinRoot.root (poly D U))), by
    change φ (AdjoinRoot.root (poly D U)) ^ D = φ (algebraMap A (KRing D U) U)
    rw [← map_pow, root_pow]⟩
  invFun p := ofPoint' D U p.1.1 p.1.2 p.2
  left_inv φ := by
    apply AlgHom.coe_ringHom_injective
    apply AdjoinRoot.ringHom_ext
    · ext a
      simp [ofPoint', restrictA', AdjoinRoot.algebraMap_eq]
    · simp [ofPoint']
  right_inv p := by
    apply Subtype.ext
    simp only [ofPoint', restrictA']
    refine Prod.ext (AlgHom.ext fun a => ?_) ?_
    · change AdjoinRoot.lift (p.1.1 : A →+* K) p.1.2 (eval₂_poly' D U p.1.1 p.1.2 p.2)
        (AdjoinRoot.of (poly D U) a) = _
      rw [AdjoinRoot.lift_of]
      rfl
    · change AdjoinRoot.lift (p.1.1 : A →+* K) p.1.2 (eval₂_poly' D U p.1.1 p.1.2 p.2)
        (AdjoinRoot.root (poly D U)) = _
      rw [AdjoinRoot.lift_root]

theorem natCard_algHom_eq_sum' [Finite K] [Fintype (A →ₐ[k] K)] :
    Nat.card (KRing D U →ₐ[k] K) = ∑ x : A →ₐ[k] K, Nat.card {t : K // t ^ D = x U} := by
  rw [Nat.card_congr (pointsEquiv' D U),
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (x : A →ₐ[k] K) (t : K) => t ^ D = x U),
    Nat.card_sigma]

end Points

section Count

open DirichletWeylBound.CharSum.Assembly

variable (p : ℕ) [Fact p.Prime]

/-- Counting the `K`-valued points of the Kummer cover `t^D = ∏ uᵢ^{bᵢ}` of `X'` over `𝔽_p`, for a
field `K` of `p ^ n` elements: `kummerCount p n D b`. -/
theorem natCard_algHom_unitProd (b : Fin 5 → ℕ) {n : ℕ} (_hn : n ≠ 0) {K : Type} [Field K]
    [Algebra (ZMod p) K] (hK : Nat.card K = p ^ n) :
    Nat.card (KRing D (unitProd (ZMod p) b) →ₐ[ZMod p] K) = kummerCount p n D b := by
  classical
  have : Finite K := Nat.finite_of_card_ne_zero
    (by rw [hK]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have : Finite (arrangementRing (ZMod p) →ₐ[ZMod p] K) :=
    Finite.of_equiv _ (arrangementAlgHomEquiv K).symm
  have : Finite (arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p n) :=
    Finite.of_equiv _ (arrangementAlgHomEquiv (GaloisField p n)).symm
  let := Fintype.ofFinite (arrangementRing (ZMod p) →ₐ[ZMod p] K)
  let σ : K ≃ₐ[ZMod p] GaloisField p n := GaloisField.algEquivGaloisField p n hK
  let := Fintype.ofFinite (arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p n)
  rw [natCard_algHom_eq_sum']
  have h1 : ∑ x : arrangementRing (ZMod p) →ₐ[ZMod p] K,
        Nat.card {t : K // t ^ D = x (unitProd (ZMod p) b : (arrangementRing (ZMod p))ˣ)} =
      ∑ y : arrangementRing (ZMod p) →ₐ[ZMod p] GaloisField p n,
        Nat.card {t : GaloisField p n // t ^ D = y (unitProd (ZMod p) b
          : (arrangementRing (ZMod p))ˣ)} := by
    refine Fintype.sum_equiv ((AlgEquiv.refl (R := ZMod p)
      (A₁ := arrangementRing (ZMod p))).arrowCongr σ) _ _ fun x => ?_
    refine Nat.card_congr (σ.toEquiv.subtypeEquiv fun t => ?_)
    change t ^ D = x _ ↔ σ t ^ D = σ (x _)
    rw [← map_pow]
    exact σ.injective.eq_iff.symm
  rw [h1, kummerCount]
  rw [Finset.sum_subtype (Finset.univ.filter fun x : GaloisField p n × GaloisField p n => arrDelta x
    ≠ 0)
    (p := fun x : GaloisField p n × GaloisField p n => arrDelta x ≠ 0) (by simp)]
  refine Fintype.sum_equiv (arrangementAlgHomEquiv (GaloisField p n)) _ _ fun y => ?_
  rw [eval_unitProd]

/-- **`pointCountOfDegree` of the Kummer cover** `Spec 𝔽_p[r,w][1/Δ][t]/(t^D - ∏ uᵢ^{bᵢ})`. -/
theorem pointCountOfDegree_kummer (b : Fin 5 → ℕ) (n : ℕ) [NeZero n] :
    pointCountOfDegree (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (KRing D (unitProd (ZMod p) b))))) n = kummerCount p n D b := by
  have : Fact (ringChar (ZMod p)).Prime := ⟨by rw [ZMod.ringChar_zmod_n]; exact Fact.out⟩
  unfold pointCountOfDegree pointCount
  rw [Nat.card_congr (fieldValuedPointsSpecEquiv (ZMod p) _ (KRing D (unitProd (ZMod p) b)))]
  refine natCard_algHom_unitProd D p b (NeZero.ne n) ?_
  rw [Nat.card_congr Equiv.ulift, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  simp

end Count

end DirichletWeylBound.CharSum.Kummer.Cover

module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.StarIdem
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.PieceIso
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.PairPiece
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Adjoint
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FormInv
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FixedPiece
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Schemes
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FixedPieceData
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.QuadTrace
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.QuadCount

/-!
# O2a, quadratic kind: invariants and pieces

For a quadratic form `Q` (polar form `b`) and `C = commCenter H`, `H ≤ isomQ Q`, we refine the
invariant `formInv b C` by the number `quadZeroCount Q C e` of "`C`-singular" vectors of the
self-adjoint tag-`1` pieces `eV` (`= |{x ∈ eV | Q (c x) = 0 ∀ c ∈ C}|`, the number of zeros of the
`F_e`-quadratic form `Q_F` with `Q = Tr ∘ Q_F`; it separates the two classes of such forms).

The piece classification lemmas (`exists_qpieceIso_pair`, `exists_qpieceIso_fixed`,
`quad_fixed_one_two_values`) are the quadratic analogues of `exists_pieceIso_pair`,
`exists_pieceIso_fixed`.

`BLUEPRINT-MSForms.md` §3, orbit count O2a (quadratic kind; tasks--).

## Main definitions and results

* `QPieceIso` : a `PieceIso` for the polar form that also preserves `Q`; `exists_isomQ_of_qpieces`
  glues such pieces into an element of `isomQ Q`.
* `quadZeroCount`, `quadOneCount`, `quadClassCount`, `quadTag`, `formInvQ` : the refined invariant.
* `quad_isStarStable` : the centre is stable under the polar adjoint.
* `quad_eq_zero_of_pair` : `Q` vanishes on the pieces of a hyperbolic pair (`e ≠ e*`);
  `exists_qpieceIso_pair` : such pairs are classified by their type.
* `exists_qpieceIso_fixed_tag2`, `exists_qpieceIso_fixed_tag1`, `exists_qpieceIso_fixed` :
  self-adjoint pieces with the same invariant are isometric (tag `2` uses characteristic `2` and
  `Tr ∘ h`; tag `1` uses `Q = Tr ∘ Q_F`, `Orbit2a/QuadTrace.lean`, and the counting lemmas of
  `Orbit2a/QuadCount.lean`).
* `quad_fixed_two_values`, `quad_fixed_class_two_values` : at most two values of the invariants for
  tag-`1` pieces of a given type.

References: Aschbacher (1984), Kleidman–Liebeck Ch. 4 (orthogonal decomposition along the isotypic
components of an adjoint-stable centre); Nikolov–Segal, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- A `PieceIso` for the polar form that also preserves `Q`. -/
structure QPieceIso (Q : QuadraticForm K (ι → K))
    (C₁ C₂ : Subalgebra K (Matrix ι ι K)) (ε₁ ε₂ : Matrix ι ι K)
    (g : (ι → K) →ₗ[K] (ι → K)) : Prop extends
    PieceIso (QuadraticMap.polarBilin Q) C₁ C₂ ε₁ ε₂ g where
  quad : ∀ u, Q (g u) = Q (ε₁ *ᵥ u)

/-- `Q` of an orthogonal sum is the sum of the `Q`'s. -/
theorem quad_sum_of_orth (Q : QuadraticForm K (ι → K)) {J : Type} [DecidableEq J]
    (s : Finset J) (v : J → ι → K)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → QuadraticMap.polar Q (v i) (v j) = 0) :
    Q (∑ i ∈ s, v i) = ∑ i ∈ s, Q (v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticMap.map_add Q,
      ih (fun i hi j hj hij => h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]
    have : QuadraticMap.polar Q (v a) (∑ i ∈ s, v i) = 0 := by
      rw [← QuadraticMap.polarBilin_apply_apply, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [QuadraticMap.polarBilin_apply_apply]
      exact h a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
          (fun e => ha (e ▸ hi))
    rw [this, add_zero]

/-- **Gluing, quadratic kind.** -/
theorem exists_isomQ_of_qpieces (Q : QuadraticForm K (ι → K))
    {C₁ C₂ : Subalgebra K (Matrix ι ι K)} (hC₂ : ∀ X ∈ C₂, ∀ Y ∈ C₂, X * Y = Y * X)
    {I : Type} [Fintype I] [DecidableEq I] (ε₁ ε₂ : I → Matrix ι ι K)
    (g : I → (ι → K) →ₗ[K] (ι → K))
    (h1 : ∀ i, ε₁ i ∈ C₁) (i1 : ∀ i, ε₁ i * ε₁ i = ε₁ i)
    (o1 : ∀ i j, i ≠ j → ε₁ i * ε₁ j = 0) (s1 : ∑ i, ε₁ i = 1)
    (a1 : ∀ i, IsAdj (QuadraticMap.polarBilin Q) (ε₁ i) (ε₁ i))
    (h2 : ∀ i, ε₂ i ∈ C₂) (i2 : ∀ i, ε₂ i * ε₂ i = ε₂ i)
    (o2 : ∀ i j, i ≠ j → ε₂ i * ε₂ j = 0) (s2 : ∑ i, ε₂ i = 1)
    (a2 : ∀ i, IsAdj (QuadraticMap.polarBilin Q) (ε₂ i) (ε₂ i))
    (hp : ∀ i, QPieceIso Q C₁ C₂ (ε₁ i) (ε₂ i) (g i)) :
    ∃ h ∈ isomQ Q, conjSet h (C₁ : Set (Matrix ι ι K)) = (C₂ : Set (Matrix ι ι K)) := by
  obtain ⟨h, -, hc, hform⟩ := exists_isom_of_pieces_aux hC₂ ε₁ ε₂ g h1 i1 o1 s1 a1 h2 i2 o2 s2 a2
    (fun i => (hp i).toPieceIso)
  refine ⟨h, fun u => ?_, hc⟩
  have hmv : ∀ (a b : Matrix ι ι K) w, a *ᵥ (b *ᵥ w) = (a * b) *ᵥ w := fun a b w =>
    Matrix.mulVec_mulVec w a b
  have hpolar : ∀ (ε : Matrix ι ι K) (hε : ε * ε = ε) (η : Matrix ι ι K),
      IsAdj (QuadraticMap.polarBilin Q) ε ε → ε * η = 0 → ∀ u,
      QuadraticMap.polar Q (ε *ᵥ u) (η *ᵥ u) = 0 := by
    intro ε hε η ha hεη u
    have := ha u (η *ᵥ u)
    simp only [QuadraticMap.polarBilin_apply_apply] at this
    rw [this, hmv, hεη]; simp
  rw [hform u, quad_sum_of_orth Q Finset.univ (fun i => g i u)]
  · calc ∑ i, Q (g i u) = ∑ i, Q (ε₁ i *ᵥ u) := Finset.sum_congr rfl fun i _ => (hp i).quad u
      _ = Q (∑ i, ε₁ i *ᵥ u) :=
        (quad_sum_of_orth Q Finset.univ (fun i => ε₁ i *ᵥ u) fun i _ j _ hij =>
          hpolar _ (i1 i) _ (a1 i) (o1 i j hij) u).symm
      _ = Q u := by rw [← Matrix.sum_mulVec, s1, Matrix.one_mulVec]
  · intro i _ j _ hij
    have hr : ∀ i, g i u = ε₂ i *ᵥ g i u := fun i => (hp i).range u
    have := a2 i (g i u) (ε₂ j *ᵥ g j u)
    simp only [QuadraticMap.polarBilin_apply_apply] at this
    rw [hr i, hr j, this, hmv, o2 i j hij]
    simp

/-! ### The refined invariant -/

/-- Number of vectors of `eV` all of whose `C`-translates are `Q`-singular. -/
noncomputable def quadZeroCount (Q : QuadraticForm K (ι → K)) (C : Subalgebra K (Matrix ι ι K))
    (e : Matrix ι ι K) : ℕ :=
  Nat.card {x : ι → K // e *ᵥ x = x ∧ ∀ X ∈ C, Q (X *ᵥ x) = 0}

/-- Number of vectors of `eV` with `Q x = 1`.  In odd characteristic and odd `F`-dimension this
(not the zero count) separates the two discriminant classes of tag-`1` pieces. -/
noncomputable def quadOneCount (Q : QuadraticForm K (ι → K)) (e : Matrix ι ι K) : ℕ :=
  Nat.card {x : ι → K // e *ᵥ x = x ∧ Q x = 1}

/-- Class invariant of a tag-`1` piece: zero count and one count, packed with `Nat.pair`. -/
noncomputable def quadClassCount (Q : QuadraticForm K (ι → K)) (C : Subalgebra K (Matrix ι ι K))
    (e : Matrix ι ι K) : ℕ :=
  Nat.pair (quadZeroCount Q C e) (quadOneCount Q e)

open Classical in
/-- The refined tag: `(tag, 0)` unless the polar tag is `1`, then `(1, quadClassCount)`. -/
noncomputable def quadTag (Q : QuadraticForm K (ι → K)) (C : Subalgebra K (Matrix ι ι K))
    (e : Matrix ι ι K) : ℕ × ℕ :=
  if idemTag (QuadraticMap.polarBilin Q) C e = 1 then (1, quadClassCount Q C e)
  else (idemTag (QuadraticMap.polarBilin Q) C e, 0)

/-- The refined invariant `(d, m, quadTag)` over the primitive idempotents. -/
noncomputable def formInvQ (Q : QuadraticForm K (ι → K)) (C : Subalgebra K (Matrix ι ι K)) :
    Multiset (ℕ × ℕ × (ℕ × ℕ)) :=
  (primIdems C).val.map fun e => (idemFieldDim C e, idemMult e, quadTag Q C e)

/-- The first component of the refined tag is the polar tag. -/
theorem quadTag_fst (Q : QuadraticForm K (ι → K)) (C : Subalgebra K (Matrix ι ι K))
    (e : Matrix ι ι K) : (quadTag Q C e).1 = idemTag (QuadraticMap.polarBilin Q) C e := by
  unfold quadTag; split_ifs with h <;> simp [h]

/-- Forgetting the tag in `formInvQ` gives the pair invariant `pairInv`. -/
theorem map_formInvQ (Q : QuadraticForm K (ι → K)) (C : Subalgebra K (Matrix ι ι K)) :
    (formInvQ Q C).map (fun t => (t.1, t.2.1)) = pairInv C := by
  classical
  unfold formInvQ pairInv primIdems
  rw [Multiset.map_map]
  rfl

/-- The polar tag of an entry of `formInvQ`. -/
theorem formInvQ_options (Q : QuadraticForm K (ι → K)) (C : Subalgebra K (Matrix ι ι K)) :
    ∀ t ∈ formInvQ Q C, t.2.2.1 < 3 := by
  intro t ht
  obtain ⟨e, -, rfl⟩ := Multiset.mem_map.1 ht
  rw [quadTag_fst]; exact idemTag_lt _ C e

/-- Centres of commutants of semisimple subgroups of `isomQ Q` are stable under the polar adjoint. -/
theorem quad_isStarStable (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) {C : Subalgebra K (Matrix ι ι K)}
    (hC : C ∈ ctr2a (isomQ Q)) : IsStarStable (QuadraticMap.polarBilin Q) C := by
  obtain ⟨H, hH, -, -, rfl⟩ := hC
  intro X hX
  obtain ⟨Y, hY, hXY⟩ := exists_adjoint_commCenter (symmData_polar Q)
    (fun u _ h => hnd.1 u fun w => h w trivial) Function.bijective_id
    (H := H) (hH.trans (isomQ_le_isomGL_polar Q)) hX
  exact ⟨Y, hY, hXY⟩

/-- **`Q` vanishes on the pieces of a hyperbolic pair.**  If `e ≠ f = e*` are primitive
idempotents of `C = commCenter H`, `H ≤ isomQ Q`, then `Q (e x) = 0`.  (In odd characteristic
`2 Q(ex) = b(ex, ex) = 0`; in characteristic 2, `x ↦ √Q(ex)` is an `H`-fixed functional `ℓ` on `V`,
and a nonzero one would give the commutant element `v ↦ ℓ(v) y` not commuting with `e`.) -/
theorem quad_eq_zero_of_pair (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) {C : Subalgebra K (Matrix ι ι K)}
    (hC : IsRedComm C) (c : C ∈ ctr2a (isomQ Q)) {e f : Matrix ι ι K} (he : IsPrimIdem C e)
    (hf : IsPrimIdem C f) (a : IsAdj (QuadraticMap.polarBilin Q) e f) (n : f ≠ e) (x : ι → K) :
    Q (e *ᵥ x) = 0 := by
  have hnd' : KeyThm.T1.ClassNum.NondegOn (QuadraticMap.polarBilin Q) ⊤ :=
    fun u _ h => hnd.1 u fun w => h w trivial
  have hs := symmData_polar Q
  have hB : IsSymmForm (QuadraticMap.polarBilin Q) := ⟨1, hs⟩
  have s := quad_isStarStable Q hnd c
  have hfe : f * e = 0 := IsPrimIdem.mul_eq_zero hC hf he n
  have hef : e * f = 0 := IsPrimIdem.mul_eq_zero hC he hf n.symm
  have hee : e * e = e := he.2.2.1
  have hff : f * f = f := hf.2.2.1
  have iso_e : ∀ u v, QuadraticMap.polar Q (e *ᵥ u) (e *ᵥ v) = 0 := fun u v => a.apply_eq_zero hfe u v
  have hmv : ∀ (a b : Matrix ι ι K) w, a *ᵥ (b *ᵥ w) = (a * b) *ᵥ w := fun a b w =>
    Matrix.mulVec_mulVec w a b
  by_cases h2 : (2 : K) = 0
  swap
  · have := iso_e x x
    rw [QuadraticMap.polar_self, two_smul, ← two_mul] at this
    exact (mul_eq_zero.1 this).resolve_left h2
  haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  obtain ⟨H, hH, -, -, rfl⟩ := c
  let s₀ : K ≃+* K := (frobeniusEquiv K 2).symm
  have hsq : ∀ c : K, s₀ (c * c) = c := fun c => by
    apply (frobeniusEquiv K 2).injective
    rw [show s₀ (c * c) = (frobeniusEquiv K 2).symm (c * c) from rfl,
      (frobeniusEquiv K 2).apply_symm_apply]
    simp [frobenius_def, sq]
  let ℓ : (ι → K) →ₗ[K] K :=
    { toFun := fun v => s₀ (Q (e *ᵥ v))
      map_add' := fun v w => by
        rw [Matrix.mulVec_add, QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply,
          show QuadraticMap.polarBilin Q (e *ᵥ v) (e *ᵥ w) = 0 from iso_e v w]
        simp
      map_smul' := fun c v => by
        rw [Matrix.mulVec_smul, QuadraticMap.map_smul]
        simp [hsq] }
  have hℓ : ∀ v, ℓ v = s₀ (Q (e *ᵥ v)) := fun v => rfl
  have hHcomm : ∀ g ∈ H, ∀ X ∈ commutant H, X * (g : Matrix ι ι K) = (g : Matrix ι ι K) * X :=
    fun g hg X hX => hX g hg
  have hℓe : ∀ v, ℓ (e *ᵥ v) = ℓ v := fun v => by rw [hℓ, hℓ, hmv, hee]
  have hℓH : ∀ g ∈ H, ∀ v, ℓ ((g : Matrix ι ι K) *ᵥ v) = ℓ v := fun g hg v => by
    rw [hℓ, hℓ, hmv, hHcomm g hg e he.1.1, ← hmv]
    exact congrArg s₀ (hH hg (e *ᵥ v))
  suffices hz : ∀ v, ℓ v = 0 by
    have := hz x
    rw [hℓ] at this
    exact s₀.injective (by rw [this, map_zero])
  by_contra hne
  push Not at hne
  obtain ⟨v₀, hv₀⟩ := hne
  -- the dual vector
  let pr : (ι → K) →ₗ[K] idemRange e :=
    (Matrix.mulVecLin e).codRestrict (idemRange e) fun u => ⟨u, rfl⟩
  have hidem : ∀ (e : Matrix ι ι K), e * e = e → ∀ w : idemRange e, e *ᵥ (w : ι → K) = w := by
    intro e hee w
    obtain ⟨v, hv⟩ := w.2
    rw [← hv]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hee]
  let P : idemRange e →ₗ[K] idemRange f →ₗ[K] K :=
    (QuadraticMap.polarBilin Q).domRestrict₁₂ _ _
  have hinj : ∀ w, (∀ x, P x w = 0) → w = 0 := by
    intro w hw
    apply Subtype.ext
    refine eq_zero_of_pair_perp hB hnd' hC s he hf a (hidem f hff w) fun x => ?_
    exact hw (pr x)
  have hdim : Module.finrank K (idemRange e) = Module.finrank K (idemRange f) := by
    rw [← idemMult_eq_finrank, ← idemMult_eq_finrank]
    exact (idemInv_adj hB hnd' hC s he hf a).2
  obtain ⟨w, hw⟩ := exists_eq_of_dual P hinj hdim (ℓ ∘ₗ (idemRange e).subtype)
  set y : ι → K := (w : ι → K) with hy
  have hyf : f *ᵥ y = y := hidem f hff w
  have hey : e *ᵥ y = 0 := by rw [← hyf, hmv, hef, Matrix.zero_mulVec]
  have hby : ∀ u, QuadraticMap.polarBilin Q (e *ᵥ u) y = ℓ u := fun u => by
    have := hw ⟨e *ᵥ u, u, rfl⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [← hℓe u]; exact this
  have hyH : ∀ g ∈ H, (g : Matrix ι ι K) *ᵥ y = y := by
    intro g hg
    have hgf : (g : Matrix ι ι K) * f = f * (g : Matrix ι ι K) := (hHcomm g hg f hf.1.1).symm
    have hgi : ∀ u v, QuadraticMap.polarBilin Q ((g : Matrix ι ι K) *ᵥ u) ((g : Matrix ι ι K) *ᵥ v)
        = QuadraticMap.polarBilin Q u v := isomQ_le_isomGL_polar Q (hH hg)
    have hz : f *ᵥ ((g : Matrix ι ι K) *ᵥ y - y) = (g : Matrix ι ι K) *ᵥ y - y := by
      rw [Matrix.mulVec_sub, hyf, hmv, ← hgf, ← hmv, hyf]
    have := eq_zero_of_pair_perp hB hnd' hC s he hf a hz fun u => by
      have hg' := hg
      have hinv : (g⁻¹ : GL ι K) ∈ H := H.inv_mem hg
      have hmm : (g : Matrix ι ι K) *ᵥ (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ (e *ᵥ u)) = e *ᵥ u := by
        rw [hmv, ← Units.val_mul, mul_inv_cancel]; simp
      have hcm : ((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ (e *ᵥ u) =
          e *ᵥ (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ u) := by
        rw [hmv, hmv, hHcomm _ hinv e he.1.1]
      have h1 : QuadraticMap.polarBilin Q (e *ᵥ u) ((g : Matrix ι ι K) *ᵥ y) = ℓ u :=
        calc QuadraticMap.polarBilin Q (e *ᵥ u) ((g : Matrix ι ι K) *ᵥ y)
            = QuadraticMap.polarBilin Q ((g : Matrix ι ι K) *ᵥ
                (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ (e *ᵥ u))) ((g : Matrix ι ι K) *ᵥ y) := by
              rw [hmm]
          _ = QuadraticMap.polarBilin Q (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ (e *ᵥ u)) y := hgi _ _
          _ = QuadraticMap.polarBilin Q (e *ᵥ (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ u)) y := by
              rw [hcm]
          _ = ℓ (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ u) := hby _
          _ = ℓ u := hℓH _ hinv u
      rw [map_sub, h1, hby, sub_self]
    exact sub_eq_zero.1 this
  -- the commutant element `v ↦ ℓ v • y`
  let M : Matrix ι ι K := LinearMap.toMatrix' (ℓ.smulRight y)
  have hM : ∀ v, M *ᵥ v = ℓ v • y := fun v => by
    simp [M, LinearMap.toMatrix'_mulVec]
  have hMc : M ∈ commutant H := fun g hg => by
    apply matrix_eq_of_mulVec_eq
    intro v
    rw [← hmv, ← hmv, hM, hM, hℓH g hg, Matrix.mulVec_smul, hyH g hg]
  have hcomm := he.1.2 M hMc
  have := congrArg (fun X => X *ᵥ v₀) hcomm
  simp only [← hmv, hM, Matrix.mulVec_smul, hey, hℓe, smul_zero] at this
  have hy0 : y = 0 := by
    rcases smul_eq_zero.1 this.symm with h | h
    · exact absurd h hv₀
    · exact h
  exact hv₀ (by rw [← hby v₀, hy0, map_zero])

/-! ### Tag `2` pieces, characteristic `2` -/

/-- **Core of the tag-`2` argument (characteristic 2).**  If `X ∈ C = commCenter H` satisfies
`b(x, Xy) + b(Xx, y) = b(x, y)` on `eV` ("`X + X* = 1`") and `eC` is a field acting
non-scalarly on `eV`, then `Q (e v) = b(ev, X e v)`: the difference is `λ²` with `λ` an `H`-fixed
functional, hence `λ = b(a, ·)` with `a` fixed, and `v ↦ λ(v) a` lies in the commutant. -/
theorem quad_eq_bilin_of_char_two (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) (h2 : (2 : K) = 0)
    {H : Subgroup (GL ι K)} (hH : H ≤ isomQ Q) {e X : Matrix ι ι K}
    (heC : e ∈ commCenter H) (hee : e * e = e) (ha : IsAdj (QuadraticMap.polarBilin Q) e e)
    (hXC : X ∈ commCenter H)
    (hX : ∀ x y, e *ᵥ x = x → e *ᵥ y = y →
      QuadraticMap.polarBilin Q x (X *ᵥ y) + QuadraticMap.polarBilin Q (X *ᵥ x) y =
        QuadraticMap.polarBilin Q x y)
    (hfield : ∀ Y ∈ commCenter H, ∀ a, e *ᵥ a = a → a ≠ 0 → Y *ᵥ a = 0 →
      ∀ w, e *ᵥ w = w → Y *ᵥ w = 0)
    (htag : ¬ ∀ Y ∈ commCenter H, ∃ χ : K, ∀ w, e *ᵥ w = w → Y *ᵥ w = χ • w) (v : ι → K) :
    Q (e *ᵥ v) = QuadraticMap.polarBilin Q (e *ᵥ v) (X *ᵥ (e *ᵥ v)) := by
  classical
  set b := QuadraticMap.polarBilin Q with hbdef
  have hadd : ∀ x y, Q (x + y) = Q x + Q y + b x y := fun x y => by
    rw [QuadraticMap.map_add Q, hbdef, QuadraticMap.polarBilin_apply_apply]
  have hsymm : ∀ x y, b x y = b y x := fun x y => by
    simp only [hbdef, QuadraticMap.polarBilin_apply_apply]; exact QuadraticMap.polar_comm Q x y
  have hmv : ∀ (P R : Matrix ι ι K) w, P *ᵥ (R *ᵥ w) = (P * R) *ᵥ w := fun P R w =>
    Matrix.mulVec_mulVec w P R
  have h22 : ∀ t : K, t + t = 0 := fun t => by rw [← two_mul, h2, zero_mul]
  haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  let s₀ : K ≃+* K := (frobeniusEquiv K 2).symm
  have hsq : ∀ c : K, s₀ (c * c) = c := fun c => by
    apply (frobeniusEquiv K 2).injective
    rw [show s₀ (c * c) = (frobeniusEquiv K 2).symm (c * c) from rfl,
      (frobeniusEquiv K 2).apply_symm_apply]
    simp [frobenius_def, sq]
  have hHcomm : ∀ g ∈ H, ∀ Y ∈ commutant H, Y * (g : Matrix ι ι K) = (g : Matrix ι ι K) * Y :=
    fun g hg Y hY => hY g hg
  let D : (ι → K) → K := fun v => Q (e *ᵥ v) + b (e *ᵥ v) (X *ᵥ (e *ᵥ v))
  have hee' : ∀ v, e *ᵥ (e *ᵥ v) = e *ᵥ v := fun v => by rw [hmv, hee]
  have hD_add : ∀ v w, D (v + w) = D v + D w := fun v w => by
    have := hX (e *ᵥ v) (e *ᵥ w) (hee' v) (hee' w)
    rw [hsymm (X *ᵥ (e *ᵥ v))] at this
    simp only [D, Matrix.mulVec_add, hadd, map_add, LinearMap.add_apply]
    linear_combination this + h22 (b (e *ᵥ v) (e *ᵥ w))
  have hD_smul : ∀ (c : K) v, D (c • v) = (c * c) * D v := fun c v => by
    simp only [D, Matrix.mulVec_smul, QuadraticMap.map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    ring
  have hDinv : ∀ g ∈ H, ∀ v, D ((g : Matrix ι ι K) *ᵥ v) = D v := by
    intro g hg v
    have hge : e *ᵥ ((g : Matrix ι ι K) *ᵥ v) = (g : Matrix ι ι K) *ᵥ (e *ᵥ v) := by
      rw [hmv, hmv, hHcomm g hg e heC.1]
    have hgX : X *ᵥ ((g : Matrix ι ι K) *ᵥ (e *ᵥ v)) = (g : Matrix ι ι K) *ᵥ (X *ᵥ (e *ᵥ v)) := by
      have key : ∀ y, X *ᵥ ((g : Matrix ι ι K) *ᵥ y) = (g : Matrix ι ι K) *ᵥ (X *ᵥ y) :=
        fun y => by rw [hmv, hmv, hHcomm g hg X hXC.1]
      exact key _
    have hgi : ∀ u w, b ((g : Matrix ι ι K) *ᵥ u) ((g : Matrix ι ι K) *ᵥ w) = b u w :=
      isomQ_le_isomGL_polar Q (hH hg)
    simp only [D]
    rw [hge, hgX, hH hg (e *ᵥ v), hgi]
  have hDe : ∀ v, D (e *ᵥ v) = D v := fun v => by simp only [D, hee']
  let ℓ : (ι → K) →ₗ[K] K :=
    { toFun := fun v => s₀ (D v)
      map_add' := fun v w => by rw [hD_add, map_add]
      map_smul' := fun c v => by
        rw [hD_smul, map_mul, hsq]; simp }
  have hℓ : ∀ v, ℓ v = s₀ (D v) := fun v => rfl
  have hℓH : ∀ g ∈ H, ∀ v, ℓ ((g : Matrix ι ι K) *ᵥ v) = ℓ v := fun g hg v => by
    rw [hℓ, hℓ, hDinv g hg]
  have hℓe : ∀ v, ℓ (e *ᵥ v) = ℓ v := fun v => by rw [hℓ, hℓ, hDe]
  suffices hz : ∀ v, ℓ v = 0 by
    have h0 : D v = 0 := s₀.injective (by rw [← hℓ, hz, map_zero])
    simp only [D] at h0
    linear_combination h0 - h22 (b (e *ᵥ v) (X *ᵥ (e *ᵥ v)))
  by_contra hne
  push Not at hne
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨a, ha'⟩ := (LinearMap.BilinForm.toDual (QuadraticMap.polarBilin Q) hnd).surjective ℓ
  have hba : ∀ v, b a v = ℓ v := fun v => by
    rw [← ha']; rfl
  have haH : ∀ g ∈ H, (g : Matrix ι ι K) *ᵥ a = a := by
    intro g hg
    have hgi : ∀ u w, b ((g : Matrix ι ι K) *ᵥ u) ((g : Matrix ι ι K) *ᵥ w) = b u w :=
      isomQ_le_isomGL_polar Q (hH hg)
    have hinv : (g⁻¹ : GL ι K) ∈ H := H.inv_mem hg
    have : (g : Matrix ι ι K) *ᵥ a - a = 0 := hnd.1 _ fun w => by
      have hmm : (g : Matrix ι ι K) *ᵥ (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w) = w := by
        rw [hmv, ← Units.val_mul, mul_inv_cancel]; simp
      have e1 : b ((g : Matrix ι ι K) *ᵥ a) w = ℓ w := by
        have := hgi a (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w)
        rw [hmm] at this
        rw [this, hba, hℓH _ hinv]
      rw [map_sub, LinearMap.sub_apply, e1, hba]; exact sub_self _
    exact sub_eq_zero.1 this
  have hane : a ≠ 0 := fun h0 => hv₀ (by rw [← hba, h0]; simp)
  have hea : e *ᵥ a = a := by
    have : e *ᵥ a - a = 0 := hnd.1 _ fun w => by
      rw [map_sub, LinearMap.sub_apply, ha, hba, hba, hℓe]; exact sub_self _
    exact sub_eq_zero.1 this
  let M : Matrix ι ι K := LinearMap.toMatrix' (ℓ.smulRight a)
  have hM : ∀ v, M *ᵥ v = ℓ v • a := fun v => by
    simp [M, LinearMap.toMatrix'_mulVec]
  have hMc : M ∈ commutant H := fun g hg => by
    apply matrix_eq_of_mulVec_eq
    intro v
    rw [← hmv, ← hmv, hM, hM, hℓH g hg, Matrix.mulVec_smul, haH g hg]
  apply htag
  intro Y hY
  have hYM : Y * M = M * Y := hY.2 M hMc
  have hYa : ∀ v, ℓ v • (Y *ᵥ a) = ℓ (Y *ᵥ v) • a := fun v => by
    have := congrArg (fun P => P *ᵥ v) hYM
    simp only [← hmv, hM, Matrix.mulVec_smul] at this
    exact this
  refine ⟨ℓ (Y *ᵥ v₀) / ℓ v₀, fun w hw => ?_⟩
  have hYa' : Y *ᵥ a = (ℓ (Y *ᵥ v₀) / ℓ v₀) • a := by
    have := hYa v₀
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hv₀, one_smul]
  have hZ : Y - (ℓ (Y *ᵥ v₀) / ℓ v₀) • (1 : Matrix ι ι K) ∈ commCenter H :=
    Subalgebra.sub_mem _ hY (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
  have hZa : (Y - (ℓ (Y *ᵥ v₀) / ℓ v₀) • (1 : Matrix ι ι K)) *ᵥ a = 0 := by
    rw [Matrix.sub_mulVec, hYa', Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have := hfield _ hZ a hea hane hZa w hw
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
  exact sub_eq_zero.1 this

/-- Data extracted from a tag-`2` primitive idempotent in characteristic `2`: an element
`X ∈ C` with `X + X* = 1` on `eV`, the field property of `eC`, and non-scalarity. -/
theorem exists_halfTrace_of_tag2 (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) (h2 : (2 : K) = 0)
    {C : Subalgebra K (Matrix ι ι K)} (hC : IsRedComm C)
    (s : IsStarStable (QuadraticMap.polarBilin Q) C) {e : Matrix ι ι K} (he : IsPrimIdem C e)
    (a : IsAdj (QuadraticMap.polarBilin Q) e e)
    (t : idemTag (QuadraticMap.polarBilin Q) C e = 2) :
    (∃ X ∈ C, ∀ x y, e *ᵥ x = x → e *ᵥ y = y →
      QuadraticMap.polarBilin Q x (X *ᵥ y) + QuadraticMap.polarBilin Q (X *ᵥ x) y =
        QuadraticMap.polarBilin Q x y) ∧
    (∀ Y ∈ C, ∀ a, e *ᵥ a = a → a ≠ 0 → Y *ᵥ a = 0 → ∀ w, e *ᵥ w = w → Y *ᵥ w = 0) ∧
    (¬ ∀ Y ∈ C, ∃ χ : K, ∀ w, e *ᵥ w = w → Y *ᵥ w = χ • w) := by
  classical
  have hnd' : KeyThm.T1.ClassNum.NondegOn (QuadraticMap.polarBilin Q) ⊤ :=
    fun u _ h => hnd.1 u fun w => h w trivial
  have hB : IsSymmForm (QuadraticMap.polarBilin Q) := ⟨1, symmData_polar Q⟩
  have hee : e * e = e := he.2.2.1
  have hmv : ∀ (P R : Matrix ι ι K) w, P *ᵥ (R *ᵥ w) = (P * R) *ᵥ w := fun P R w =>
    Matrix.mulVec_mulVec w P R
  have hee' : ∀ v, e *ᵥ (e *ᵥ v) = e *ᵥ v := fun v => by rw [hmv, hee]
  have hnc : ¬ (∀ x ∈ C, ∀ u v, QuadraticMap.polarBilin Q (x *ᵥ (e *ᵥ u)) (e *ᵥ v) =
      QuadraticMap.polarBilin Q (e *ᵥ u) (x *ᵥ (e *ᵥ v))) := by
    intro hc
    unfold idemTag at t
    split_ifs at t <;> first | omega | simp_all
  obtain ⟨F, _, _, _, ρ, hd₁, hρ, hρ'⟩ := exists_fieldData hC he
  obtain ⟨τ, hτ, hτK, ad, ht⟩ := exists_adjInvol hB hnd' hC s he a ρ hρ hρ'
  have hρinj : ∀ c w, ρ c w = 0 → c ≠ 0 → w = 0 := by
    intro c w hw hc
    have : ρ c⁻¹ (ρ c w) = w := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel₀ hc, map_one]; rfl
    rw [← this, hw, map_zero]
  have hmem : ∀ x : ι → K, e *ᵥ x = x → x ∈ idemRange e := fun x hx => ⟨x, by simpa using hx⟩
  refine ⟨?_, ?_, ?_⟩
  · have hτne : τ ≠ RingHom.id F := fun h => hnc (ht.1 h)
    have h2F : (2 : F) = 0 := by
      rw [← map_ofNat (algebraMap K F) 2, h2, map_zero]
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ + τ c₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hτne
      ext x
      simp only [RingHom.id_apply]
      linear_combination hcon x - x * h2F
    set tt := c₀ + τ c₀ with htt
    have hττ : τ tt = tt := by rw [htt, map_add, hτ, add_comm]
    set c := c₀ / tt with hc
    have hcc : c + τ c = 1 := by
      rw [hc, map_div₀, hττ, ← add_div, div_self hc₀]
    obtain ⟨X, hXC, hX⟩ := hρ' c
    obtain ⟨X', hX'C, hX'⟩ := hρ' (τ c)
    refine ⟨X, hXC, fun x y hx hy => ?_⟩
    have h1 := ad c ⟨x, hmem x hx⟩ ⟨y, hmem y hy⟩
    simp only [formOn_apply] at h1
    have hXx := hX ⟨x, hmem x hx⟩
    have hX'y := hX' ⟨y, hmem y hy⟩
    have hXy := hX ⟨y, hmem y hy⟩
    simp only at hXx hX'y hXy
    have hsum : ρ (c + τ c) ⟨y, hmem y hy⟩ = ⟨y, hmem y hy⟩ := by
      rw [hcc, map_one]; rfl
    have hsum' := congrArg Subtype.val hsum
    rw [map_add, LinearMap.add_apply, Submodule.coe_add, hXy, hX'y] at hsum'
    rw [hXx, hX'y] at h1
    rw [h1]
    rw [← map_add, hsum']
  · intro Y hY a' hea hane hYa w hw
    obtain ⟨c, hc⟩ := hρ Y hY
    have hc0 : c = 0 := by
      by_contra hne
      exact hane (congrArg Subtype.val (hρinj c ⟨a', hmem a' hea⟩ (Subtype.ext (by
        rw [hc]; exact hYa)) hne))
    have := hc ⟨w, hmem w hw⟩
    rw [hc0, map_zero] at this
    simpa using this.symm
  · intro hall
    apply hnc
    intro x hx u v
    obtain ⟨χ, hχ⟩ := hall x hx
    rw [hχ _ (hee' u), hχ _ (hee' v)]
    simp

/-! ### Piece classification (sorried; see the tasks) -/

section Pieces

variable (Q : QuadraticForm K (ι → K)) (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
  {C₁ C₂ : Subalgebra K (Matrix ι ι K)}

include hnd in
/-- **Hyperbolic pieces, quadratic kind.**  For `i ≠ πi` the pieces `V_i, V_{πi}` are totally
singular (`Q|V_i` is an `H`-invariant additive map; in char 2 it is `λ²` with `λ` an `H`-fixed
functional, hence `0` as `S_i` is nontrivial) and perfectly paired. -/
theorem exists_qpieceIso_pair (h₁ : IsRedComm C₁) (h₂ : IsRedComm C₂)
    (c₁ : C₁ ∈ ctr2a (isomQ Q)) (c₂ : C₂ ∈ ctr2a (isomQ Q)) {e₁ f₁ e₂ f₂ : Matrix ι ι K}
    (he₁ : IsPrimIdem C₁ e₁) (hf₁ : IsPrimIdem C₁ f₁) (he₂ : IsPrimIdem C₂ e₂)
    (hf₂ : IsPrimIdem C₂ f₂) (a₁ : IsAdj (QuadraticMap.polarBilin Q) e₁ f₁)
    (a₂ : IsAdj (QuadraticMap.polarBilin Q) e₂ f₂) (n₁ : f₁ ≠ e₁) (n₂ : f₂ ≠ e₂)
    (hd : idemFieldDim C₁ e₁ = idemFieldDim C₂ e₂) (hm : idemMult e₁ = idemMult e₂) :
    ∃ g, QPieceIso Q C₁ C₂ (e₁ + f₁) (e₂ + f₂) g := by
  have hnd' : KeyThm.T1.ClassNum.NondegOn (QuadraticMap.polarBilin Q) ⊤ :=
    fun u _ h => hnd.1 u fun w => h w trivial
  have hs := symmData_polar Q
  have hB : IsSymmForm (QuadraticMap.polarBilin Q) := ⟨1, hs⟩
  obtain ⟨g, hg, hge⟩ := exists_pieceIso_pair' hB hnd' h₁ h₂ (quad_isStarStable Q hnd c₁)
    (quad_isStarStable Q hnd c₂) he₁ hf₁ he₂ hf₂ a₁ a₂ n₁ n₂ hd hm
  have z1 := quad_eq_zero_of_pair Q hnd h₂ c₂ he₂ hf₂ a₂ n₂
  have z2 := quad_eq_zero_of_pair Q hnd h₂ c₂ hf₂ he₂ (IsAdj.symm hs a₂) n₂.symm
  have hmv : ∀ (a b : Matrix ι ι K) w, a *ᵥ (b *ᵥ w) = (a * b) *ᵥ w := fun a b w =>
    Matrix.mulVec_mulVec w a b
  have hef₁ : e₁ * f₁ = 0 := IsPrimIdem.mul_eq_zero h₁ he₁ hf₁ n₁.symm
  have hfe₁ : f₁ * e₁ = 0 := IsPrimIdem.mul_eq_zero h₁ hf₁ he₁ n₁
  have hee₁ : e₁ * e₁ = e₁ := he₁.2.2.1
  have hff₁ : f₁ * f₁ = f₁ := hf₁.2.2.1
  have y1 := quad_eq_zero_of_pair Q hnd h₁ c₁ he₁ hf₁ a₁ n₁
  have y2 := quad_eq_zero_of_pair Q hnd h₁ c₁ hf₁ he₁ (IsAdj.symm hs a₁) n₁.symm
  refine ⟨g, ⟨hg, fun u => ?_⟩⟩
  have hsum : g u = g (e₁ *ᵥ u) + g (f₁ *ᵥ u) := by
    rw [hg.supp u, Matrix.add_mulVec, map_add]
  have hA : g (e₁ *ᵥ u) = e₂ *ᵥ g u := hge u
  have hB' : g (f₁ *ᵥ u) = f₂ *ᵥ g u := by
    have h := hg.range u
    rw [Matrix.add_mulVec] at h
    exact add_left_cancel (a := g (e₁ *ᵥ u)) (by rw [← hsum, hA]; exact h)
  have hpol : QuadraticMap.polar Q (g (e₁ *ᵥ u)) (g (f₁ *ᵥ u)) =
      QuadraticMap.polar Q (e₁ *ᵥ u) (f₁ *ᵥ u) := by
    have := hg.isom (e₁ *ᵥ u) (f₁ *ᵥ u)
    simp only [QuadraticMap.polarBilin_apply_apply] at this
    rw [this, hmv, hmv, Matrix.add_mul, Matrix.add_mul, hee₁, hfe₁, hef₁, hff₁]
    simp
  rw [hsum, QuadraticMap.map_add Q, hpol, hA, hB', z1, z2, Matrix.add_mulVec,
    QuadraticMap.map_add Q, y1, y2]

include hnd in
/-- **Self-adjoint pieces of polar tag `2`, quadratic kind.**  `Q|V_e = Tr_{F₀/K} h(v,v)` is
canonical (in char 2 any other `Q` with the same polar differs by `b(a,·)²`, `a` `H`-fixed, and
`a = 0` because `F_e ≠ K`: otherwise `v ↦ b(a,v) a` lies in the commutant, forcing every `x ∈ C`
to act on `a` by a scalar); the sesquilinear isometry of `exists_pieceIso_fixed` then preserves
`Q`.  (Odd char: `Q = b(x,x)/2`.) -/
theorem exists_qpieceIso_fixed_tag2 (h₁ : IsRedComm C₁) (h₂ : IsRedComm C₂)
    (c₁ : C₁ ∈ ctr2a (isomQ Q)) (c₂ : C₂ ∈ ctr2a (isomQ Q)) {e₁ e₂ : Matrix ι ι K}
    (he₁ : IsPrimIdem C₁ e₁) (he₂ : IsPrimIdem C₂ e₂)
    (a₁ : IsAdj (QuadraticMap.polarBilin Q) e₁ e₁) (a₂ : IsAdj (QuadraticMap.polarBilin Q) e₂ e₂)
    (hd : idemFieldDim C₁ e₁ = idemFieldDim C₂ e₂) (hm : idemMult e₁ = idemMult e₂)
    (t₁ : idemTag (QuadraticMap.polarBilin Q) C₁ e₁ = 2)
    (t₂ : idemTag (QuadraticMap.polarBilin Q) C₂ e₂ = 2) :
    ∃ g, QPieceIso Q C₁ C₂ e₁ e₂ g := by
  classical
  have hnd' : KeyThm.T1.ClassNum.NondegOn (QuadraticMap.polarBilin Q) ⊤ :=
    fun u _ h => hnd.1 u fun w => h w trivial
  have hs := symmData_polar Q
  have hB : IsSymmForm (QuadraticMap.polarBilin Q) := ⟨1, hs⟩
  have s₁ := quad_isStarStable Q hnd c₁
  have s₂ := quad_isStarStable Q hnd c₂
  obtain ⟨g, hg⟩ := exists_pieceIso_fixed_ne hB (fun u v => by simp [QuadraticMap.polar_comm Q u v]) hnd'
    h₁ h₂ s₁ s₂ he₁ he₂ a₁ a₂ hd hm t₁ t₂
  refine ⟨g, hg, fun u => ?_⟩
  have hmv : ∀ (P R : Matrix ι ι K) w, P *ᵥ (R *ᵥ w) = (P * R) *ᵥ w := fun P R w =>
    Matrix.mulVec_mulVec w P R
  by_cases h2 : (2 : K) = 0
  swap
  · have := hg.isom u u
    simp only [QuadraticMap.polarBilin_apply_apply] at this
    rw [QuadraticMap.polar_self, QuadraticMap.polar_self, two_smul, two_smul, ← two_mul,
      ← two_mul] at this
    exact mul_left_cancel₀ h2 this
  obtain ⟨-, hf₂, ht₂'⟩ := exists_halfTrace_of_tag2 Q hnd h2 h₂ s₂ he₂ a₂ t₂
  obtain ⟨⟨X₂, hX₂C, hX₂⟩, -, -⟩ := exists_halfTrace_of_tag2 Q hnd h2 h₂ s₂ he₂ a₂ t₂
  obtain ⟨-, hf₁, ht₁'⟩ := exists_halfTrace_of_tag2 Q hnd h2 h₁ s₁ he₁ a₁ t₁
  obtain ⟨X₁, hX₁C, hgX⟩ := hg.bwd X₂ hX₂C
  have hee₁ : e₁ * e₁ = e₁ := he₁.2.2.1
  have hcomm₁ : ∀ v, e₁ *ᵥ (X₁ *ᵥ v) = X₁ *ᵥ (e₁ *ᵥ v) := fun v => by
    rw [hmv, hmv, h₁.1 e₁ he₁.1 X₁ hX₁C]
  have hH₁ : ∀ x y, e₁ *ᵥ x = x → e₁ *ᵥ y = y →
      QuadraticMap.polarBilin Q x (X₁ *ᵥ y) + QuadraticMap.polarBilin Q (X₁ *ᵥ x) y =
        QuadraticMap.polarBilin Q x y := by
    intro x y hx hy
    have i1 := hg.isom x (X₁ *ᵥ y)
    have i2 := hg.isom (X₁ *ᵥ x) y
    have i3 := hg.isom x y
    rw [hx, hcomm₁, hy] at i1
    rw [hcomm₁, hx, hy] at i2
    rw [hx, hy] at i3
    rw [← i1, ← i2, ← i3, hgX, hgX]
    exact hX₂ _ _ (by rw [← hg.range x]) (by rw [← hg.range y])
  obtain ⟨H₁, hH₁le, -, -, rfl⟩ := c₁
  obtain ⟨H₂, hH₂le, -, -, rfl⟩ := c₂
  have k₁ := quad_eq_bilin_of_char_two Q hnd h2 hH₁le he₁.1 he₁.2.2.1 a₁ hX₁C hH₁ hf₁ ht₁' u
  have k₂ := quad_eq_bilin_of_char_two Q hnd h2 hH₂le he₂.1 he₂.2.2.1 a₂ hX₂C hX₂ hf₂ ht₂' (g u)
  rw [← hg.range u] at k₂
  rw [k₁, k₂, ← hgX, hg.isom, hcomm₁]

/-- If `idemTag B C e = 1`, the elements of `C` are `B`-self-adjoint on the piece `eV`. -/
theorem idemTag_one_adj {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K)
    {C : Subalgebra K (Matrix ι ι K)} {e : Matrix ι ι K} (h : idemTag B C e = 1) :
    ∀ x ∈ C, ∀ u v, B (x *ᵥ (e *ᵥ u)) (e *ᵥ v) = B (e *ᵥ u) (x *ᵥ (e *ᵥ v)) := by
  classical
  unfold idemTag at h
  split_ifs at h <;> first | omega | assumption

include hnd in
/-- **Trace data of a tag-`1` piece.**  `eV` is a vector space over a field `F ≅ F_e` of degree
`idemFieldDim C e` over `K`, acting through elements of `C`, and `Q|eV = Tr_{F/K} ∘ Q_F` for an
`F`-quadratic form `Q_F` with nondegenerate polar form. -/
theorem exists_tag1_data {C : Subalgebra K (Matrix ι ι K)} (hC : IsRedComm C) {e : Matrix ι ι K}
    (he : IsPrimIdem C e) (ha : IsAdj (QuadraticMap.polarBilin Q) e e)
    (ht : idemTag (QuadraticMap.polarBilin Q) C e = 1) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Module.Finite K F)
      (_ : Module F (idemRange e)) (_ : IsScalarTower K F (idemRange e))
      (QF : QuadraticForm F (idemRange e)),
      Module.finrank K F = idemFieldDim C e ∧
      (∀ w, Algebra.trace K F (QF w) = Q (w : ι → K)) ∧
      (QuadraticMap.polarBilin QF).Nondegenerate ∧
      (∀ w, QF w = 0 ↔ ∀ X ∈ C, Q (X *ᵥ (w : ι → K)) = 0) ∧
      (∀ X ∈ C, ∃ c : F, ∀ w : idemRange e, ((c • w : idemRange e) : ι → K) = X *ᵥ (w : ι → K)) ∧
      (∀ c : F, ∃ X ∈ C, ∀ w : idemRange e, ((c • w : idemRange e) : ι → K) = X *ᵥ (w : ι → K)) := by
  obtain ⟨F, _, _, _, ρ, hd₁, hρ, hρ'⟩ := exists_fieldData hC he
  have hsa := idemTag_one_adj _ ht
  have hee : e * e = e := he.2.2.1
  haveI : Finite F := Module.finite_of_finite K
  letI : Module F (idemRange e) := Module.compHom (idemRange e) ρ.toRingHom
  have hsm : ∀ (c : F) (w : idemRange e), c • w = ρ c w := fun c w => rfl
  haveI : IsScalarTower K F (idemRange e) :=
    ⟨fun k c w => by rw [hsm, hsm, Algebra.smul_def, ← Algebra.smul_def, map_smul]; rfl⟩
  let QW : QuadraticForm K (idemRange e) := Q.comp (idemRange e).subtype
  have hew : ∀ w : idemRange e, e *ᵥ (w : ι → K) = w := by
    intro w
    obtain ⟨u, hu⟩ := w.2
    rw [← hu]
    simp [Matrix.mulVec_mulVec, hee]
  have hp : ∀ x y : idemRange e, QuadraticMap.polar QW x y =
      QuadraticMap.polarBilin Q (x : ι → K) (y : ι → K) := by
    intro x y
    simp [QW, QuadraticMap.polar, QuadraticMap.comp_apply]
  have hQ : ∀ (c : F) (x y : idemRange e),
      QuadraticMap.polar QW (c • x) y = QuadraticMap.polar QW x (c • y) := by
    intro c x y
    obtain ⟨X, hXC, hX⟩ := hρ' c
    rw [hp, hp, hsm, hsm, hX, hX]
    obtain ⟨u, hu⟩ := x.2
    obtain ⟨v, hv⟩ := y.2
    have := hsa X hXC u v
    simp only [Matrix.mulVecLin_apply] at hu hv
    rw [← hu, ← hv]
    exact this
  have hnd' : (QuadraticMap.polarBilin QW).Nondegenerate := by
    have hp' : ∀ x y : idemRange e, QuadraticMap.polarBilin QW x y =
        QuadraticMap.polarBilin Q (x : ι → K) (y : ι → K) := by
      intro x y
      simp [QW, QuadraticMap.polar, QuadraticMap.comp_apply]
    refine ⟨fun x hx => Subtype.ext ?_, fun y hy => Subtype.ext ?_⟩
    · refine hnd.1 _ fun v => ?_
      have := hx ⟨e *ᵥ v, v, rfl⟩
      rw [hp'] at this
      have h1 : QuadraticMap.polarBilin Q (x : ι → K) v =
          QuadraticMap.polarBilin Q (x : ι → K) (e *ᵥ v) := by
        conv_lhs => rw [← hew x]
        exact ha _ _
      rw [h1]; exact this
    · refine hnd.2 _ fun v => ?_
      have := hy ⟨e *ᵥ v, v, rfl⟩
      rw [hp'] at this
      have h1 : QuadraticMap.polarBilin Q v (y : ι → K) =
          QuadraticMap.polarBilin Q (e *ᵥ v) (y : ι → K) := by
        conv_lhs => rw [← hew y]
        exact (ha v y).symm
      rw [h1]; exact this
  obtain ⟨QF, hQF1, hQF2, hQF3⟩ := exists_quadForm_trace (K := K) (F := F) QW hQ hnd'
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, QF, hd₁,
    hQF1, hQF2, ?_, ?_, ?_⟩
  · intro w
    rw [← hQF3]
    constructor
    · intro h X hX
      obtain ⟨c, hc⟩ := hρ X hX
      have := h c
      change Q ((ρ c w : idemRange e) : ι → K) = 0 at this
      rwa [hc] at this
    · intro h c
      obtain ⟨X, hX, hc⟩ := hρ' c
      change Q ((ρ c w : idemRange e) : ι → K) = 0
      rw [hc]; exact h X hX
  · intro X hX
    obtain ⟨c, hc⟩ := hρ X hX
    exact ⟨c, hc⟩
  · intro c
    obtain ⟨X, hX, hc⟩ := hρ' c
    exact ⟨X, hX, hc⟩

include hnd in
/-- **Self-adjoint pieces of polar tag `1`, quadratic kind.**  `Q|V_e = Tr ∘ Q_F`
(`exists_quadForm_trace`); `F`-quadratic forms of equal dimension with equal `quadClassCount` are
`F`-isometric (two classes, separated by the counts), and an `F`-linear isometry is a `QPieceIso`.
No `H` needed. -/
theorem exists_qpieceIso_fixed_tag1 (h₁ : IsRedComm C₁) (h₂ : IsRedComm C₂)
    (c₁ : C₁ ∈ ctr2a (isomQ Q)) (c₂ : C₂ ∈ ctr2a (isomQ Q)) {e₁ e₂ : Matrix ι ι K}
    (he₁ : IsPrimIdem C₁ e₁) (he₂ : IsPrimIdem C₂ e₂)
    (a₁ : IsAdj (QuadraticMap.polarBilin Q) e₁ e₁) (a₂ : IsAdj (QuadraticMap.polarBilin Q) e₂ e₂)
    (hd : idemFieldDim C₁ e₁ = idemFieldDim C₂ e₂) (hm : idemMult e₁ = idemMult e₂)
    (t₁ : idemTag (QuadraticMap.polarBilin Q) C₁ e₁ = 1)
    (t₂ : idemTag (QuadraticMap.polarBilin Q) C₂ e₂ = 1)
    (hc : quadClassCount Q C₁ e₁ = quadClassCount Q C₂ e₂) :
    ∃ g, QPieceIso Q C₁ C₂ e₁ e₂ g := by
  classical
  obtain ⟨F₁, _, _, _, _, _, QF₁, hd₁, tr₁, nd₁, z₁, fw₁, bw₁⟩ := exists_tag1_data Q hnd h₁ he₁ a₁ t₁
  obtain ⟨F₂, _, _, _, _, _, QF₂, hd₂, tr₂, nd₂, z₂, fw₂, bw₂⟩ := exists_tag1_data Q hnd h₂ he₂ a₂ t₂
  haveI : Finite K := Finite.of_fintype K
  haveI : Finite F₁ := Module.finite_of_finite K
  haveI : Finite F₂ := Module.finite_of_finite K
  haveI : Module.Finite F₁ (idemRange e₁) := Module.Finite.of_restrictScalars_finite K F₁ _
  haveI : Module.Finite F₂ (idemRange e₂) := Module.Finite.of_restrictScalars_finite K F₂ _
  have hee₁ : e₁ * e₁ = e₁ := he₁.2.2.1
  have hee₂ : e₂ * e₂ = e₂ := he₂.2.2.1
  have hmv : ∀ (a b : Matrix ι ι K) w, a *ᵥ (b *ᵥ w) = (a * b) *ᵥ w := fun a b w =>
    Matrix.mulVec_mulVec w a b
  have hidem : ∀ (e : Matrix ι ι K), e * e = e → ∀ w : idemRange e, e *ᵥ (w : ι → K) = w := by
    intro e hee w
    obtain ⟨v, hv⟩ := w.2
    rw [← hv]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hee]
  have hcard : ∀ (e : Matrix ι ι K), e * e = e → ∀ P : (ι → K) → Prop,
      Nat.card {x : ι → K // e *ᵥ x = x ∧ P x} = Nat.card {w : idemRange e // P w} := by
    intro e hee P
    exact Nat.card_congr
      { toFun := fun x => ⟨⟨x.1, ⟨x.1, by simpa using x.2.1⟩⟩, x.2.2⟩
        invFun := fun w => ⟨(w.1 : ι → K), hidem e hee w.1, w.2⟩
        left_inv := fun x => rfl
        right_inv := fun w => rfl }
  have hzero : ∀ (C : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K), e * e = e →
      ∀ (F : Type) [Field F] [Algebra K F] [Module F (idemRange e)]
        (QF : QuadraticForm F (idemRange e)),
        (∀ w, QF w = 0 ↔ ∀ X ∈ C, Q (X *ᵥ (w : ι → K)) = 0) →
        quadZeroCount Q C e = Nat.card {w : idemRange e // QF w = 0} := by
    intro C e hee F _ _ _ QF hz
    unfold quadZeroCount
    rw [hcard e hee (fun x => ∀ X ∈ C, Q (X *ᵥ x) = 0)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w => (hz w).symm)
  have hone : ∀ (e : Matrix ι ι K), e * e = e →
      ∀ (F : Type) [Field F] [Algebra K F] [Module F (idemRange e)]
        (QF : QuadraticForm F (idemRange e)),
        (∀ w, Algebra.trace K F (QF w) = Q (w : ι → K)) →
        quadOneCount Q e = Nat.card {w : idemRange e // Algebra.trace K F (QF w) = 1} := by
    intro e hee F _ _ _ QF tr
    unfold quadOneCount
    rw [hcard e hee (fun x => Q x = 1)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w => by rw [tr])
  have hc' := Nat.pair_eq_pair.1 hc
  have hZ : Nat.card {w : idemRange e₁ // QF₁ w = 0} = Nat.card {w : idemRange e₂ // QF₂ w = 0} := by
    rw [← hzero C₁ e₁ hee₁ F₁ QF₁ z₁, ← hzero C₂ e₂ hee₂ F₂ QF₂ z₂]; exact hc'.1
  have hO : Nat.card {w : idemRange e₁ // Algebra.trace K F₁ (QF₁ w) = 1} =
      Nat.card {w : idemRange e₂ // Algebra.trace K F₂ (QF₂ w) = 1} := by
    rw [← hone e₁ hee₁ F₁ QF₁ tr₁, ← hone e₂ hee₂ F₂ QF₂ tr₂]; exact hc'.2
  let ψ : F₁ ≃ₐ[K] F₂ := finiteFieldAlgEquiv K F₁ F₂ (hd₁.trans (hd.trans hd₂.symm))
  have hdpos : 0 < Module.finrank K F₁ := Module.finrank_pos
  have hdim : Module.finrank F₁ (idemRange e₁) = Module.finrank F₂ (idemRange e₂) := by
    apply Nat.eq_of_mul_eq_mul_left hdpos
    have e1 := Module.finrank_mul_finrank K F₁ (idemRange e₁)
    have e2 := Module.finrank_mul_finrank K F₂ (idemRange e₂)
    rw [← idemMult_eq_finrank] at e1 e2
    have hF : Module.finrank K F₂ = Module.finrank K F₁ := by omega
    rw [hF] at e2
    omega
  obtain ⟨φ, hφs, hφq⟩ := exists_quad_semilinear (K := K) ψ QF₁ QF₂ nd₁ nd₂ hdim hZ hO
  have hQφ : ∀ x : idemRange e₁, Q ((φ x : idemRange e₂) : ι → K) = Q (x : ι → K) := by
    intro x
    rw [← tr₂, hφq, ← tr₁, ← Algebra.trace_eq_of_algEquiv ψ]
  have hφK : ∀ (k : K) (x : idemRange e₁), φ (k • x) = k • φ x := by
    intro k x
    rw [← algebraMap_smul F₁ k x, hφs, AlgEquiv.commutes, algebraMap_smul]
  let φK : idemRange e₁ →ₗ[K] idemRange e₂ :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := hφK }
  let pr : ∀ e : Matrix ι ι K, (ι → K) →ₗ[K] idemRange e := fun e =>
    (Matrix.mulVecLin e).codRestrict (idemRange e) fun u => ⟨u, rfl⟩
  have hpr : ∀ e u, ((pr e u : idemRange e) : ι → K) = e *ᵥ u := fun e u => rfl
  let g : (ι → K) →ₗ[K] (ι → K) := (idemRange e₂).subtype ∘ₗ φK ∘ₗ pr e₁
  have hg : ∀ u, g u = ((φ (pr e₁ u) : idemRange e₂) : ι → K) := fun u => rfl
  have hprs : ∀ u, pr e₁ (e₁ *ᵥ u) = pr e₁ u := fun u => Subtype.ext (by
    rw [hpr, hpr, hmv, hee₁])
  have hpolar : ∀ x y : idemRange e₁, QuadraticMap.polar Q ((φ x : idemRange e₂) : ι → K)
      ((φ y : idemRange e₂) : ι → K) = QuadraticMap.polar Q (x : ι → K) (y : ι → K) := by
    intro x y
    have h1 := hQφ (x + y)
    rw [φ.map_add] at h1
    unfold QuadraticMap.polar
    have h2 := hQφ x
    have h3 := hQφ y
    simp only [Submodule.coe_add] at h1
    rw [h1, h2, h3]
  refine ⟨g, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro u
    rw [hg, hg, hprs]
  · intro u
    rw [hg]
    exact (hidem e₂ hee₂ _).symm
  · intro u v
    rw [hg, hg, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, hpolar,
      hpr, hpr]
  · intro x hx h0
    rw [hg] at h0
    have h1 : φ (pr e₁ x) = 0 := Subtype.ext h0
    have h2 : pr e₁ x = 0 := φ.injective (by rw [h1, φ.map_zero])
    have h3 := congrArg Subtype.val h2
    rw [hpr] at h3
    rw [← hx]; exact h3
  · intro X hX
    obtain ⟨c, hc⟩ := fw₁ X hX
    obtain ⟨X', hX', hc'⟩ := bw₂ (ψ c)
    refine ⟨X', hX', fun u => ?_⟩
    have hlink : pr e₁ (X *ᵥ u) = c • pr e₁ u := by
      apply Subtype.ext
      rw [hc, hpr, hpr, hmv, hmv, h₁.1 e₁ he₁.1 X hX]
    rw [hg, hg, hlink, hφs]
    exact hc' _
  · intro X' hX'
    obtain ⟨c', hc'⟩ := fw₂ X' hX'
    obtain ⟨X, hX, hc⟩ := bw₁ (ψ.symm c')
    refine ⟨X, hX, fun u => ?_⟩
    have hlink : pr e₁ (X *ᵥ u) = ψ.symm c' • pr e₁ u := by
      apply Subtype.ext
      rw [hc, hpr, hpr, hmv, hmv, h₁.1 e₁ he₁.1 X hX]
    rw [hg, hg, hlink, hφs, AlgEquiv.apply_symm_apply]
    exact hc' _
  · intro u
    rw [hg, hQφ, hpr]

include hnd in
/-- **Self-adjoint pieces, quadratic kind.**  Self-adjoint primitive idempotents with the same
`(d, m, quadTag)` have a `QPieceIso`. -/
theorem exists_qpieceIso_fixed (h₁ : IsRedComm C₁) (h₂ : IsRedComm C₂)
    (c₁ : C₁ ∈ ctr2a (isomQ Q)) (c₂ : C₂ ∈ ctr2a (isomQ Q)) {e₁ e₂ : Matrix ι ι K}
    (he₁ : IsPrimIdem C₁ e₁) (he₂ : IsPrimIdem C₂ e₂)
    (a₁ : IsAdj (QuadraticMap.polarBilin Q) e₁ e₁) (a₂ : IsAdj (QuadraticMap.polarBilin Q) e₂ e₂)
    (hd : idemFieldDim C₁ e₁ = idemFieldDim C₂ e₂) (hm : idemMult e₁ = idemMult e₂)
    (ht : quadTag Q C₁ e₁ = quadTag Q C₂ e₂) :
    ∃ g, QPieceIso Q C₁ C₂ e₁ e₂ g := by
  have hnd' : KeyThm.T1.ClassNum.NondegOn (QuadraticMap.polarBilin Q) ⊤ :=
    fun u _ h => hnd.1 u fun w => h w trivial
  have n₁ := idemTag_ne_zero_of_adj hnd' he₁ a₁
  have n₂ := idemTag_ne_zero_of_adj hnd' he₂ a₂
  have hfst := congrArg Prod.fst ht
  rw [quadTag_fst, quadTag_fst] at hfst
  have l₁ := idemTag_lt (QuadraticMap.polarBilin Q) C₁ e₁
  by_cases h1 : idemTag (QuadraticMap.polarBilin Q) C₁ e₁ = 1
  · have h1' : idemTag (QuadraticMap.polarBilin Q) C₂ e₂ = 1 := hfst ▸ h1
    refine exists_qpieceIso_fixed_tag1 Q hnd h₁ h₂ c₁ c₂ he₁ he₂ a₁ a₂ hd hm h1 h1' ?_
    have := congrArg Prod.snd ht
    simpa [quadTag, h1, h1'] using this
  · have h2 : idemTag (QuadraticMap.polarBilin Q) C₁ e₁ = 2 := by omega
    exact exists_qpieceIso_fixed_tag2 Q hnd h₁ h₂ c₁ c₂ he₁ he₂ a₁ a₂ hd hm h2 (hfst ▸ h2)

include hnd in
/-- **At most two values of `quadZeroCount`** for tag-1 pieces of a given type `(d, m)`:
`Q|V_e = Tr ∘ Q_F` and `F`-quadratic forms of a given dimension have two isometry classes
(`FormsWitt.quadratic_two_classes`), with different zero counts. -/
theorem quad_fixed_two_values (d m : ℕ) :
    ∃ z₀ z₁ : ℕ, ∀ (C : Subalgebra K (Matrix ι ι K)), IsRedComm C → C ∈ ctr2a (isomQ Q) →
      ∀ e, IsPrimIdem C e → IsAdj (QuadraticMap.polarBilin Q) e e →
        idemTag (QuadraticMap.polarBilin Q) C e = 1 → idemFieldDim C e = d → idemMult e = m →
        quadZeroCount Q C e = z₀ ∨ quadZeroCount Q C e = z₁ := by
  obtain ⟨z₀, z₁, hz⟩ := quad_zero_two_values (Nat.card K ^ d) (m / d)
  refine ⟨z₀, z₁, fun C hC _ e he ha ht hd hm => ?_⟩
  obtain ⟨F, _, _, _, ρ, hd₁, hρ, hρ'⟩ := exists_fieldData hC he
  have hsa := idemTag_one_adj _ ht
  have hee : e * e = e := he.2.2.1
  haveI : Finite F := Module.finite_of_finite K
  letI : Module F (idemRange e) := Module.compHom (idemRange e) ρ.toRingHom
  have hsm : ∀ (c : F) (w : idemRange e), c • w = ρ c w := fun c w => rfl
  haveI : IsScalarTower K F (idemRange e) :=
    ⟨fun k c w => by rw [hsm, hsm, Algebra.smul_def, ← Algebra.smul_def, map_smul]; rfl⟩
  haveI : Module.Finite F (idemRange e) := Module.Finite.of_restrictScalars_finite K F _
  let QW : QuadraticForm K (idemRange e) := Q.comp (idemRange e).subtype
  have hew : ∀ w : idemRange e, e *ᵥ (w : ι → K) = w := by
    intro w
    obtain ⟨u, hu⟩ := w.2
    rw [← hu]
    simp [Matrix.mulVec_mulVec, hee]
  have hQ : ∀ (c : F) (x y : idemRange e),
      QuadraticMap.polar QW (c • x) y = QuadraticMap.polar QW x (c • y) := by
    intro c x y
    obtain ⟨X, hXC, hX⟩ := hρ' c
    have hp : ∀ x y : idemRange e, QuadraticMap.polar QW x y =
        QuadraticMap.polarBilin Q (x : ι → K) (y : ι → K) := by
      intro x y
      simp [QW, QuadraticMap.polar, QuadraticMap.comp_apply]
    rw [hp, hp, hsm, hsm, hX, hX]
    obtain ⟨u, hu⟩ := x.2
    obtain ⟨v, hv⟩ := y.2
    have := hsa X hXC u v
    simp only [Matrix.mulVecLin_apply] at hu hv
    rw [← hu, ← hv]
    exact this
  have hnd' : (QuadraticMap.polarBilin QW).Nondegenerate := by
    have hp : ∀ x y : idemRange e, QuadraticMap.polarBilin QW x y =
        QuadraticMap.polarBilin Q (x : ι → K) (y : ι → K) := by
      intro x y
      simp [QW, QuadraticMap.polar, QuadraticMap.comp_apply]
    refine ⟨fun x hx => Subtype.ext ?_, fun y hy => Subtype.ext ?_⟩
    · refine hnd.1 _ fun v => ?_
      have := hx ⟨e *ᵥ v, v, rfl⟩
      rw [hp] at this
      have h1 : QuadraticMap.polarBilin Q (x : ι → K) v =
          QuadraticMap.polarBilin Q (x : ι → K) (e *ᵥ v) := by
        conv_lhs => rw [← hew x]
        exact ha _ _
      rw [h1]; exact this
    · refine hnd.2 _ fun v => ?_
      have := hy ⟨e *ᵥ v, v, rfl⟩
      rw [hp] at this
      have h1 : QuadraticMap.polarBilin Q v (y : ι → K) =
          QuadraticMap.polarBilin Q (e *ᵥ v) (y : ι → K) := by
        conv_lhs => rw [← hew y]
        exact (ha v y).symm
      rw [h1]; exact this
  obtain ⟨QF, hQF1, hQF2, hQF3⟩ := exists_quadForm_trace (K := K) (F := F) QW hQ hnd'
  have key : ∀ w : idemRange e, QF w = 0 ↔ ∀ X ∈ C, Q (X *ᵥ (w : ι → K)) = 0 := by
    intro w
    rw [← hQF3]
    constructor
    · intro h X hX
      obtain ⟨c, hc⟩ := hρ X hX
      have := h c
      change Q ((ρ c w : idemRange e) : ι → K) = 0 at this
      rwa [hc] at this
    · intro h c
      obtain ⟨X, hX, hc⟩ := hρ' c
      change Q ((ρ c w : idemRange e) : ι → K) = 0
      rw [hc]; exact h X hX
  have hcount : quadZeroCount Q C e = Nat.card {w : idemRange e // QF w = 0} := by
    unfold quadZeroCount
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨x.1, ⟨x.1, by simpa using x.2.1⟩⟩, (key _).2 x.2.2⟩
        invFun := fun w => ⟨(w.1 : ι → K), hew w.1, (key _).1 w.2⟩
        left_inv := fun x => rfl
        right_inv := fun w => rfl }
  have hd' : Module.finrank K F = d := hd₁.trans hd
  have hdpos : 0 < d := by
    rw [← hd', ]; exact Module.finrank_pos
  have hmn : Module.finrank K F * Module.finrank F (idemRange e) = m := by
    rw [Module.finrank_mul_finrank, ← hm, idemMult_eq_finrank]
  have hn : Module.finrank F (idemRange e) = m / d := by
    rw [← hmn, hd', Nat.mul_div_cancel_left _ hdpos]
  have hF : Nat.card F = Nat.card K ^ d := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := F), hd']
  rw [hcount]
  exact hz F (idemRange e) hF hn QF hQF2

include hnd in
/-- **At most two values of `quadClassCount`** for tag-1 pieces of a given type `(d, m)`
(both counts are invariants of the `F`-isometry class of `Q_F`; two classes). -/
theorem quad_fixed_class_two_values (d m : ℕ) :
    ∃ z₀ z₁ : ℕ, ∀ (C : Subalgebra K (Matrix ι ι K)), IsRedComm C → C ∈ ctr2a (isomQ Q) →
      ∀ e, IsPrimIdem C e → IsAdj (QuadraticMap.polarBilin Q) e e →
        idemTag (QuadraticMap.polarBilin Q) C e = 1 → idemFieldDim C e = d → idemMult e = m →
        quadClassCount Q C e = z₀ ∨ quadClassCount Q C e = z₁ := by
  obtain ⟨z₀, z₁, hz⟩ := quad_zero_trace_two_values K d (m / d)
  refine ⟨z₀, z₁, fun C hC _ e he ha ht hd hm => ?_⟩
  obtain ⟨F, _, _, _, ρ, hd₁, hρ, hρ'⟩ := exists_fieldData hC he
  have hsa := idemTag_one_adj _ ht
  have hee : e * e = e := he.2.2.1
  haveI : Finite F := Module.finite_of_finite K
  letI : Module F (idemRange e) := Module.compHom (idemRange e) ρ.toRingHom
  have hsm : ∀ (c : F) (w : idemRange e), c • w = ρ c w := fun c w => rfl
  haveI : IsScalarTower K F (idemRange e) :=
    ⟨fun k c w => by rw [hsm, hsm, Algebra.smul_def, ← Algebra.smul_def, map_smul]; rfl⟩
  haveI : Module.Finite F (idemRange e) := Module.Finite.of_restrictScalars_finite K F _
  let QW : QuadraticForm K (idemRange e) := Q.comp (idemRange e).subtype
  have hew : ∀ w : idemRange e, e *ᵥ (w : ι → K) = w := by
    intro w
    obtain ⟨u, hu⟩ := w.2
    rw [← hu]
    simp [Matrix.mulVec_mulVec, hee]
  have hQ : ∀ (c : F) (x y : idemRange e),
      QuadraticMap.polar QW (c • x) y = QuadraticMap.polar QW x (c • y) := by
    intro c x y
    obtain ⟨X, hXC, hX⟩ := hρ' c
    have hp : ∀ x y : idemRange e, QuadraticMap.polar QW x y =
        QuadraticMap.polarBilin Q (x : ι → K) (y : ι → K) := by
      intro x y
      simp [QW, QuadraticMap.polar, QuadraticMap.comp_apply]
    rw [hp, hp, hsm, hsm, hX, hX]
    obtain ⟨u, hu⟩ := x.2
    obtain ⟨v, hv⟩ := y.2
    have := hsa X hXC u v
    simp only [Matrix.mulVecLin_apply] at hu hv
    rw [← hu, ← hv]
    exact this
  have hnd' : (QuadraticMap.polarBilin QW).Nondegenerate := by
    have hp : ∀ x y : idemRange e, QuadraticMap.polarBilin QW x y =
        QuadraticMap.polarBilin Q (x : ι → K) (y : ι → K) := by
      intro x y
      simp [QW, QuadraticMap.polar, QuadraticMap.comp_apply]
    refine ⟨fun x hx => Subtype.ext ?_, fun y hy => Subtype.ext ?_⟩
    · refine hnd.1 _ fun v => ?_
      have := hx ⟨e *ᵥ v, v, rfl⟩
      rw [hp] at this
      have h1 : QuadraticMap.polarBilin Q (x : ι → K) v =
          QuadraticMap.polarBilin Q (x : ι → K) (e *ᵥ v) := by
        conv_lhs => rw [← hew x]
        exact ha _ _
      rw [h1]; exact this
    · refine hnd.2 _ fun v => ?_
      have := hy ⟨e *ᵥ v, v, rfl⟩
      rw [hp] at this
      have h1 : QuadraticMap.polarBilin Q v (y : ι → K) =
          QuadraticMap.polarBilin Q (e *ᵥ v) (y : ι → K) := by
        conv_lhs => rw [← hew y]
        exact (ha v y).symm
      rw [h1]; exact this
  obtain ⟨QF, hQF1, hQF2, hQF3⟩ := exists_quadForm_trace (K := K) (F := F) QW hQ hnd'
  have key : ∀ w : idemRange e, QF w = 0 ↔ ∀ X ∈ C, Q (X *ᵥ (w : ι → K)) = 0 := by
    intro w
    rw [← hQF3]
    constructor
    · intro h X hX
      obtain ⟨c, hc⟩ := hρ X hX
      have := h c
      change Q ((ρ c w : idemRange e) : ι → K) = 0 at this
      rwa [hc] at this
    · intro h c
      obtain ⟨X, hX, hc⟩ := hρ' c
      change Q ((ρ c w : idemRange e) : ι → K) = 0
      rw [hc]; exact h X hX
  have hcount : quadZeroCount Q C e = Nat.card {w : idemRange e // QF w = 0} := by
    unfold quadZeroCount
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨x.1, ⟨x.1, by simpa using x.2.1⟩⟩, (key _).2 x.2.2⟩
        invFun := fun w => ⟨(w.1 : ι → K), hew w.1, (key _).1 w.2⟩
        left_inv := fun x => rfl
        right_inv := fun w => rfl }
  have hd' : Module.finrank K F = d := hd₁.trans hd
  have hdpos : 0 < d := by
    rw [← hd', ]; exact Module.finrank_pos
  have hmn : Module.finrank K F * Module.finrank F (idemRange e) = m := by
    rw [Module.finrank_mul_finrank, ← hm, idemMult_eq_finrank]
  have hn : Module.finrank F (idemRange e) = m / d := by
    rw [← hmn, hd', Nat.mul_div_cancel_left _ hdpos]
  have hcount1 : quadOneCount Q e = Nat.card {w : idemRange e // Algebra.trace K F (QF w) = 1} := by
    unfold quadOneCount
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨x.1, ⟨x.1, by simpa using x.2.1⟩⟩, by
          rw [hQF1]; exact x.2.2⟩
        invFun := fun w => ⟨(w.1 : ι → K), hew w.1, by
          have := hQF1 w.1
          rw [w.2] at this
          exact this.symm⟩
        left_inv := fun x => rfl
        right_inv := fun w => rfl }
  have : quadClassCount Q C e = zeroTraceCount K QF := by
    unfold quadClassCount zeroTraceCount
    rw [hcount, hcount1]
  rw [this]
  exact hz F (idemRange e) hd' hn QF hQF2

end Pieces

end NikolovSegal.MS.Forms

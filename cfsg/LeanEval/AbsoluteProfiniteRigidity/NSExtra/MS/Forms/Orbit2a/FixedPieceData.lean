module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.StarIdem
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FixedPieceAbs

/-!
# O2a: the field data of a self-adjoint primitive idempotent

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3 (pieces `V_e = e V` of the isotypic decomposition
for a primitive idempotent `e` of `C = commCenter H`).

For a primitive idempotent `e` of a commutative reduced `C`, the algebra `e C` is a finite field
`F` acting on `eV` (`ρ : F →ₐ[K] End_K (eV)`, `exists_fieldData`); if `e = e*` and `C` is
`*`-stable, the adjoint is a field involution `τ` of `F` extending `σ` (`exists_adjInvol`), and
`B|_{eV}` is nondegenerate alternating/hermitian (`formOn_nondeg`) with
`B (ρ c x) y = B x (ρ (τ c) y)`.  These are the inputs of `exists_isom_semilinear` (in
`FixedPieceAbs`), used for `exists_pieceIso_fixed`.  A finite field has at most one nontrivial
involution (`ringEquiv_invol_unique`), so finite fields of the same degree with involutions of the
same kind are isomorphic compatibly with the involutions (`exists_algEquiv_comm_invol`).

## References

* N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. 165 (2007).
* P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups*, Chapter 4
  (structure of `*`-stable commutative semisimple subalgebras).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]
  {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-- `e V`. -/
def idemRange (e : Matrix ι ι K) : Submodule K (ι → K) := LinearMap.range (Matrix.mulVecLin e)

/-- `B` restricted to `e V`. -/
def formOn (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (e : Matrix ι ι K) :
    idemRange e →ₗ[K] idemRange e →ₛₗ[σ] K :=
  B.domRestrict₁₂ (idemRange e) (idemRange e)

/-- Evaluating `formOn B e` on `x, y ∈ eV` is evaluating `B` on their underlying vectors. -/
theorem formOn_apply (e : Matrix ι ι K) (x y : idemRange e) : formOn B e x y = B x y := rfl

/-- `idemMult e` is the `K`-dimension of `eV` (by definition). -/
theorem idemMult_eq_finrank (e : Matrix ι ι K) :
    idemMult e = Module.finrank K (idemRange e) := rfl

/-- General fact: in a finite ring (here `Matrix ι ι K` over a finite field), every element `x` has a
positive power `x ^ k` that is idempotent. -/
theorem exists_idem_pow (x : Matrix ι ι K) : ∃ k, 1 ≤ k ∧ x ^ k * x ^ k = x ^ k := by
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => x ^ k)
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have key : ∀ j, m ≤ j → ∀ s, x ^ j = x ^ (j + s * (d + 1)) := by
    intro j hj s
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h' : x ^ (m + (d + 1)) = x ^ m := h.symm
      calc x ^ (m + t) = x ^ (m + t + s * (d + 1)) := ih
        _ = x ^ t * x ^ m * x ^ (s * (d + 1)) := by rw [← pow_add, ← pow_add]; ring_nf
        _ = x ^ t * x ^ (m + (d + 1)) * x ^ (s * (d + 1)) := by rw [h']
        _ = x ^ (m + t + (s + 1) * (d + 1)) := by
          rw [← pow_add, ← pow_add]; ring_nf
  refine ⟨(d + 1) * (m + 1), by nlinarith, ?_⟩
  rw [← pow_add]
  have := key ((d + 1) * (m + 1)) (by nlinarith) (m + 1)
  rw [this]; ring_nf

/-- Restriction of `C` to `eV`. -/
noncomputable def idemRestrict (C : Subalgebra K (Matrix ι ι K)) (hC : ∀ X ∈ C, ∀ Y ∈ C, X * Y = Y * X)
    {e : Matrix ι ι K} (he : e ∈ C) : C →ₐ[K] Module.End K (idemRange e) :=
  have hmem : ∀ (x : C) (w : idemRange e), x.1 *ᵥ (w : ι → K) ∈ idemRange e := by
    rintro x ⟨_, u, rfl⟩
    refine ⟨x.1 *ᵥ u, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [hC _ he _ x.2]
  { toFun := fun x => (Matrix.mulVecLin x.1).restrict (fun w hw => hmem x ⟨w, hw⟩)
    map_one' := LinearMap.ext fun w => Subtype.ext (Matrix.one_mulVec _)
    map_mul' := fun x y => LinearMap.ext fun w => Subtype.ext
      (Matrix.mulVec_mulVec (w : ι → K) x.1 y.1).symm
    map_zero' := LinearMap.ext fun w => Subtype.ext (Matrix.zero_mulVec _)
    map_add' := fun x y => LinearMap.ext fun w => Subtype.ext (Matrix.add_mulVec _ _ _)
    commutes' := fun a => LinearMap.ext fun w => Subtype.ext (by
      show (algebraMap K (Matrix ι ι K) a) *ᵥ (w : ι → K) = _
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl) }

/-- `idemRestrict C hC he x` acts on `w ∈ eV` as the matrix `x.1` does. -/
theorem idemRestrict_apply (C : Subalgebra K (Matrix ι ι K)) (hC : ∀ X ∈ C, ∀ Y ∈ C, X * Y = Y * X)
    {e : Matrix ι ι K} (he : e ∈ C) (x : C) (w : idemRange e) :
    ((idemRestrict C hC he x w : idemRange e) : ι → K) = x.1 *ᵥ (w : ι → K) := rfl

/-- **The residue field.**  For a primitive idempotent `e` of a commutative reduced `C`, there is a
finite field `F` of `K`-dimension `idemFieldDim C e` acting on `eV` by `ρ`, with image exactly
`C|_{eV}`. -/
theorem exists_fieldData {C : Subalgebra K (Matrix ι ι K)} (hC : IsRedComm C) {e : Matrix ι ι K}
    (he : IsPrimIdem C e) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Module.Finite K F)
      (ρ : F →ₐ[K] Module.End K (idemRange e)),
      Module.finrank K F = idemFieldDim C e ∧
      (∀ x ∈ C, ∃ c, ∀ w, (ρ c w : ι → K) = x *ᵥ (w : ι → K)) ∧
      (∀ c, ∃ x ∈ C, ∀ w, (ρ c w : ι → K) = x *ᵥ (w : ι → K)) := by
  obtain ⟨heC, hne, hee, hprim⟩ := he
  have hcomm := hC.1
  set r := idemRestrict C hcomm heC with hr
  have hrapp : ∀ (x : C) (u : ι → K), ((r x ⟨e *ᵥ u, u, rfl⟩ : idemRange e) : ι → K) =
      x.1 *ᵥ (e *ᵥ u) := fun x u => rfl
  have hr0 : ∀ x : C, r x = 0 ↔ x.1 * e = 0 := by
    intro x
    constructor
    · intro h
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro u
      have := congrArg (fun g : Module.End K (idemRange e) => (g ⟨e *ᵥ u, u, rfl⟩ : ι → K)) h
      simp only [hrapp, LinearMap.zero_apply, Submodule.coe_zero] at this
      simpa [Matrix.mulVec_mulVec] using this
    · intro h
      apply LinearMap.ext
      rintro ⟨_, u, rfl⟩
      apply Subtype.ext
      have : x.1 *ᵥ (e *ᵥ u) = 0 := by rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
      exact this
  have hr1 : ∀ x : C, (∀ u, x.1 *ᵥ (e *ᵥ u) = e *ᵥ u) → r x = 1 := by
    intro x h
    apply LinearMap.ext
    rintro ⟨_, u, rfl⟩
    exact Subtype.ext (h u)
  have hinv : ∀ x : C, r x ≠ 0 → ∃ y : C, r y * r x = 1 := by
    intro x hx
    rw [Ne, hr0] at hx
    obtain ⟨k, hk, hkk⟩ := exists_idem_pow x.1
    have hxk : x.1 ^ k ∈ C := C.pow_mem x.2 k
    have hf : e * x.1 ^ k ∈ C := C.mul_mem heC hxk
    have hff : (e * x.1 ^ k) * (e * x.1 ^ k) = e * x.1 ^ k := by
      calc (e * x.1 ^ k) * (e * x.1 ^ k) = (e * e) * (x.1 ^ k * x.1 ^ k) := by
            rw [mul_assoc, ← mul_assoc (x.1 ^ k), hcomm _ hxk _ heC]; noncomm_ring
        _ = _ := by rw [hee, hkk]
    have hef : e * (e * x.1 ^ k) = e * x.1 ^ k := by rw [← mul_assoc, hee]
    have hcase := hprim _ hf hff
    rw [hef] at hcase
    have hfe : e * x.1 ^ k = e := by
      rcases hcase with h0 | h0
      · exfalso
        apply hx
        apply hC.2 _ (C.mul_mem x.2 heC) k
        have hcx : x.1 * e = e * x.1 := hcomm _ x.2 _ heC
        have hpow : ∀ n, (e * x.1) ^ (n + 1) = e * x.1 ^ (n + 1) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, ih, pow_succ x.1 (n + 1)]
            calc e * x.1 ^ (n + 1) * (e * x.1) = e * (x.1 ^ (n + 1) * e) * x.1 := by noncomm_ring
              _ = e * (e * x.1 ^ (n + 1)) * x.1 := by
                rw [hcomm _ (C.pow_mem x.2 _) _ heC]
              _ = e * x.1 ^ (n + 1) * x.1 := by rw [← mul_assoc e e, hee]
              _ = _ := by noncomm_ring
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [hcx, hpow, h0]
      · exact h0
    refine ⟨⟨x.1 ^ (k - 1), C.pow_mem x.2 _⟩, ?_⟩
    rw [← map_mul]
    apply hr1
    intro u
    have hmul : x.1 ^ (k - 1) * x.1 = x.1 ^ k := by
      rw [← pow_succ]; congr 1; omega
    show (x.1 ^ (k - 1) * x.1) *ᵥ (e *ᵥ u) = _
    rw [hmul, Matrix.mulVec_mulVec, hcomm _ hxk _ heC, hfe]
  have hrc : ∀ a b : C, r a * r b = r b * r a := fun a b => by
    rw [← map_mul, ← map_mul]; congr 1; exact Subtype.ext (hcomm _ a.2 _ b.2)
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra K (Module.End K (idemRange e)), A = r.range := ⟨_, rfl⟩
  have hmemA : ∀ z, z ∈ A ↔ ∃ x : C, r x = z := fun z => by
    rw [hA]; simp [AlgHom.mem_range]
  have hfield : IsField A := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨1, 0, ?_⟩
      intro h
      have h1 : (1 : Module.End K (idemRange e)) = 0 := congrArg Subtype.val h
      have h2 : r 1 = 0 := by rw [map_one]; exact h1
      rw [hr0] at h2
      simp at h2
      exact hne h2
    · rintro ⟨_, ha⟩ ⟨_, hb⟩
      obtain ⟨a, rfl⟩ := (hmemA _).1 ha
      obtain ⟨b, rfl⟩ := (hmemA _).1 hb
      exact Subtype.ext (hrc a b)
    · rintro ⟨_, ha⟩ h
      obtain ⟨a, rfl⟩ := (hmemA _).1 ha
      obtain ⟨y, hy⟩ := hinv a (fun h0 => h (Subtype.ext h0))
      refine ⟨⟨r y, (hmemA _).2 ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
      show r a * r y = 1
      rw [hrc]; exact hy
  letI : Ring A := @Subalgebra.toRing K (Module.End K (idemRange e)) _ _ _ A
  letI : Field A := IsField.toField hfield
  have hfin : Module.Finite K A :=
    Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
  have hrange : Subalgebra.toSubmodule A = LinearMap.range r.toLinearMap := by
    ext z; simp [hA, AlgHom.mem_range]
  refine ⟨A, this, inferInstance, hfin, A.val, ?_, ?_, ?_⟩
  · let f1 : Subalgebra.toSubmodule C →ₗ[K] Module.End K (idemRange e) :=
      { toFun := fun x => r ⟨x.1, x.2⟩
        map_add' := fun x y => map_add r (⟨x.1, x.2⟩ : C) ⟨y.1, y.2⟩
        map_smul' := fun c x => map_smul r c (⟨x.1, x.2⟩ : C) }
    let f2 : Subalgebra.toSubmodule C →ₗ[K] Matrix ι ι K :=
      (LinearMap.mulLeft K e).domRestrict (Subalgebra.toSubmodule C)
    have hker : LinearMap.ker f1 = LinearMap.ker f2 := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      have e1 : f1 x = r ⟨x.1, x.2⟩ := rfl
      have e2 : f2 x = e * x.1 := rfl
      rw [e1, e2, hr0]
      show x.1 * e = 0 ↔ _
      rw [hcomm _ x.2 _ heC]
    have h1 := LinearMap.finrank_range_add_finrank_ker (V₂ := Module.End K (idemRange e)) f1
    have h2 := LinearMap.finrank_range_add_finrank_ker f2
    rw [hker] at h1
    have h3 : Module.finrank K A = Module.finrank K (LinearMap.range f1) := by
      have : Subalgebra.toSubmodule A = LinearMap.range f1 := by
        ext z
        rw [hrange]
        simp [f1, AlgHom.mem_range]
      rw [← this]; rfl
    have h4 : idemFieldDim C e = Module.finrank K (LinearMap.range f2) := by
      unfold idemFieldDim
      rw [LinearMap.range_domRestrict]
    rw [h3, h4]
    omega
  · intro x hx
    exact ⟨⟨r ⟨x, hx⟩, (hmemA _).2 ⟨⟨x, hx⟩, rfl⟩⟩, fun w => rfl⟩
  · rintro ⟨_, hc⟩
    obtain ⟨a, rfl⟩ := (hmemA _).1 hc
    exact ⟨a.1, a.2, fun w => rfl⟩

/-- `B|_{eV}` is nondegenerate for a self-adjoint idempotent `e` and `ε`-symmetric `B`. -/
theorem formOn_nondeg_symm (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {e : Matrix ι ι K} (hee : e * e = e) (a : IsAdj B e e) :
    (formOn B e).Nondegenerate := by
  have hew : ∀ w : idemRange e, e *ᵥ (w : ι → K) = w := by
    intro w
    obtain ⟨u, hu⟩ := w.2
    rw [← hu]
    simp [Matrix.mulVec_mulVec, hee]
  obtain ⟨ε, hε⟩ := hB
  have left : ∀ x : idemRange e, (∀ y : idemRange e, formOn B e x y = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    refine hnd x trivial fun v _ => ?_
    have h1 : B (x : ι → K) v = B (x : ι → K) (e *ᵥ v) := by
      rw [← hew x, a, hew x]
    rw [h1]
    exact hx ⟨e *ᵥ v, v, rfl⟩
  refine ⟨fun x hx => left x hx, fun y hy => ?_⟩
  apply left
  intro x
  have := hε.symm (x : ι → K) (y : ι → K)
  have h0 : formOn B e x y = 0 := hy x
  rw [formOn_apply] at h0
  rw [formOn_apply, this, h0]; simp

/-- `B|_{eV}` is nondegenerate alternating/hermitian for a self-adjoint idempotent `e`. -/
theorem formOn_nondeg (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {e : Matrix ι ι K} (hee : e * e = e) (a : IsAdj B e e) :
    (formOn B e).Nondegenerate ∧ IsAltOrHermOn σ (formOn B e) := by
  refine ⟨formOn_nondeg_symm hB.isSymmForm hnd hee a, ?_⟩
  rcases hB with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, fun u => h2 _⟩
  · exact Or.inr ⟨h1, h2, fun u v => h3 _ _⟩

/-- `c'` is the adjoint of `c` for the action `ρ` on `eV` with respect to `B|_{eV}`. -/
def AdjPair (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (e : Matrix ι ι K) {F : Type} [Field F]
    [Algebra K F] (ρ : F →ₐ[K] Module.End K (idemRange e)) (c c' : F) : Prop :=
  ∀ x y, formOn B e (ρ c x) y = formOn B e x (ρ c' y)

section AdjPair

variable {e : Matrix ι ι K} {F : Type} [Field F] [Algebra K F]
  {ρ : F →ₐ[K] Module.End K (idemRange e)} {c d c₁ d₁ c₂ : F}

/-- For nondegenerate `B|_{eV}` and faithful `ρ`, the adjoint `c'` of `c` is unique. -/
theorem AdjPair.unique (hn : (formOn B e).Nondegenerate) (hρ : Function.Injective ρ)
    (h₁ : AdjPair B e ρ c c₁) (h₂ : AdjPair B e ρ c c₂) : c₁ = c₂ := by
  apply hρ
  apply LinearMap.ext
  intro y
  have := hn.2 (ρ c₁ y - ρ c₂ y) (fun x => by rw [map_sub, ← h₁, ← h₂, sub_self])
  exact sub_eq_zero.1 this

/-- Adjoints are additive: if `c₁, d₁` are adjoints of `c, d` then `c₁ + d₁` is an adjoint of `c + d`. -/
theorem AdjPair.add (h₁ : AdjPair B e ρ c c₁) (h₂ : AdjPair B e ρ d d₁) :
    AdjPair B e ρ (c + d) (c₁ + d₁) := by
  intro x y
  simp only [map_add, LinearMap.add_apply, h₁ x y, h₂ x y]

/-- Adjoints are multiplicative (the field is commutative): `c₁ * d₁` is an adjoint of `c * d`. -/
theorem AdjPair.mul (h₁ : AdjPair B e ρ c c₁) (h₂ : AdjPair B e ρ d d₁) :
    AdjPair B e ρ (c * d) (c₁ * d₁) := by
  intro x y
  rw [map_mul, Module.End.mul_apply, h₁, h₂, mul_comm c₁ d₁, map_mul, Module.End.mul_apply]

/-- `1` is its own adjoint. -/
theorem AdjPair.one : AdjPair B e ρ 1 1 := by
  intro x y; simp

/-- `0` is its own adjoint. -/
theorem AdjPair.zero : AdjPair B e ρ 0 0 := by
  intro x y; simp

/-- For an `ε`-symmetric form, adjointness of field elements is symmetric: if `c₁` is an adjoint of
`c` then `c` is an adjoint of `c₁`. -/
theorem AdjPair.symm {ε : K} (hs : SymmData B ε) (h : AdjPair B e ρ c c₁) :
    AdjPair B e ρ c₁ c := by
  intro x y
  have k : ∀ u v : idemRange e, formOn B e v u = ε * σ (formOn B e u v) := fun u v => hs.symm u v
  rw [k y (ρ c₁ x), ← h y x, k x (ρ c y), map_mul, hs.invol]
  linear_combination (formOn B e x (ρ c y)) * hs.eps

end AdjPair

/-- **The adjoint involution of `F`.** -/
theorem exists_adjInvol (hB : IsSymmForm B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {C : Subalgebra K (Matrix ι ι K)} (hC : IsRedComm C) (s : IsStarStable B C)
    {e : Matrix ι ι K} (he : IsPrimIdem C e) (a : IsAdj B e e)
    {F : Type} [Field F] [Algebra K F] (ρ : F →ₐ[K] Module.End K (idemRange e))
    (h1 : ∀ x ∈ C, ∃ c, ∀ w, (ρ c w : ι → K) = x *ᵥ (w : ι → K))
    (h2 : ∀ c, ∃ x ∈ C, ∀ w, (ρ c w : ι → K) = x *ᵥ (w : ι → K)) :
    ∃ τ : F →+* F, (∀ c, τ (τ c) = c) ∧
      (∀ a : K, τ (algebraMap K F a) = algebraMap K F (σ a)) ∧
      (∀ c x y, formOn B e (ρ c x) y = formOn B e x (ρ (τ c) y)) ∧
      (τ = RingHom.id F ↔ ∀ x ∈ C, ∀ u v,
        B (x *ᵥ (e *ᵥ u)) (e *ᵥ v) = B (e *ᵥ u) (x *ᵥ (e *ᵥ v))) := by
  obtain ⟨ε, hε⟩ := hB
  have hee : e * e = e := he.2.2.1
  have hn := formOn_nondeg_symm ⟨ε, hε⟩ hnd hee a
  have hew : ∀ w : idemRange e, e *ᵥ (w : ι → K) = w := by
    intro w
    obtain ⟨u, hu⟩ := w.2
    rw [← hu]
    simp [Matrix.mulVec_mulVec, hee]
  have hρ : Function.Injective ρ := by
    have : Nontrivial (idemRange e) := by
      have : ∃ u, e *ᵥ u ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply he.2.1
        apply matrix_eq_of_mulVec_eq
        intro v
        simpa using hcon v
      obtain ⟨u, hu⟩ := this
      exact ⟨⟨⟨e *ᵥ u, u, rfl⟩, 0, fun h => hu (congrArg Subtype.val h)⟩⟩
    exact (RingHom.injective ρ.toRingHom)
  have hex : ∀ c, ∃ c', AdjPair B e ρ c c' := by
    intro c
    obtain ⟨x, hxC, hx⟩ := h2 c
    obtain ⟨y, hyC, hy⟩ := s x hxC
    obtain ⟨c', hc'⟩ := h1 (e * y * e) (C.mul_mem (C.mul_mem he.1 hyC) he.1)
    refine ⟨c', fun w w2 => ?_⟩
    rw [formOn_apply, formOn_apply, hx w, hy, hc' w2]
    calc B (w : ι → K) (y *ᵥ (w2 : ι → K)) = B (e *ᵥ (w : ι → K)) (y *ᵥ (w2 : ι → K)) := by
          rw [hew]
      _ = B (w : ι → K) (e *ᵥ (y *ᵥ (w2 : ι → K))) := a _ _
      _ = B (w : ι → K) ((e * y * e) *ᵥ (w2 : ι → K)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hew]
  choose τ0 hτ0 using hex
  obtain ⟨τ, hτ⟩ : ∃ τ : F →+* F, ∀ c, AdjPair B e ρ c (τ c) :=
    ⟨{ toFun := τ0
       map_one' := AdjPair.unique hn hρ (hτ0 1) AdjPair.one
       map_mul' := fun c d => AdjPair.unique hn hρ (hτ0 (c * d)) ((hτ0 c).mul (hτ0 d))
       map_zero' := AdjPair.unique hn hρ (hτ0 0) AdjPair.zero
       map_add' := fun c d => AdjPair.unique hn hρ (hτ0 (c + d)) ((hτ0 c).add (hτ0 d)) }, hτ0⟩
  refine ⟨τ, fun c => ?_, fun r => ?_, hτ, ?_⟩
  · exact AdjPair.unique hn hρ ((hτ c).symm hε) (hτ (τ c)) |>.symm
  · apply AdjPair.unique hn hρ (hτ _)
    intro x y
    have hs : ∀ r : K, ρ (algebraMap K F r) = r • (1 : Module.End K (idemRange e)) := by
      intro r; simp [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [hs, hs]
    simp [formOn_apply, hε.invol]
  · constructor
    · intro hid x hx u v
      obtain ⟨c, hc⟩ := h1 x hx
      have := hτ c ⟨e *ᵥ u, u, rfl⟩ ⟨e *ᵥ v, v, rfl⟩
      rw [hid, RingHom.id_apply, formOn_apply, formOn_apply] at this
      simpa [hc] using this
    · intro hx
      ext c
      obtain ⟨x, hxC, hxc⟩ := h2 c
      apply AdjPair.unique hn hρ (hτ c)
      change AdjPair B e ρ c c
      intro w w2
      obtain ⟨u, hu⟩ := w.2
      obtain ⟨v, hv⟩ := w2.2
      have := hx x hxC u v
      rw [formOn_apply, formOn_apply, hxc, hxc]
      simp only [Matrix.mulVecLin_apply] at hu hv
      rw [← hu, ← hv]
      simpa using this
      
/-- A nonzero self-adjoint idempotent has tag `≠ 0` (`eV` is not totally isotropic). -/
theorem idemTag_ne_zero_of_adj (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {C : Subalgebra K (Matrix ι ι K)} {e : Matrix ι ι K} (he : IsPrimIdem C e) (a : IsAdj B e e) :
    idemTag B C e ≠ 0 := by
  intro h
  unfold idemTag at h
  split_ifs at h with h0
  apply he.2.1
  apply matrix_eq_of_mulVec_eq
  intro u
  have hee : e * e = e := he.2.2.1
  rw [Matrix.zero_mulVec]
  refine hnd _ trivial fun w _ => ?_
  have : e *ᵥ u = e *ᵥ (e *ᵥ u) := by rw [Matrix.mulVec_mulVec, hee]
  calc B (e *ᵥ u) w = B (e *ᵥ (e *ᵥ u)) w := by rw [← this]
    _ = B (e *ᵥ u) (e *ᵥ w) := a _ _
    _ = 0 := h0 u w

/-- A ring automorphism of a finite field, as a `ZMod p`-algebra automorphism. -/
noncomputable def ringEquivToGal (L : Type) [Field L] (a : L ≃+* L) :
    letI := ZMod.algebra L (ringChar L); L ≃ₐ[ZMod (ringChar L)] L :=
  letI := ZMod.algebra L (ringChar L)
  AlgEquiv.ofRingEquiv (f := a) (fun x => by
    have := RingHom.ext_zmod ((a : L →+* L).comp (algebraMap (ZMod (ringChar L)) L))
      (algebraMap (ZMod (ringChar L)) L)
    exact congrArg (fun g => g x) this)

/-- An involutive ring endomorphism as a ring automorphism. -/
def invEquiv {L : Type} [Field L] (τ : L →+* L) (h : ∀ c, τ (τ c) = c) : L ≃+* L where
  toFun := τ
  invFun := τ
  left_inv := h
  right_inv := h
  map_mul' := map_mul τ
  map_add' := map_add τ

/-- A finite field has at most one nontrivial involutive ring automorphism. -/
theorem ringEquiv_invol_unique {L : Type} [Field L] [Finite L] (a b : L ≃+* L)
    (ha : ∀ c, a (a c) = c) (hb : ∀ c, b (b c) = c) (ha1 : a ≠ RingEquiv.refl L)
    (hb1 : b ≠ RingEquiv.refl L) : a = b := by
  classical
  letI := ZMod.algebra L (ringChar L)
  have := Fintype.ofFinite L
  haveI : Fact (ringChar L).Prime := ⟨CharP.char_is_prime L (ringChar L)⟩
  by_contra hab
  have : Fintype (L ≃ₐ[ZMod (ringChar L)] L) := Fintype.ofFinite _
  let A := ringEquivToGal L a
  let B := ringEquivToGal L b
  have hA2 : A ^ 2 = 1 := by ext c; simpa [A, ringEquivToGal, pow_two] using ha c
  have hB2 : B ^ 2 = 1 := by ext c; simpa [B, ringEquivToGal, pow_two] using hb c
  have hA1 : A ≠ 1 := fun h => ha1 (by ext c; simpa [A, ringEquivToGal] using congrArg (fun g => g c) h)
  have hB1 : B ≠ 1 := fun h => hb1 (by ext c; simpa [B, ringEquivToGal] using congrArg (fun g => g c) h)
  have hAB : A ≠ B := fun h => hab (by ext c; simpa [A, B, ringEquivToGal] using congrArg (fun g => g c) h)
  have hle := IsCyclic.card_pow_eq_one_le (α := L ≃ₐ[ZMod (ringChar L)] L) (n := 2) (by norm_num)
  have hsub : ({1, A, B} : Finset _) ⊆ Finset.univ.filter (fun g : L ≃ₐ[ZMod (ringChar L)] L => g ^ 2 = 1) := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;> simp [*]
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hA1.symm, hB1.symm]),
    Finset.card_pair hAB] at this
  omega

/-- Finite fields of the same degree with involutions (both trivial or both nontrivial, extending
`σ`) are `K`-isomorphic by an isomorphism commuting with the involutions: a nontrivial
involution of a finite field `F` is `x ↦ x ^ r`, `r ^ 2 = |F|`, hence intrinsic. -/
theorem exists_algEquiv_comm_invol {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra K F₁]
    [Algebra K F₂] [Module.Finite K F₁] [Module.Finite K F₂]
    (τ₁ : F₁ →+* F₁) (τ₂ : F₂ →+* F₂) (h₁ : ∀ c, τ₁ (τ₁ c) = c) (h₂ : ∀ c, τ₂ (τ₂ c) = c)
    (hd : Module.finrank K F₁ = Module.finrank K F₂) (ht : τ₁ = RingHom.id F₁ ↔ τ₂ = RingHom.id F₂) :
    ∃ ψ : F₁ ≃ₐ[K] F₂, ∀ c, ψ (τ₁ c) = τ₂ (ψ c) := by
  classical
  have : Finite F₁ := Module.finite_of_finite K
  refine ⟨finiteFieldAlgEquiv K F₁ F₂ hd, fun c => ?_⟩
  set ψ := finiteFieldAlgEquiv K F₁ F₂ hd
  by_cases h : τ₁ = RingHom.id F₁
  · have h' := ht.1 h
    subst h h'
    simp
  · have h' : τ₂ ≠ RingHom.id F₂ := fun x => h (ht.2 x)
    let a : F₁ ≃+* F₁ := invEquiv τ₁ h₁
    let b : F₁ ≃+* F₁ := ((ψ : F₁ ≃+* F₂).trans
      (invEquiv τ₂ h₂)).trans (ψ : F₁ ≃+* F₂).symm
    have key := ringEquiv_invol_unique a b h₁ (fun x => by simp [b, invEquiv, h₂]) 
      (fun e => h (by ext x; simpa [a, invEquiv] using congrArg (fun g => g x) e))
      (fun e => h' (by
        ext x
        have := congrArg (fun g => ψ (g (ψ.symm x))) e
        simpa [b, invEquiv] using this))
    have := congrArg (fun g => ψ (g c)) key
    simpa [a, b, invEquiv] using this

end NikolovSegal.MS.Forms

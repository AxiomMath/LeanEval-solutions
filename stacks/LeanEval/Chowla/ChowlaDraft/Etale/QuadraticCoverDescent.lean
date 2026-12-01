module

public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Trace.Basic
public import StacksFrontier.AlgebraicGeometry.Discriminant.DiscriminantIdeal
public import StacksFrontier.Algebra.Module.Projective.Invertible

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Descent of the quadratic cover `y² = g`

If the double cover `S[y]/(y² - g)` of `S` is the base change of a finite étale algebra `B` over a
domain `A ⊆ S` (`2` invertible in `A`) all of whose invertible modules are free, then
`g = s² · h` with `h` a unit of `A`.
-/

@[expose] public section

universe u

open scoped TensorProduct

namespace ChowlaDraft.QuadraticCover

section Coordinates

variable {S : Type u} [CommRing S] (g : Sˣ)

open Polynomial

local notation "𝕪" => AdjoinRoot.root (poly (g : S))

/-- The quadratic algebra `S[√g]` is a free `S`-module. -/
instance : Module.Free S (Ring (g : S)) :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' (monic_poly (g : S))).basis

/-- The polynomial `X² - g` has degree `2`. -/
lemma natDegree_poly' [Nontrivial S] : (poly (g : S)).natDegree = 2 :=
  natDegree_X_pow_sub_C

/-- `S[√g]` has rank `2` over `S`. -/
lemma finrank_ring [Nontrivial S] : Module.finrank S (Ring (g : S)) = 2 := by
  rw [(AdjoinRoot.powerBasis' (monic_poly (g : S))).finrank]
  rw [AdjoinRoot.powerBasis'_dim, natDegree_poly']

/-- Every element of `S[√g]` has coordinates `x = s + t √g` with `s, t ∈ S`. -/
lemma exists_coord [Nontrivial S] (x : Ring (g : S)) :
    ∃ s t : S, x = algebraMap S _ s + t • 𝕪 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  have hdeg : (f %ₘ poly (g : S)).natDegree ≤ 1 := by
    have := Polynomial.natDegree_modByMonic_lt f (monic_poly (g : S)) (by
      intro h; have := natDegree_poly' g; rw [h] at this; simp at this)
    have h2 := natDegree_poly' g
    omega
  have hf : AdjoinRoot.mk (poly (g : S)) f = AdjoinRoot.mk (poly (g : S)) (f %ₘ poly (g : S)) := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨f /ₘ poly (g : S), ?_⟩
    have := Polynomial.modByMonic_add_div f (poly (g : S))
    linear_combination this.symm
  refine ⟨(f %ₘ poly (g : S)).coeff 0, (f %ₘ poly (g : S)).coeff 1, ?_⟩
  have hq := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  rw [hf]
  conv_lhs => rw [hq]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def,
    AdjoinRoot.algebraMap_eq]
  rw [add_comm, mul_comm]

/-- The sign automorphism `y ↦ -y` of `S[y]/(y²-g)`. -/
noncomputable def signEquiv : Ring (g : S) ≃ₐ[S] Ring (g : S) :=
  AlgEquiv.ofAlgHom (signAut (G := (g : S)) 1) (signAut 1)
    (by rw [← signAut_add, show (1 + 1 : ZMod 2) = 0 from rfl, signAut_zero])
    (by rw [← signAut_add, show (1 + 1 : ZMod 2) = 0 from rfl, signAut_zero])

/-- The trace of the root `√g` in `S[√g]` vanishes when `2` is a unit. -/
lemma trace_root [Nontrivial S] (h2 : IsUnit (2 : S)) :
    Algebra.trace S (Ring (g : S)) 𝕪 = 0 := by
  have h := Algebra.trace_eq_of_algEquiv (signEquiv g) 𝕪
  have e : signEquiv g 𝕪 = -𝕪 := by
    change signAut (G := (g : S)) 1 𝕪 = _
    rw [signAut_root]; simp [signRoot, show (1 : ZMod 2) ≠ 0 from by decide]
  rw [e, map_neg] at h
  have : (2 : S) * Algebra.trace S (Ring (g : S)) 𝕪 = 0 := by linear_combination -h
  exact (h2.mul_right_eq_zero).mp this

/-- The trace of `s + t √g` is `2 s`. -/
lemma trace_coord [Nontrivial S] (h2 : IsUnit (2 : S)) (s t : S) :
    Algebra.trace S (Ring (g : S)) (algebraMap S _ s + t • 𝕪) = 2 * s := by
  rw [map_add, map_smul, trace_root g h2, Algebra.trace_algebraMap, finrank_ring]
  simp [two_mul]

end Coordinates

section RingR

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] (g : Sˣ)
  (e : Ring (g : S) ≃ₐ[S] R)

/-- Coordinates `x = s + t e(√g)` for an algebra `R` isomorphic to `S[√g]` via `e`. -/
lemma exists_coord_R [Nontrivial S] (x : R) :
    ∃ s t : S, x = algebraMap S R s + t • e (AdjoinRoot.root (poly (g : S))) := by
  obtain ⟨s, t, h⟩ := exists_coord g (e.symm x)
  refine ⟨s, t, ?_⟩
  have := congrArg e h
  simpa [← AdjoinRoot.algebraMap_eq] using this

/-- The trace of `s + t e(√g)` in `R` is `2 s`. -/
lemma trace_coord_R [Nontrivial S] (h2 : IsUnit (2 : S)) (s t : S) :
    Algebra.trace S R (algebraMap S R s + t • e (AdjoinRoot.root (poly (g : S)))) = 2 * s := by
  rw [← trace_coord g h2 s t, ← Algebra.trace_eq_of_algEquiv e]
  simp [← AdjoinRoot.algebraMap_eq]

/-- The image of the root squares to the image of `g` in `R`. -/
lemma sq_root_R : e (AdjoinRoot.root (poly (g : S))) * e (AdjoinRoot.root (poly (g : S))) =
    algebraMap S R (g : S) := by
  rw [← map_mul, ← sq, root_sq]
  simp [← AdjoinRoot.algebraMap_eq]

end RingR

section Split

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (t : B →ₗ[A] A) (i2 : A)
  (hi : 2 * i2 = 1) (ht1 : t 1 = 2)

include hi ht1 in
/-- For a trace form `t` with `t 1 = 2` invertible, `b - (t b / 2) · 1` lies in the kernel of `t`. -/
lemma t_sub_mem (b : B) : b - (i2 * t b) • (1 : B) ∈ LinearMap.ker t := by
  rw [LinearMap.mem_ker, map_sub, map_smul, ht1, smul_eq_mul]
  linear_combination (-(t b)) * hi

/-- The trace splitting `B = A · 1 ⊕ ker t` when `t 1 = 2` is a unit. -/
noncomputable def splitEquiv : B ≃ₗ[A] A × LinearMap.ker t where
  toFun b := (i2 * t b, ⟨b - (i2 * t b) • 1, t_sub_mem t i2 hi ht1 b⟩)
  map_add' x y := by
    ext
    · simp [mul_add]
    · simp [mul_add, add_smul]; abel
  map_smul' c x := by
    ext
    · simp [mul_left_comm]
    · simp [mul_left_comm, smul_sub, smul_smul]
  invFun p := p.1 • 1 + (p.2 : B)
  left_inv b := by simp
  right_inv p := by
    obtain ⟨a, m, hm⟩ := p
    have hm' : t m = 0 := hm
    ext
    · simp [hm', ht1]
      linear_combination a * hi
    · simp [hm', ht1]
      have : i2 * (a * 2) = a := by linear_combination a * hi
      simp [this]

/-- The inverse of `splitEquiv` sends `(a, y)` to `a • 1 + y`. -/
@[simp] lemma splitEquiv_symm (p : A × LinearMap.ker t) :
    (splitEquiv t i2 hi ht1).symm p = p.1 • (1 : B) + (p.2 : B) := rfl

end Split

section Descent

open Stacks.Discriminant

variable {A S B R : Type u} [CommRing A] [CommRing S] [CommRing B]
    [CommRing R] [Algebra A S] [Algebra A B] [Algebra S R] [Algebra A R]
    [Algebra B R] [IsScalarTower A S R] [IsScalarTower A B R] [Algebra.IsPushout A S B R]

/-- The projective trace of multiplication by `b`. -/
noncomputable def algTrace [Module.Finite A B] [Module.Projective A B] : B →ₗ[A] A :=
  (finiteProjectiveTrace A B).comp (Algebra.lmul A B).toLinearMap

/-- Trace compatibility: `Tr_{B/A}` maps to `Tr_{R/S}` under `B → R`. -/
lemma algebraMap_algTrace [Module.Finite A B] [Module.Projective A B] [Module.Free S R]
    [Module.Finite S R] (b : B) :
    algebraMap A S (algTrace (A := A) (B := B) b) = Algebra.trace S R (algebraMap B R b) := by
  classical
  have h1 := finiteProjectiveTrace_baseChange A B S (Algebra.lmul A B b)
  let E : S ⊗[A] B ≃ₗ[S] R := (Algebra.IsPushout.equiv A S B R).toLinearEquiv
  have hE : (E.toLinearMap.comp ((Algebra.lmul A B b).baseChange S)).comp E.symm.toLinearMap
      = Algebra.lmul S R (algebraMap B R b) := by
    ext r
    obtain ⟨z, rfl⟩ := E.surjective r
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add] at hx hy ⊢; rw [hx, hy]
    | tmul s x =>
      simp [E, Algebra.IsPushout.equiv_tmul, Algebra.smul_def, mul_left_comm]
  have h2 := finiteProjectiveTrace_conj S (S ⊗[A] B) R E ((Algebra.lmul A B b).baseChange S)
  rw [LinearMap.comp_assoc] at hE
  rw [h1, hE] at h2
  rw [Algebra.trace_apply]
  rw [← finiteProjectiveTrace_eq_trace]
  exact h2.symm.trans rfl

end Descent

section Inj

variable {A S B R : Type u} [CommRing A] [CommRing S] [CommRing B]
    [CommRing R] [Algebra A S] [Algebra A B] [Algebra S R] [Algebra A R]
    [Algebra B R] [IsScalarTower A S R] [IsScalarTower A B R] [Algebra.IsPushout A S B R]

/-- For `B` flat over `A` and `A ↪ S`, the map `B → S ⊗ B` is injective. -/
lemma algebraMap_injective_of_flat [Module.Flat A B] (hinj : Function.Injective (algebraMap A S)) :
    Function.Injective (algebraMap B R) := by
  have h1 : Function.Injective
      ((Algebra.linearMap A S).rTensor B ∘ₗ (TensorProduct.lid A B).symm.toLinearMap) := by
    have := Module.Flat.rTensor_preserves_injective_linearMap (M := B) (Algebra.linearMap A S) hinj
    exact this.comp (TensorProduct.lid A B).symm.injective
  have h2 : (algebraMap B R : B → R) =
      (Algebra.IsPushout.equiv A S B R) ∘
        ((Algebra.linearMap A S).rTensor B ∘ₗ (TensorProduct.lid A B).symm.toLinearMap) := by
    ext b
    simp [Algebra.IsPushout.equiv_tmul]
  rw [h2]
  exact (Algebra.IsPushout.equiv A S B R).injective.comp h1

end Inj

section Rank

variable {A S B R : Type u} [CommRing A] [CommRing S] [CommRing B]
    [CommRing R] [IsDomain A] [Algebra A S] [Algebra A B] [Algebra S R] [Algebra A R]
    [Algebra B R] [IsScalarTower A S R] [IsScalarTower A B R] [Algebra.IsPushout A S B R]

open Module in
/-- If `B ≅ A × N` is finite projective over a domain `A` and `S ⊗ B` has rank `2` over `S`
for a nonzero ring `S`, then `N` has rank one at every prime. -/
lemma rankAtStalk_eq_one [Nontrivial S] [Module.Finite A B] [Module.Projective A B]
    (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N] [Module.Projective A N]
    (eqv : B ≃ₗ[A] A × N) [Module.Free S R] [Module.Finite S R]
    (hR : Module.finrank S R = 2) (p : PrimeSpectrum A) : rankAtStalk (R := A) N p = 1 := by
  have hB : rankAtStalk (R := A) B = 1 + rankAtStalk (R := A) N := by
    rw [rankAtStalk_eq_of_equiv eqv, rankAtStalk_prod, rankAtStalk_self]
  have hloc : IsLocallyConstant (rankAtStalk (R := A) N) := by
    haveI : Module.FinitePresentation A N := Module.finitePresentation_of_projective A N
    exact isLocallyConstant_rankAtStalk
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum S) := inferInstance
  have h1 : rankAtStalk (R := S) R q = rankAtStalk (R := A) B (q.comap (algebraMap A S)) := by
    haveI : Algebra.IsPushout A B S R := Algebra.IsPushout.symm inferInstance
    exact Algebra.rankAtStalk_eq_of_isPushout A B S R q
  have h2 : rankAtStalk (R := S) R q = 2 := by
    rw [rankAtStalk_eq_finrank_of_free, hR]
    rfl
  have h3 : rankAtStalk (R := A) N (q.comap (algebraMap A S)) = 1 := by
    have := congrFun hB (q.comap (algebraMap A S))
    simp only [Pi.add_apply, Pi.one_apply] at this
    omega
  rw [← h3]
  exact hloc.apply_eq_of_preconnectedSpace _ _

end Rank

open Stacks.Discriminant in
/-- **Descent of a quadratic cover.**  (Sketch: `B` is finite projective of constant rank `2`,
`B = A ⊕ N` via the trace (`2` invertible), `N` invertible hence free `= A·n`, `n² = c ∈ A` and
`c` is a unit since the trace form of the étale algebra `B` is perfect; in `S[y]/(y²-g)` the
trace-zero part is `S·y`, so `n = u·y` with `u ∈ S` a unit and `g = c · u⁻²`.) -/
theorem exists_sq_mul_of_isPushout {A S B R : Type u} [CommRing A] [CommRing S] [CommRing B]
    [CommRing R] [IsDomain A] [Algebra A S] [Algebra A B] [Algebra S R] [Algebra A R]
    [Algebra B R] [IsScalarTower A S R] [IsScalarTower A B R] [Algebra.IsPushout A S B R]
    (hinj : Function.Injective (algebraMap A S)) (h2 : IsUnit (2 : A))
    [Module.Finite A B] [Algebra.Etale A B]
    (hfree : ∀ (N : Type u) [AddCommGroup N] [Module A N] [Module.Invertible A N],
      Module.Free A N)
    (g : Sˣ) (e : QuadraticCover.Ring (g : S) ≃ₐ[S] R) :
    ∃ (s : S) (h : Aˣ), (g : S) = s ^ 2 * algebraMap A S (h : A) := by
  haveI : Nontrivial A := inferInstance
  haveI : Nontrivial S := (hinj.nontrivial)
  haveI : Module.Flat A B := inferInstance
  haveI : Module.FinitePresentation A B :=
    Module.FinitePresentation.of_finite_of_finitePresentation (R := A) (S := B)
  haveI : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  haveI : Module.Free S R := Module.Free.of_equiv e.toLinearEquiv
  haveI : Module.Finite S R := Module.Finite.equiv e.toLinearEquiv
  have h2S : IsUnit (2 : S) := by
    have := h2.map (algebraMap A S)
    rwa [map_ofNat] at this
  obtain ⟨i2, hi2⟩ : ∃ i2 : A, 2 * i2 = 1 := by
    obtain ⟨u, hu⟩ := h2
    exact ⟨↑u⁻¹, by rw [← hu]; exact u.mul_inv⟩
  have hinjB : Function.Injective (algebraMap B R) := algebraMap_injective_of_flat hinj
  let t : B →ₗ[A] A := algTrace
  have ht : ∀ b, algebraMap A S (t b) = Algebra.trace S R (algebraMap B R b) :=
    fun b => algebraMap_algTrace b
  have hY := sq_root_R (g : Sˣ) e
  set Y := e (AdjoinRoot.root (poly (g : S))) with hYdef
  have ht1 : t 1 = 2 := by
    apply hinj
    rw [ht, map_one]
    have := trace_coord_R g e h2S 1 0
    simpa [map_ofNat] using this
  let eqv := splitEquiv t i2 hi2 ht1
  let N := LinearMap.ker t
  haveI : Module.Projective A (A × N) := Module.Projective.of_equiv eqv
  haveI : Module.Finite A (A × N) := Module.Finite.equiv eqv
  haveI : Module.Projective A N :=
    Module.Projective.of_split (LinearMap.inr A A N) (LinearMap.snd A A N) rfl
  haveI : Module.Finite A N := Module.Finite.of_surjective (LinearMap.snd A A N) Prod.snd_surjective
  have hfin2 : Module.finrank S R = 2 :=
    (e.toLinearEquiv.finrank_eq).symm.trans (finrank_ring g)
  have hrank : Module.rankAtStalk (R := A) N = Function.const (PrimeSpectrum A) 1 :=
    funext (rankAtStalk_eq_one (S := S) (R := R) N eqv hfin2)
  haveI : Module.Invertible A N := invertible_of_finite_projective_rankAtStalk_one hrank
  haveI : Module.Free A N := hfree N
  have hfr : Module.finrank A N = 1 := Module.Invertible.finrank_eq_one A N
  let nb : Module.Basis (Fin 1) A N := Module.finBasisOfFinrankEq A N hfr
  let n0 : N := nb 0
  let n : B := (n0 : B)
  have tn : t n = 0 := n0.2
  have hN : ∀ m : N, m = nb.repr m 0 • n0 := by
    intro m
    conv_lhs => rw [← nb.sum_repr m]
    simp [Fin.sum_univ_one, n0]
  -- the image of `n` in `R`
  obtain ⟨s0, u, hn⟩ := exists_coord_R g e (algebraMap B R n)
  have hs0 : s0 = 0 := by
    have h := ht n
    rw [tn, hn, trace_coord_R g e h2S] at h
    simp only [map_zero] at h
    exact (h2S.mul_right_eq_zero).mp h.symm
  rw [hs0, map_zero, zero_add] at hn
  -- `n * n` is a scalar
  set c : A := i2 * t (n * n) with hc
  have hm : n * n - c • (1 : B) ∈ LinearMap.ker t := t_sub_mem t i2 hi2 ht1 (n * n)
  have hρm : algebraMap B R (n * n - c • (1 : B)) =
      algebraMap S R (u * u * (g : S) - algebraMap A S c) := by
    have e1 : algebraMap B R (c • (1 : B)) = algebraMap S R (algebraMap A S c) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_apply A B R,
        IsScalarTower.algebraMap_apply A S R]
    have e2 : (u • Y) * (u • Y) = algebraMap S R (u * u * (g : S)) := by
      rw [smul_mul_smul_comm, hY, Algebra.smul_def, ← map_mul]
    rw [map_sub, map_mul, hn, e1, e2, map_sub]
  have htm : t (n * n - c • (1 : B)) = 0 := hm
  have hw : u * u * (g : S) - algebraMap A S c = 0 := by
    have h := ht (n * n - c • (1 : B))
    have h' := trace_coord_R g e h2S (u * u * (g : S) - algebraMap A S c) 0
    simp only [zero_smul, add_zero] at h'
    rw [htm, hρm, h', map_zero] at h
    exact (h2S.mul_right_eq_zero).mp h.symm
  have hnn : n * n = c • (1 : B) := by
    have : algebraMap B R (n * n - c • (1 : B)) = algebraMap B R 0 := by
      rw [hρm, hw, map_zero, map_zero]
    exact sub_eq_zero.mp (hinjB this)
  -- the trace form is perfect
  have hsurj : Function.Surjective (finiteProjectiveTraceForm A B) :=
    (algebraDiscriminantIdeal_eq_top_iff_surjective A B).mp
      (algebraDiscriminantIdeal_eq_top_of_etale A B inferInstance)
  let φ : Module.Dual A B := (nb.coord 0) ∘ₗ (LinearMap.snd A A N) ∘ₗ eqv.toLinearMap
  have hφn : φ n = 1 := by
    have : eqv n = (0, n0) := by
      apply Prod.ext
      · show i2 * t n = 0
        rw [tn, mul_zero]
      · apply Subtype.ext
        show n - (i2 * t n) • (1 : B) = n
        rw [tn, mul_zero, zero_smul, sub_zero]
    simp [φ, this, n0]
  obtain ⟨b, hb⟩ := hsurj φ
  have hbn : t (b * n) = 1 := by
    have := LinearMap.congr_fun hb n
    rw [hφn] at this
    exact this
  obtain ⟨a₁, m', hm'⟩ : ∃ (a₁ : A) (m' : N), b = a₁ • (1 : B) + (m' : B) :=
    ⟨(eqv b).1, (eqv b).2, by
      have := (eqv.symm_apply_apply b).symm
      exact this⟩
  have hm'' : (m' : B) = (nb.repr m' 0) • n := by
    conv_lhs => rw [hN m']
    rfl
  have hcu : IsUnit c := by
    refine IsUnit.of_mul_eq_one (nb.repr m' 0 * 2) ?_
    have : t (b * n) = nb.repr m' 0 * (c * 2) := by
      rw [hm', hm'', add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hnn, map_add, map_smul,
        map_smul, tn, smul_zero, zero_add, smul_eq_mul, map_smul, smul_eq_mul, ht1]
    rw [hbn] at this
    linear_combination -this
  have hcS : IsUnit (algebraMap A S c) := hcu.map _
  have hw' : u * u * (g : S) = algebraMap A S c := sub_eq_zero.mp hw
  have huu : IsUnit u := by
    have : IsUnit (u * (u * (g : S))) := by rw [← mul_assoc, hw']; exact hcS
    exact isUnit_of_mul_isUnit_left this
  obtain ⟨v, hv⟩ := huu
  have hvv : (↑v⁻¹ : S) * u = 1 := by rw [← hv]; exact v.inv_mul
  refine ⟨(↑v⁻¹ : S), hcu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  linear_combination (-((g : S) * (1 + (↑v⁻¹ : S) * u))) * hvv + (↑v⁻¹ : S) ^ 2 * hw'

end ChowlaDraft.QuadraticCover

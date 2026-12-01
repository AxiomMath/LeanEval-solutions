module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Residue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.HyperplaneVal

set_option maxSynthPendingDepth 3

/-!
# `NonVertAt` from the local behaviour at a point `z` of `Y = closure {y}`

If `s ∈ L(E)` does not vanish along any prime divisor through `z`, and `t ∈ L(E)` does vanish along
some prime divisor through `z` but not along `y`, then `u = t/s` is a non-unit of `𝒪_{X,z}`
(Algebraic Hartogs) and every nonzero polynomial in `u` is a unit of `𝒪_{X,z} ⊆ 𝒪_{X,y}` times a
power of `u`; hence `NonVertAt E y s t`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.GenPos

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem mem_supp_iff_exists {D : Div X} {z : X} :
    z ∈ D.supp ↔ ∃ y : CodimOne X, D y ≠ 0 ∧ z ∈ closure ({y.1} : Set X) := by
  simp [Div.supp, Set.mem_iUnion]

theorem nonVert_of_local [IsProper f] (hX : NPVar X k f) (E : Div X) (y : CodimOne X)
    (s t : X.functionField) (hs : s ≠ 0) (ht : t ≠ 0) (z : X)
    (hzy : z ∈ closure ({y.1} : Set X))
    (hsz : z ∉ (divisorOf s + E).supp) (htz : z ∈ (divisorOf t + E).supp)
    (htE : Div.IsEffective (divisorOf t + E))
    (hys : divisorOf s y + E y = 0) (hyt : divisorOf t y + E y = 0) :
    letI := functionFieldAlgebra f
    NonVertAt (k := k) E y s t := by
  letI := functionFieldAlgebra f
  letI := Rat.stalkAlgebra f z
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : IsScalarTower k (X.presheaf.stalk z) X.functionField := Rat.isScalarTower_stalk f z
  have hinj : Function.Injective (algebraMap (X.presheaf.stalk z) X.functionField) :=
    IsFractionRing.injective _ _
  set u : X.functionField := t / s with hu
  have hu0 : u ≠ 0 := div_ne_zero ht hs
  have hord : ∀ y' : X, X.ord u y' = X.ord t y' - X.ord s y' := by
    intro y'
    rw [hu, div_eq_mul_inv, Scheme.ord_mul ht (inv_ne_zero hs), KLOS.ord_inv hs]; ring
  -- `s` has no zero or pole along prime divisors through `z`
  have hDs : ∀ y' : CodimOne X, z ∈ closure ({y'.1} : Set X) → divisorOf s y' + E y' = 0 := by
    intro y' hy'
    by_contra hne
    exact hsz (mem_supp_iff_exists.2 ⟨y', hne, hy'⟩)
  have hord_nn : ∀ y' : CodimOne X, z ∈ closure ({y'.1} : Set X) → X.ord u y'.1 = divisorOf t y' + E y' := by
    intro y' hy'
    have h1 := hDs y' hy'
    have h2 := hord y'.1
    simp only [divisorOf] at h1 ⊢
    omega
  have hmem : u ∈ (algebraMap (X.presheaf.stalk z) X.functionField).range := by
    refine Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord z hu0 (fun y' hy' hyz => ?_)
    have hz' : z ∈ closure ({y'} : Set X) := specializes_iff_mem_closure.1 hyz
    have := hord_nn ⟨y', hy'⟩ hz'
    have h2 := htE ⟨y', hy'⟩
    simp only [Pi.add_apply] at h2
    show 0 ≤ X.ord u y'
    rw [this]; exact h2
  obtain ⟨a, ha⟩ := hmem
  have ha_max : a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
    by_contra hnm
    have hunit : IsUnit a := by
      by_contra hn; exact hnm ((IsLocalRing.mem_maximalIdeal _).2 hn)
    obtain ⟨y'', hne, hy''⟩ := mem_supp_iff_exists.1 htz
    have hz'' := hord_nn y'' hy''
    have hpos : 0 < divisorOf t y'' + E y'' := lt_of_le_of_ne (htE y'') (Ne.symm (by simpa using hne))
    have hloc : KLOS.loc z ≤ KLOS.loc y''.1 := KLOS.loc_mono hy''
    have hunitAt : KLOS.IsUnitAt y''.1 u := by
      obtain ⟨b, hb⟩ := hunit.exists_right_inv
      have hinv : algebraMap (X.presheaf.stalk z) X.functionField b = u⁻¹ := by
        rw [← ha]
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← map_mul, hb, map_one]
      exact ⟨hloc ⟨a, ha⟩, hloc ⟨b, hinv⟩⟩
    have := KLOS.ord_eq_zero_of_isUnitAt hunitAt
    omega
  -- units of `𝒪_{X,z}` have order `0` along `y`
  have hunit_ord : ∀ e : X.presheaf.stalk z, IsUnit e →
      algebraMap (X.presheaf.stalk z) X.functionField e ≠ 0 ∧
        X.ord (algebraMap (X.presheaf.stalk z) X.functionField e) y.1 = 0 := by
    intro e he
    obtain ⟨b, hb⟩ := he.exists_right_inv
    have hne : algebraMap (X.presheaf.stalk z) X.functionField e ≠ 0 := by
      intro h0
      have := congrArg (algebraMap (X.presheaf.stalk z) X.functionField) hb
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    refine ⟨hne, KLOS.ord_eq_zero_of_isUnitAt ?_⟩
    have hloc : KLOS.loc z ≤ KLOS.loc y.1 := KLOS.loc_mono hzy
    have hinv : algebraMap (X.presheaf.stalk z) X.functionField b =
        (algebraMap (X.presheaf.stalk z) X.functionField e)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← map_mul]; rw [hb, map_one]
    exact ⟨hloc ⟨e, rfl⟩, hloc ⟨b, hinv⟩⟩
  have hyu : X.ord u y.1 = 0 := by
    have := hord y.1
    simp only [divisorOf] at hys hyt
    omega
  refine ⟨hs, hys, fun P hP => ?_⟩
  obtain ⟨Q, hPQ, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  set j := Polynomial.rootMultiplicity 0 P with hj
  have hQc : Q.coeff 0 ≠ 0 := by
    intro h; apply hQ; simpa using Polynomial.X_dvd_iff.2 h
  have hP' : P = Polynomial.X ^ j * Q := by simpa using hPQ
  have e1 : Polynomial.aeval u P = u ^ j * Polynomial.aeval u Q := by
    rw [hP']; simp
  have hdiv : Polynomial.aeval a Q = Polynomial.aeval a (Polynomial.divX Q) * a +
      algebraMap k (X.presheaf.stalk z) (Q.coeff 0) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add Q]
    simp
  have hw : IsUnit (Polynomial.aeval a Q : X.presheaf.stalk z) := by
    by_contra hn
    have hm : Polynomial.aeval a Q ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) :=
      (IsLocalRing.mem_maximalIdeal _).2 hn
    have hm2 : Polynomial.aeval a (Polynomial.divX Q) * a ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk z) := Ideal.mul_mem_left _ _ ha_max
    have hm3 : algebraMap k (X.presheaf.stalk z) (Q.coeff 0) ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
      have := Ideal.sub_mem _ hm hm2
      rw [hdiv] at this; simpa using this
    exact (IsLocalRing.notMem_maximalIdeal.2
      ((isUnit_iff_ne_zero.2 hQc).map (algebraMap k (X.presheaf.stalk z)))) hm3
  have e2 : Polynomial.aeval u Q = algebraMap (X.presheaf.stalk z) X.functionField
      (Polynomial.aeval a Q) := by
    rw [← ha]; exact Polynomial.aeval_algebraMap_apply _ a Q
  obtain ⟨hw0, hwo⟩ := hunit_ord _ hw
  have hupow : u ^ j ≠ 0 := pow_ne_zero _ hu0
  constructor
  · rw [e1, e2]; exact mul_ne_zero hupow hw0
  · rw [e1, e2, Scheme.ord_mul hupow hw0, hwo, add_zero]
    have := ord_zpow_aux hu0 y.1 (j : ℤ)
    rw [zpow_natCast] at this
    rw [this, hyu]; simp

end KLOS.NicePencil.GenPos

end

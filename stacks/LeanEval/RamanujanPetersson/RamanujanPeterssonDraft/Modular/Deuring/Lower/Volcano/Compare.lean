module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.Volcano.EndData
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.Volcano.OrderAlg
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.Volcano.Transport
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.Descent
public import LeanEval.RamanujanPetersson.TauCeti.Compat.E_Basic
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic

set_option maxSynthPendingDepth 3

/-!
# Volcano: comparison of the orders `End(E_x)` and `End(E_y)` along an `ℓ`-isogeny

Everything is read in `K = Frac(End(E_x))` through the embedding of L-P4a.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

/-- `act` is compatible with composition. -/
theorem act_comp {W₁ W₂ W₃ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (g : Hom W₂.toAffine W₃.toAffine) (f : Hom W₁.toAffine W₂.toAffine) (P : GeomPt W₁) :
    act (g.comp f) P = act g (act f P) := by
  change (Hom.pointMapHom ((g.comp f).map _)) P =
    (Hom.pointMapHom (g.map _)) ((Hom.pointMapHom (f.map _)) P)
  rw [Hom.comp_map, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.comp_pointMap]

theorem act_add {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (f g : Hom W₁.toAffine W₂.toAffine) (P : GeomPt W₁) :
    act (f + g) P = act f P + act g P := by
  change (Hom.pointMapHom ((f + g).map _)) P =
    (Hom.pointMapHom (f.map _)) P + (Hom.pointMapHom (g.map _)) P
  rw [Hom.map_add, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.add_pointMap]

/-- Morphisms between elliptic curves are torsion-free: `ℓ • X = 0 ⇒ X = 0`. -/
theorem eq_zero_of_nsmul_eq_zero {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    {X : Hom W₁.toAffine W₂.toAffine} {ℓ : ℕ} (hℓ : ℓ ≠ 0) (h : ℓ • X = 0) : X = 0 := by
  have h1 := congrArg Hom.degree h
  rw [Hom.degree_nsmul, Hom.degree_zero] at h1
  have : X.degree = 0 := by
    rcases Nat.mul_eq_zero.1 h1 with h0 | h0
    · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.1 h0) hℓ
    · exact h0
  exact (Hom.degree_eq_zero_iff X).1 this

end


section Geo

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

theorem act_zero_hom {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (P : GeomPt W₁) : act (0 : Hom W₁.toAffine W₂.toAffine) P = 0 := by
  change (Hom.pointMapHom ((0 : Hom W₁.toAffine W₂.toAffine).map _)) P = 0
  rw [Hom.zero_map, Hom.pointMapHom_apply, Hom.zero_pointMap]

theorem act_nsmul {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (n : ℕ) (f : Hom W₁.toAffine W₂.toAffine) (P : GeomPt W₁) :
    act (n • f) P = n • act f P := by
  induction n with
  | zero => simp [act_zero_hom]
  | succ n ih => rw [succ_nsmul, act_add, ih, succ_nsmul]

theorem act_neg {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (f : Hom W₁.toAffine W₂.toAffine) (P : GeomPt W₁) : act (-f) P = -act f P := by
  have h := act_add f (-f) P
  rw [add_neg_cancel, act_zero_hom] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem act_zsmul {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (n : ℤ) (f : Hom W₁.toAffine W₂.toAffine) (P : GeomPt W₁) :
    act (n • f) P = n • act f P := by
  cases n with
  | ofNat k => simpa using act_nsmul k f P
  | negSucc k =>
    rw [negSucc_zsmul, negSucc_zsmul, act_neg, act_nsmul]

theorem act_id (W : WeierstrassCurve F) [W.IsElliptic] (P : GeomPt W) :
    act (Hom.id W.toAffine) P = P := by
  change (Hom.pointMapHom ((Hom.id W.toAffine).map _)) P = P
  rw [Hom.id_map, Hom.pointMapHom_apply, Hom.id_pointMap]

/-- **General geometric input (factorisation over `Ω` + saturation, L10′-2).** If `α ∈ End_F(E_x)`
preserves `ker φ` for an `F`-isogeny `φ : E_x → E_y` of prime degree `ℓ ≠ p`, then
`φ α = β φ` for some `β ∈ End_F(E_y)`: `φ α φ̂` kills `E_y[ℓ]`, so it is `ℓ β`. -/
theorem exists_intertwiner_of_stable {p : ℕ} [Fact p.Prime] [ExpChar F p] (x y : F × F)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ)
    (α : EndF x) (hα : ∀ P ∈ geomKer φ, act α P ∈ geomKer φ) :
    ∃ β : EndF y, β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  set Φ : Hom (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id (shortW x.1 x.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id (shortW y.1 y.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  have hΩ : ((ℓ : ℕ) : AlgebraicClosure F) ≠ 0 := by
    intro h
    haveI : CharP F p := (TauCeti.CompatE.expChar_prime_iff F (Fact.out : p.Prime)).1 ‹_›
    have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap (algebraMap F _).injective p
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p] at h
    exact hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h).symm
  have hker : ∀ P : EPts (shortW y.1 y.2), ℓ • P = 0 →
      endAct (shortW y.1 y.2) (Φ.comp (α.comp Ψ)) P = 0 := by
    intro P hP
    rw [endAct_apply, ← Hom.pointMapHom_apply]
    change act (Φ.comp (α.comp Ψ)) P = 0
    rw [act_comp, act_comp]
    have h1 : act Ψ P ∈ geomKer φ := by
      show act (Hom.ofIsogeny φ) (act Ψ P) = 0
      rw [← hΦ, ← act_comp, hΦΨ, act_nsmul, act_id, hP]
    have h2 := hα _ h1
    exact h2
  obtain ⟨β, hβ⟩ := exists_eq_nsmul_of_torsion_pointMap_eq_zero (shortW y.1 y.2) ℓ hΩ
    (Φ.comp (α.comp Ψ)) hker
  refine ⟨β, ?_⟩
  have h1 : ℓ • (β.comp Φ) = ℓ • (Φ.comp α) := by
    rw [← Hom.nsmul_comp, ← hβ, Hom.comp_assoc, Hom.comp_assoc α Ψ Φ, hΨΦ, Hom.comp_nsmul,
      Hom.comp_id, Hom.comp_nsmul]
  have h2 : ℓ • (β.comp Φ - Φ.comp α) = 0 := by rw [smul_sub, h1, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_nsmul_eq_zero hℓ.ne_zero h2)

end Geo

section GF

variable (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
  [DecidableEq (AlgebraicClosure (GaloisField p n))] [ExpChar (GaloisField p n) p]

include hp5 hn in
theorem compare_data (x y : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (hWy : (shortW y.1 y.2).IsOrdinary p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) :
    ∃ (ω ω' : FractionRing (OrdinaryEnd hW)) (a c a' c' u1 v1 u2 v2 : ℤ),
      c.natAbs = endIndex x ∧ c'.natAbs = endIndex y ∧
      (∀ A B : ℤ, (A : FractionRing (OrdinaryEnd hW)) + B * ω = 0 → A = 0 ∧ B = 0) ∧
      (∀ A B : ℤ, (A : FractionRing (OrdinaryEnd hW)) + B * ω' = 0 → A = 0 ∧ B = 0) ∧
      @IsIntegral ℤ (FractionRing (OrdinaryEnd hW)) _ _ (Ring.toIntAlgebra _) ω ∧
      @IsIntegral ℤ (FractionRing (OrdinaryEnd hW)) _ _ (Ring.toIntAlgebra _) ω' ∧
      (a : FractionRing (OrdinaryEnd hW)) + c * ω = a' + c' * ω' ∧
      (ℓ : FractionRing (OrdinaryEnd hW)) * ω' = u1 + v1 * ω ∧
      (ℓ : FractionRing (OrdinaryEnd hW)) * ω = u2 + v2 * ω' ∧
      (EndStable x (geomKer φ) ↔ ∃ u3 v3 : ℤ, ω = u3 + v3 * ω') := by
  classical
  obtain ⟨ι, hιinj, hιf, hιfrob⟩ := exists_endEmbedding x y hW φ
  obtain ⟨a, c, s, m, ω0, hb, hω0, hπ0, hc⟩ := exists_endData p hp5 n hn x hx hW
  obtain ⟨a', c', s', m', ω0', hb', hω0', hπ0', hc'⟩ := exists_endData p hp5 n hn y hy hWy
  set K := FractionRing (OrdinaryEnd hW) with hK
  set e : OrdinaryEnd hW →+* K := algebraMap (OrdinaryEnd hW) K with he
  set εx := OrdinaryEnd.ringEquiv hW with hεx
  set εy := OrdinaryEnd.ringEquiv hWy with hεy
  have heinj : Function.Injective e := IsFractionRing.injective (OrdinaryEnd hW) K
  set J : OrdinaryEnd hWy →+* K := ι.comp εy.toRingHom with hJ
  have hJinj : Function.Injective J := hιinj.comp εy.injective
  have hcX : ∀ u v : ℤ, e (coordMap ω0 (u, v)) = (u : K) + v * e ω0 := by
    intro u v; simp [coordMap]
  have hcY : ∀ u v : ℤ, J (coordMap ω0' (u, v)) = (u : K) + v * J ω0' := by
    intro u v; simp [coordMap]
  have hindX : ∀ A B : ℤ, (A : K) + B * e ω0 = 0 → A = 0 ∧ B = 0 := by
    intro A B h
    have : coordMap ω0 (A, B) = coordMap ω0 (0, 0) := by
      apply heinj
      rw [hcX, hcX]; simpa using h
    have := hb.1 this
    simpa using this
  have hindY : ∀ A B : ℤ, (A : K) + B * J ω0' = 0 → A = 0 ∧ B = 0 := by
    intro A B h
    have : coordMap ω0' (A, B) = coordMap ω0' (0, 0) := by
      apply hJinj
      rw [hcY, hcY]; simpa using h
    have := hb'.1 this
    simpa using this
  have hπ : (a : K) + c * e ω0 = a' + c' * J ω0' := by
    have h1 : e (εx.symm (frobEnd x)) = (a : K) + c * e ω0 := by
      rw [hπ0]; simp only [map_add, map_mul, map_intCast]
    have h2 : ι (frobEnd y) = (a' : K) + c' * J ω0' := by
      have : ι (frobEnd y) = J (εy.symm (frobEnd y)) := by
        show ι (frobEnd y) = ι (εy (εy.symm (frobEnd y)))
        rw [εy.apply_symm_apply]
      rw [this, hπ0']; simp only [map_add, map_mul, map_intCast]
    have hfr : ι (frobEnd y) = e (εx.symm (frobEnd x)) := hιfrob
    rw [← h1, ← hfr, h2]
  -- the isogeny and its dual
  set Φ : Hom (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id (shortW x.1 x.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id (shortW y.1 y.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  have hℓ0 : (ℓ : K) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hιf' : ∀ β, e (εx.symm (Ψ.comp (β.comp Φ))) = (ℓ : K) * ι β := by
    intro β; rw [hιf β, hφ]
  -- coordinates of an element of `End(E_y)` / `End(E_x)`
  have hcoY : ∀ β : EndF y, ∃ u v : ℤ, ι β = (u : K) + v * J ω0' := by
    intro β
    obtain ⟨⟨u, v⟩, hz⟩ := hb'.2 (εy.symm β)
    refine ⟨u, v, ?_⟩
    have : ι β = J (εy.symm β) := by
      show ι β = ι (εy (εy.symm β))
      rw [εy.apply_symm_apply]
    rw [this, ← hz, hcY]
  have hcoX : ∀ z : OrdinaryEnd hW, ∃ u v : ℤ, e z = (u : K) + v * e ω0 := by
    intro z
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 z
    exact ⟨u, v, by rw [← hz, hcX]⟩
  -- `ℓ ω' ∈ ℤ + ℤ ω`
  obtain ⟨u1, v1, h1⟩ : ∃ u1 v1 : ℤ, (ℓ : K) * J ω0' = u1 + v1 * e ω0 := by
    obtain ⟨u, v, h⟩ := hcoX (εx.symm (Ψ.comp ((εy ω0').comp Φ)))
    refine ⟨u, v, ?_⟩
    rw [← h, hιf']
    rfl
  -- `ℓ ω ∈ ℤ + ℤ ω'`
  have hα0 : εx.symm (εx ω0) = ω0 := by simp
  obtain ⟨u2, v2, h2⟩ : ∃ u2 v2 : ℤ, (ℓ : K) * e ω0 = u2 + v2 * J ω0' := by
    set β1 : EndF y := Φ.comp ((εx ω0).comp Ψ) with hβ1
    have hT : Ψ.comp (β1.comp Φ) = (ℓ * ℓ) • (εx ω0) := by
      simp only [hβ1, Hom.comp_assoc]
      rw [← Hom.comp_assoc Ψ Φ, hΨΦ, Hom.nsmul_comp, Hom.comp_nsmul, Hom.id_comp, Hom.comp_id,
        smul_smul]
    have h3 : (ℓ : K) * ι β1 = (ℓ : K) * ((ℓ : K) * e ω0) := by
      rw [← hιf' β1, hT]
      rw [map_nsmul, map_nsmul, hα0, nsmul_eq_mul]
      push_cast; ring
    obtain ⟨u, v, h⟩ := hcoY β1
    refine ⟨u, v, ?_⟩
    rw [← h]
    exact (mul_left_cancel₀ hℓ0 h3).symm
  have hintX : @IsIntegral ℤ K _ _ (Ring.toIntAlgebra _) (e ω0) := by
    letI : Algebra ℤ K := Ring.toIntAlgebra _
    exact ((Algebra.IsIntegral.of_finite ℤ (OrdinaryEnd hW)).isIntegral ω0).map e.toIntAlgHom
  have hintY : @IsIntegral ℤ K _ _ (Ring.toIntAlgebra _) (J ω0') := by
    letI : Algebra ℤ K := Ring.toIntAlgebra _
    exact ((Algebra.IsIntegral.of_finite ℤ (OrdinaryEnd hWy)).isIntegral ω0').map J.toIntAlgHom
  refine ⟨e ω0, J ω0', a, c, a', c', u1, v1, u2, v2, hc, hc', hindX, hindY, hintX, hintY, hπ, h1, h2,
    ?_, ?_⟩
  · -- stable ⇒ `ω ∈ ℤ + ℤ ω'`
    intro hst
    obtain ⟨β2, hβ2⟩ := exists_intertwiner_of_stable (p := p) x y φ ℓ hℓ hℓp hφ (εx ω0)
      (fun P hP => hst _ P hP)
    have hT : Ψ.comp (β2.comp Φ) = ℓ • (εx ω0) := by
      rw [hβ2, ← Hom.comp_assoc, hΨΦ, Hom.nsmul_comp, Hom.id_comp]
    have h3 : (ℓ : K) * ι β2 = (ℓ : K) * e ω0 := by
      rw [← hιf' β2, hT, map_nsmul, hα0, nsmul_eq_mul, map_mul, map_natCast]
    obtain ⟨u, v, h⟩ := hcoY β2
    exact ⟨u, v, by rw [← h]; exact (mul_left_cancel₀ hℓ0 h3).symm⟩
  · -- `ω ∈ ℤ + ℤ ω'` ⇒ stable
    rintro ⟨u3, v3, h3⟩ α P hP
    set β3 : EndF y := εy (coordMap ω0' (u3, v3)) with hβ3
    have hιβ3 : ι β3 = e ω0 := by
      have : ι β3 = J (coordMap ω0' (u3, v3)) := rfl
      rw [this, hcY, h3]
    have hT : Ψ.comp (β3.comp Φ) = ℓ • (εx ω0) := by
      apply εx.symm.injective
      apply heinj
      rw [hιf' β3, hιβ3, map_nsmul, hα0, nsmul_eq_mul, map_mul, map_natCast]
    have hX : β3.comp Φ = Φ.comp (εx ω0) := by
      have h4 : Φ.comp (Ψ.comp (β3.comp Φ)) = Φ.comp (ℓ • (εx ω0)) := by rw [hT]
      rw [← Hom.comp_assoc, hΦΨ, Hom.nsmul_comp, Hom.id_comp, Hom.comp_nsmul] at h4
      have h5 : ℓ • (β3.comp Φ - Φ.comp (εx ω0)) = 0 := by
        rw [smul_sub, h4, sub_self]
      exact sub_eq_zero.1 (eq_zero_of_nsmul_eq_zero hℓ.ne_zero h5)
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 (εx.symm α)
    have hid : εx.symm (Hom.id (shortW x.1 x.2).toAffine) = 1 := by
      rw [← Hom.one_def]; exact map_one _
    have hα : α = u • Hom.id (shortW x.1 x.2).toAffine + v • εx ω0 := by
      apply εx.symm.injective
      rw [map_add, map_zsmul, map_zsmul, hid, hα0, ← hz]
      simp [coordMap]
    have hcomm : Φ.comp α = (u • Hom.id (shortW y.1 y.2).toAffine + v • β3).comp Φ := by
      rw [hα, Hom.comp_add, Hom.comp_zsmul, Hom.comp_zsmul, Hom.comp_id, Hom.add_comp,
        Hom.zsmul_comp, Hom.zsmul_comp, Hom.id_comp, hX]
    have hPker : act Φ P = 0 := by
      have := hP
      simpa [geomKer, hΦ] using this
    show act α P ∈ geomKer φ
    have : act Φ (act α P) = 0 := by
      rw [← act_comp, hcomm, act_comp, hPker, map_zero]
    simpa [geomKer, hΦ] using this

theorem isOrdinary_of_isogeny (x y : GaloisField p n × GaloisField p n)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) :
    (shortW y.1 y.2).IsOrdinary p := by
  rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace] at hW ⊢
  rw [← traceFrob_eq_frobeniusTrace] at hW ⊢
  rwa [traceFrob_eq_of_isogeny x y φ]

include hp5 hn in
/-- **T3a (stable kernel: comparison of orders).** Let `φ : E_x → E_y` be an `F`-isogeny of prime
degree `ℓ ≠ p`, `x` ordinary, with `geomKer φ` stable under `End_F(E_x)`. Then
`endIndex x ∣ endIndex y ∣ ℓ · endIndex x` (`O ⊆ O'`, `ℓ O' ⊆ O` inside `ℚ(π)`). -/
theorem endIndex_dvd_of_stable (x y : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) (hstab : EndStable x (geomKer φ)) :
    endIndex x ∣ endIndex y ∧ endIndex y ∣ ℓ * endIndex x := by
  have hWy := isOrdinary_of_isogeny p n x y hW φ
  obtain ⟨ω, ω', a, c, a', c', u1, v1, u2, v2, hc, hc', hind, hind', hint, hint', hπ, h1, h2, hiff⟩ :=
    compare_data p hp5 n hn x y hx hy hW hWy φ ℓ hℓ hℓp hφ
  rw [← hc, ← hc']
  exact order_conductors_of_mem hℓ hind hind' hπ h1 h2 (hiff.1 hstab)

include hp5 hn in
/-- **T3b (unstable kernel).** If some `α ∈ End_F(E_x)` does not preserve `geomKer φ`, then
`ℓ · endIndex y = endIndex x` (a descending edge). -/
theorem endIndex_eq_of_unstable (x y : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) (hns : ¬ EndStable x (geomKer φ)) :
    ℓ * endIndex y = endIndex x := by
  have hWy := isOrdinary_of_isogeny p n x y hW φ
  obtain ⟨ω, ω', a, c, a', c', u1, v1, u2, v2, hc, hc', hind, hind', hint, hint', hπ, h1, h2, hiff⟩ :=
    compare_data p hp5 n hn x y hx hy hW hWy φ ℓ hℓ hℓp hφ
  rw [← hc, ← hc']
  exact order_conductors_of_not_mem hℓ hint hint' hind hind' hπ h1 h2 (fun h => hns (hiff.2 h))

end GF

end RamanujanPetersson

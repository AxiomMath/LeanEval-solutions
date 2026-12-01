module

public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential

set_option maxSynthPendingDepth 3

/-!
# Factorisation through `[N]` over a separably closed field (nodes L10′-2a, steps A–C)

Over a separably closed `K` with `(N : K) ≠ 0`:
* (A) a *separable* isogeny `ψ : V → V` killing `V[N]` is `γ ∘ [N]`;
* (B) any `ψ ∈ End V` killing `V[N]` is `γ ∘ [N]` for some `γ ∈ End V`: if `ψ^*ω ≠ 0`, `ψ` is
  already separable; otherwise `ψ + N` is, since `(ψ + N)^*ω = N ω ≠ 0`;
* (C) `γ` is unique (`[N]` is epi).
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K] [IsSepClosed K]
  (V : WeierstrassCurve.Affine K) [V.IsElliptic]

/-- **Step A.** -/
theorem exists_isogeny_comp_mulBy_eq_of_separable (N : ℕ) (hN : (N : K) ≠ 0)
    (hN0 : ((N : ℕ) : ℤ) ≠ 0)
    (ψ : Isogeny V V) [Algebra.IsSeparable ψ.fieldPullback.fieldRange V.FunctionField]
    (h : ∀ P : V.Point, N • P = 0 → (Hom.ofIsogeny ψ).pointMap P = 0) :
    ∃ γ : Isogeny V V, γ.comp (mulByIntIsogenyOfNeZero V hN0) = ψ := by
  have hsep : Algebra.IsSeparable (mulByIntIsogenyOfNeZero V hN0).fieldPullback.fieldRange
      V.FunctionField := by
    unfold mulByIntIsogenyOfNeZero
    exact (isSeparable_mulByIntIsogeny_iff V _).2 (by exact_mod_cast hN)
  have hcard : Nat.card (mulByIntIsogenyOfNeZero V hN0).ker = (mulByIntIsogenyOfNeZero V hN0).degree :=
    (mulByIntIsogenyOfNeZero V hN0).card_ker_eq_degree
  have hle : (mulByIntIsogenyOfNeZero V hN0).ker ≤ ψ.ker := by
    intro P hP
    rw [mem_ker_mulByIntIsogenyOfNeZero_iff] at hP
    obtain ⟨Q, rfl⟩ := (Point.equivBaseChangeSelf V).surjective P
    have hQ : N • Q = 0 := by
      apply (Point.equivBaseChangeSelf V).injective
      rw [map_nsmul, map_zero]
      simpa using hP
    rw [Isogeny.mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom]
    exact h Q hQ
  obtain ⟨γ, hγ, -⟩ := (existsUnique_comp_eq_iff_ker_le hcard ψ).2 hle
  exact ⟨γ, hγ⟩

omit [DecidableEq K] [IsSepClosed K] in
/-- the `Hom`-level multiplication by `N` is the isogeny `[N]`. -/
theorem ofIsogeny_mulByIntIsogenyOfNeZero' (n : ℤ) (hn : n ≠ 0) :
    Hom.ofIsogeny (mulByIntIsogenyOfNeZero V hn) = n • Hom.id V := by
  unfold mulByIntIsogenyOfNeZero
  exact ofIsogeny_mulByIntIsogeny V _

/-- **Step B0.** -/
theorem exists_hom_comp_mulBy_eq_of_separable (N : ℕ) (hN : (N : K) ≠ 0)
    (hN0 : ((N : ℕ) : ℤ) ≠ 0) (g : Hom V V) (hg : g ≠ 0)
    [Algebra.IsSeparable (Hom.toIsogeny hg).fieldPullback.fieldRange V.FunctionField]
    (h : ∀ P : V.Point, N • P = 0 → g.pointMap P = 0) :
    ∃ γ : Hom V V, g = γ.comp (((N : ℕ) : ℤ) • Hom.id V) := by
  have h' : ∀ P : V.Point, N • P = 0 → (Hom.ofIsogeny (Hom.toIsogeny hg)).pointMap P = 0 := by
    intro P hP
    rw [Hom.ofIsogeny_toIsogeny hg]
    exact h P hP
  obtain ⟨γ, hγ⟩ := exists_isogeny_comp_mulBy_eq_of_separable V N hN hN0 (Hom.toIsogeny hg) h'
  refine ⟨Hom.ofIsogeny γ, ?_⟩
  have := congrArg Hom.ofIsogeny hγ
  rw [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogenyOfNeZero', Hom.ofIsogeny_toIsogeny hg]
    at this
  exact this.symm

/-- **Step B.** -/
theorem exists_hom_comp_mulBy_eq (N : ℕ) (hN : (N : K) ≠ 0) (hN0 : ((N : ℕ) : ℤ) ≠ 0)
    (ψ : Hom V V) (h : ∀ P : V.Point, N • P = 0 → ψ.pointMap P = 0) :
    ∃ γ : Hom V V, ψ = γ.comp (((N : ℕ) : ℤ) • Hom.id V) := by
  by_cases hψ : ψ.pullbackDifferential (invariantDifferential V) = 0
  · have hs : ((-(N : ℤ) : ℤ) : K) ≠ 0 := by simpa using hN
    have hg0 := Hom.zsmul_sub_zsmul_id_ne_zero_of_pullbackDifferential_eq_zero hψ 1 (-(N : ℤ)) hs
    haveI := (Hom.isSeparable_toIsogeny_zsmul_sub_zsmul_id_iff_of_pullbackDifferential_eq_zero hψ
      1 (-(N : ℤ)) hg0).2 hs
    have hgeq : (1 : ℤ) • ψ - (-(N : ℤ)) • Hom.id V = ψ + ((N : ℕ) : ℤ) • Hom.id V := by simp
    obtain ⟨γ, hγ⟩ := exists_hom_comp_mulBy_eq_of_separable V N hN hN0
      ((1 : ℤ) • ψ - (-(N : ℤ)) • Hom.id V) hg0 (fun P hP => by
        rw [hgeq, Hom.add_pointMap, Hom.zsmul_pointMap, Hom.id_pointMap, h P hP]
        simp [hP])
    refine ⟨γ - Hom.id V, ?_⟩
    rw [Hom.sub_comp, Hom.id_comp, ← hγ, hgeq]
    abel
  · have hψ0 : ψ ≠ 0 := by
      rintro rfl
      exact hψ (by simp)
    haveI : Algebra.IsSeparable (Hom.toIsogeny hψ0).fieldPullback.fieldRange V.FunctionField := by
      rw [isSeparable_iff_pullbackDifferential_ne_zero, ← Hom.pullbackDifferential_ofIsogeny,
        Hom.ofIsogeny_toIsogeny]
      exact hψ
    exact exists_hom_comp_mulBy_eq_of_separable V N hN hN0 ψ hψ0 h

end RamanujanPetersson

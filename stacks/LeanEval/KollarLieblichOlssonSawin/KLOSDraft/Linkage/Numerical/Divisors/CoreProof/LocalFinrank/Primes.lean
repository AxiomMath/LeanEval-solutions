module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Bridge
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureQuotientStalk
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.FibreStalkBridges

set_option maxSynthPendingDepth 3

/-!
# Primes of `𝒪_{X,x}` at a point of a curve `A = closure {a}`

Orientation: in `Scheme` the preorder is `a ≤ b ↔ b ⤳ a`, so `height a = 1` says that
`closure {a}` is a curve: every point of `closure {a}` other than `a` is closed.
The primes `q` of `𝒪_{X,x}` correspond (via `Scheme.fromSpecStalk`) to generizations of `x`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.CoreProof.LocalFinrank

variable {X : Scheme.{u}}

/-- `support (commonZero M t) = closure {a}` when `⋂ zeroSupp = closure {a}`. -/
theorem coe_support_commonZero {d : ℕ} (M : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
    (t : ∀ j, Γ(M j, ⊤)) (a : X) (hset : ⋂ j, zeroSupp (M j) (t j) = closure {a}) :
    ((commonZero M t).support : Set X) = closure {a} := by
  rw [commonZero, Scheme.IdealSheafData.support_iSup, TopologicalSpace.Closeds.coe_iInf]
  exact hset

/-- A point of `closure {a}` is cut out by a prime of `𝒪_{X,x}`: `a` is a generization of `x`. -/
theorem exists_fromSpecStalk_eq {x a : X} (hx : x ∈ closure {a}) :
    ∃ q : PrimeSpectrum (X.presheaf.stalk x), X.fromSpecStalk x q = a := by
  have : a ⤳ x := specializes_iff_mem_closure.mpr hx
  have h : a ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]; exact this
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq⟩

/-- If the stalk of `I` at `x` lies in a prime `Q`, the point cut out by `Q` lies in `V(I)`. -/
theorem fromSpecStalk_mem_support_of_stalk_le (I : X.IdealSheafData) (x : X)
    (Q : PrimeSpectrum (X.presheaf.stalk x)) (h : IdealSheafData.stalk I x ≤ Q.asIdeal) :
    X.fromSpecStalk x Q ∈ I.support := by
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  let U : X.affineOpens := ⟨V, hV⟩
  have hxU : x ∈ U.1 := hxV
  have hfs : X.fromSpecStalk x Q = U.2.fromSpec ((Spec.map (X.presheaf.germ U.1 x hxU)) Q) :=
    by rw [← IsAffineOpen.fromSpecStalk_eq_fromSpecStalk U.2 hxU]; rfl
  have hle : I.ideal U ≤ Ideal.comap (X.presheaf.germ U.1 x hxU).hom Q.asIdeal := by
    rw [← Ideal.map_le_iff_le_comap, ← IdealSheafData.stalk_eq_map_germ I x U hxU]
    exact h
  have hmem : (Spec.map (X.presheaf.germ U.1 x hxU)) Q ∈
      PrimeSpectrum.zeroLocus (I.ideal U : Set Γ(X, U.1)) := hle
  have h1 := U.2.fromSpec_image_zeroLocus (I.ideal U : Set Γ(X, U.1))
  have h2 : U.2.fromSpec ((Spec.map (X.presheaf.germ U.1 x hxU)) Q) ∈
      X.zeroLocus (U := U.1) (I.ideal U : Set Γ(X, U.1)) ∩ U.1 := by
    rw [← h1]; exact ⟨_, hmem, rfl⟩
  have hU' : X.fromSpecStalk x Q ∈ U.1 := hfs ▸ h2.2
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hU']
  exact hfs ▸ h2.1

/-- On a curve `closure {a}` (`height a = 1`), a point `y ≠ a` of it that specializes to `x`
equals `x`. -/
theorem eq_of_mem_closure_of_specializes {a y x : X} (ha : height a = 1) (hy : y ∈ closure {a})
    (hya : y ≠ a) (hyx : y ⤳ x) : y = x := by
  have hay : a ⤳ y := specializes_iff_mem_closure.mpr hy
  have h1 : y ≤ a := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
  have h2 : x ≤ y := Scheme.le_iff_specializes.mpr hyx
  have h3 : height y < 1 := by
    have hle : height y ≤ height a := height_mono h1
    rw [← ha]
    exact height_strictMono (lt_of_le_not_ge h1 fun h => hya (hay.antisymm (Scheme.le_iff_specializes.mp h)).eq.symm) (lt_of_le_of_lt hle (by rw [ha]; exact ENat.one_lt_top))
  have h4 : height y = 0 := by simpa using h3
  have hmin : IsMin y := height_eq_zero.mp h4
  exact (hyx.antisymm (Scheme.le_iff_specializes.mp (hmin h2))).eq

/-- The point cut out by the maximal ideal of `𝒪_{X,x}` is `x`, and conversely only it does. -/
theorem fromSpecStalk_eq_self_iff {x : X} (Q : PrimeSpectrum (X.presheaf.stalk x)) :
    X.fromSpecStalk x Q = x ↔ Q.asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  have inj := (X.fromSpecStalk x).isEmbedding.injective
  constructor
  · intro h
    have : Q = IsLocalRing.closedPoint (X.presheaf.stalk x) :=
      inj (h.trans Scheme.fromSpecStalk_closedPoint.symm)
    rw [this]; rfl
  · intro h
    have : Q = IsLocalRing.closedPoint (X.presheaf.stalk x) := PrimeSpectrum.ext h
    rw [this]; exact Scheme.fromSpecStalk_closedPoint

/-- **Primes over a curve.**  If `V(I) = closure {a} ∋ x` (a curve, `height a = 1`), then
a prime `Q` of `𝒪_{X,x}` containing `I_x` is either the prime `q` of the generic point `a`
or the maximal ideal. -/
theorem prime_eq_or_eq_maximal {I : X.IdealSheafData} {a : X} (ha : height a = 1)
    (hI : (I.support : Set X) = closure {a}) {x : X} (q : PrimeSpectrum (X.presheaf.stalk x))
    (hq : X.fromSpecStalk x q = a) (Q : PrimeSpectrum (X.presheaf.stalk x))
    (hQ : IdealSheafData.stalk I x ≤ Q.asIdeal) :
    Q = q ∨ Q.asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  have inj := (X.fromSpecStalk x).isEmbedding.injective
  have hmem : X.fromSpecStalk x Q ∈ closure {a} := by
    rw [← hI]; exact fromSpecStalk_mem_support_of_stalk_le I x Q hQ
  have hspec : X.fromSpecStalk x Q ⤳ x := by
    have : X.fromSpecStalk x Q ∈ Set.range (X.fromSpecStalk x) := ⟨Q, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  by_cases h : X.fromSpecStalk x Q = a
  · left; exact inj (h.trans hq.symm)
  · right
    exact (fromSpecStalk_eq_self_iff Q).1 (eq_of_mem_closure_of_specializes ha hmem h hspec)

/-- `I_x ⊆ q` when `V(I) = closure {a}` and `q` cuts out `a`. -/
theorem stalk_le_of_support_eq {I : X.IdealSheafData} {a : X}
    (hI : (I.support : Set X) = closure {a}) {x : X} (q : PrimeSpectrum (X.presheaf.stalk x))
    (hq : X.fromSpecStalk x q = a) : IdealSheafData.stalk I x ≤ q.asIdeal := by
  subst hq
  have hsupp : I.support = TopologicalSpace.Closeds.closure {X.fromSpecStalk x q} :=
    TopologicalSpace.Closeds.ext (by simpa using hI)
  have h1 : I ≤ Stacks.Chow.integralComponentAt (X.fromSpecStalk x q) := by
    refine I.le_radical.trans (le_of_eq ?_)
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, hsupp]
    rfl
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  rw [IdealSheafData.stalk_eq_map_germ I x ⟨V, hV⟩ hxV, ← Stacks.Chow.stalkIdeal_integralComponentAt_fromSpecStalk x q,
    Scheme.IdealSheafData.stalkIdeal_eq_stalk, IdealSheafData.stalk_eq_map_germ _ x ⟨V, hV⟩ hxV]
  exact Ideal.map_mono (Scheme.IdealSheafData.le_def.mp h1 ⟨V, hV⟩)

/-- `√(I_x) = q` when `V(I) = closure {a}` is a curve, `x ∈ closure {a}`, `x ≠ a`. -/
theorem radical_stalk_eq {I : X.IdealSheafData} {a : X} (ha : height a = 1)
    (hI : (I.support : Set X) = closure {a}) {x : X} (hxa : x ≠ a)
    (q : PrimeSpectrum (X.presheaf.stalk x)) (hq : X.fromSpecStalk x q = a) :
    (IdealSheafData.stalk I x).radical = q.asIdeal := by
  apply le_antisymm
  · exact (Ideal.radical_mono (stalk_le_of_support_eq hI q hq)).trans q.isPrime.radical.le
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hP, hPprime⟩
    rcases prime_eq_or_eq_maximal ha hI q hq ⟨P, hPprime⟩ hP with h | h
    · exact (congrArg PrimeSpectrum.asIdeal h).ge
    · exact (IsLocalRing.le_maximalIdeal q.isPrime.ne_top).trans h.ge

/-- `q ≠ 𝔪_x` when `x ≠ a`. -/
theorem ne_maximalIdeal_of_ne {a x : X} (hxa : x ≠ a)
    (q : PrimeSpectrum (X.presheaf.stalk x)) (hq : X.fromSpecStalk x q = a) :
    q.asIdeal ≠ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  intro h
  apply hxa
  have := (fromSpecStalk_eq_self_iff q).2 h
  rw [hq] at this
  exact this.symm

end KLOS.CoreProof.LocalFinrank

end

module

public import LeanEval.Ore.Lie.PSp.Gauss.Tri
public import CFSG.FeitThompson.Representations.SymplecticBasesAlternatingForms

/-!
# Splitting off a hyperbolic pair

For an alternating form `ω` on `V` and `v w` with `ω v w = 1`, `hypQ ω v w = ⟨v,w⟩^⊥` and
`hypProj ω v w` is the projection of `V` onto it along `⟨v,w⟩`.
-/

public section

namespace CFSG.LeanEval.Ore.PSpGauss

open Module
open LinearMap (BilinForm)

variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `⟨v,w⟩^⊥` -/
@[expose] def hypQ (ω : BilinForm K V) (v w : V) : Submodule K V := LinearMap.ker (ω v) ⊓ LinearMap.ker (ω w)

/-- projection onto `hypQ` along `⟨v,w⟩` (valid when `ω v w = 1`): `z ↦ z - ω z w • v + ω z v • w`. -/
@[expose] def hypProj (ω : BilinForm K V) (v w : V) : V →ₗ[K] V :=
  LinearMap.id - (ω.flip w).smulRight v + (ω.flip v).smulRight w

section
variable {ω : BilinForm K V} {v w : V}

lemma alt_swap (hω : ω.IsAlt) (x y : V) : ω x y = - ω y x := by
  have h := hω (x + y)
  simp only [map_add, LinearMap.add_apply, hω x, hω y] at h
  linear_combination h

lemma mem_hypQ {z : V} : z ∈ hypQ ω v w ↔ ω v z = 0 ∧ ω w z = 0 := by
  simp [hypQ]

lemma hypProj_apply (z : V) : hypProj ω v w z = z - ω z w • v + ω z v • w := by
  simp [hypProj]

lemma hypProj_mem (hω : ω.IsAlt) (hvw : ω v w = 1) (z : V) : hypProj ω v w z ∈ hypQ ω v w := by
  have h1 := hω v
  have h2 := hω w
  have h3 : ω w v = -1 := by rw [alt_swap hω w v, hvw]
  have h4 : ω z v = - ω v z := alt_swap hω z v
  have h5 : ω z w = - ω w z := alt_swap hω z w
  rw [mem_hypQ, hypProj_apply]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, h1, h2, h3, hvw]
  constructor <;> rw [h4, h5] <;> ring

lemma hypProj_of_mem (hω : ω.IsAlt) {z : V} (hz : z ∈ hypQ ω v w) : hypProj ω v w z = z := by
  rw [mem_hypQ] at hz
  have h1 : ω z w = - ω w z := alt_swap hω z w
  have h2 : ω z v = - ω v z := alt_swap hω z v
  rw [hypProj_apply, h1, h2, hz.1, hz.2]; simp

lemma decomp (hω : ω.IsAlt) (hvw : ω v w = 1) (z : V) :
    z = ω z w • v - ω z v • w + hypProj ω v w z := by
  rw [hypProj_apply]; abel

lemma restrict_isAlt (hω : ω.IsAlt) (Q : Submodule K V) : (ω.restrict Q).IsAlt := by
  intro x
  exact hω x

lemma restrict_hypQ_sep (hω : ω.IsAlt) (hnd : ω.SeparatingLeft) (hvw : ω v w = 1) :
    (ω.restrict (hypQ ω v w)).SeparatingLeft := by
  intro ⟨q, hq⟩ hq0
  rw [mem_hypQ] at hq
  have key : ∀ z, ω q z = 0 := by
    intro z
    have hz := decomp hω hvw z
    have hm := hypProj_mem hω hvw z
    have := hq0 ⟨_, hm⟩
    simp at this
    conv_lhs => rw [hz]
    rw [map_add, map_sub, map_smul, map_smul, this]
    have h1 : ω q v = - ω v q := alt_swap hω q v
    have h2 : ω q w = - ω w q := alt_swap hω q w
    rw [h1, h2, hq.1, hq.2]; simp
  have : q = 0 := hnd q key
  exact Subtype.ext this

lemma finrank_hypQ [FiniteDimensional K V] (hω : ω.IsAlt) (hvw : ω v w = 1) :
    finrank K (hypQ ω v w) + 2 = finrank K V := by
  let f : V →ₗ[K] (Fin 2 → K) := LinearMap.pi ![ω v, ω w]
  have hker : LinearMap.ker f = hypQ ω v w := by
    ext z
    simp only [LinearMap.mem_ker, mem_hypQ, f]
    constructor
    · intro h
      exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
    · rintro ⟨h0, h1⟩
      ext i; fin_cases i <;> simp [h0, h1]
  have hsurj : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    have h1 := hω v
    have h2 := hω w
    have h3 : ω w v = -1 := by rw [alt_swap hω w v, hvw]
    refine ⟨y 0 • w - y 1 • v, ?_⟩
    ext i; fin_cases i <;> simp [f, h1, h2, h3, hvw]
  have := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, hsurj, finrank_top] at this
  simp at this
  omega

end

end CFSG.LeanEval.Ore.PSpGauss

module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.MaxClassDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.MaxClassCongr
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.OrbitBound
public import CFSG.Open.StatedDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.CharTransitive
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.OMinusEichler

/-!
# Minimal index of the orthogonal groups (node M-O)

`q ^ n ≤ 4 m(G)²` for `G = PΩ_{2n+1}(q)` (`StatedQuadOdd n K`), `PΩ⁺_{2n}(q)` (`StatedQuadPlus n K`)
and `PΩ⁻_{2n}(q)` (`StatedQuadMinus n K b c`), as `CFSG.Open.StatedProj (CFSG.Open.StatedOmega Q)`.
Landazuri–Seitz in permutation form: for an isotropic vector `e` (a coordinate vector of the
hyperbolic part) with partner `f`, `W = ⟨e, f⟩^⊥` (dimension `N - 2`), the Siegel/Eichler
transformations `x_w : e ↦ e, v ↦ v + B(v, e)·w ... ` (`w ∈ W`; the unipotent radical of the
stabiliser of `⟨e⟩`) form an elementary abelian group `Z ≅ W` inside `Ω` (they are commutators),
and `L ⊇ Ω(W)` acts on `Z` as on `W`. The characters of `W` are `w ↦ Tr(B(u, w))`, `u ∈ W`, and
`Ω(W)` (dimension `≥ 5` for `n ≥ 3`… or use the full stabiliser `SO(W)` intersected with `Ω`)
has orbits on nonzero `u` of size `≥ q^{N-3}/2` (`N = dim`, vectors of a fixed norm), which is
`≥ q^{n/2}/2`. Each of the three theorems may be done separately.
-/

@[expose] public section

namespace RandomGeneration

open CFSG.Open OMinus CharTransitive in
/-- The bound for `PΩ⁻_{2(d+2)}(q)` in the coordinates `GP K d b c`. -/
theorem pomegaMinus_aux (K : Type) [Field K] [Fintype K] (d : ℕ) (hd : 2 ≤ d) (b c : K)
    [IsSimpleGroup (GP K d b c)] :
    Fintype.card K ^ (d + 2) ≤ 4 * minMaxIndex (GP K d b c) ^ 2 := by
  classical
  set p := ringChar K with hp
  haveI : CharP K p := ringChar.charP K
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  haveI : Finite (GP K d b c) := inferInstance
  have hinj := epsHom_injective b c hd
  let γ : Fin d → (Fin d → K) → GP K d b c := fun k a =>
    if h : a k = 0 then Classical.choose (real_all b c hd k a h) else 1
  have hγ : ∀ k a, a k = 0 → ∀ w, γ k a * epsHom b c hd w * (γ k a)⁻¹ =
      epsHom b c hd (shearHom k a w) := by
    intro k a ha w
    have := Classical.choose_spec (real_all b c hd k a ha) w
    simpa [γ, ha] using this
  have hbound : Fintype.card K ^ d ≤ minMaxIndex (GP K d b c) := by
    apply le_minMaxIndex_of_faithful
    intro Ω _ _ _
    have := le_card_of_character_orbits (G := GP K d b c) (Ω := Ω) p (epsHom b c hd).range
      (genSub γ) ?_ ?_ ?_ (genSub_le_normalizer hγ) (Fintype.card K ^ d - 1)
      (fun χ hχ => card_le_ncard hd hinj hγ χ hχ)
    · have hpos : 0 < Fintype.card K ^ d := by positivity
      omega
    · intro hZ
      have h1 : epsHom b c hd (Multiplicative.ofAdd (Pi.single ⟨0, by omega⟩ 1 : Fin d → K)) = 1 := by
        have : epsHom b c hd (Multiplicative.ofAdd (Pi.single ⟨0, by omega⟩ 1 : Fin d → K)) ∈
            (epsHom b c hd).range := ⟨_, rfl⟩
        rw [hZ] at this
        exact this
      have h3 := hinj (h1.trans (map_one _).symm)
      have h4 := congrFun (Multiplicative.ofAdd.injective h3) ⟨0, by omega⟩
      simp at h4
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm]
    · rintro _ ⟨a, rfl⟩
      rw [← map_pow, pow_eq_one_of_charP, map_one]
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  calc Fintype.card K ^ (d + 2) ≤ Fintype.card K ^ (2 * d) :=
        Nat.pow_le_pow_right hq (by omega)
    _ = (Fintype.card K ^ d) ^ 2 := by rw [pow_mul']
    _ ≤ minMaxIndex (GP K d b c) ^ 2 := Nat.pow_le_pow_left hbound 2
    _ ≤ 4 * minMaxIndex (GP K d b c) ^ 2 := by omega

/-- **Node M-O3**: `q ^ n ≤ 4 m(PΩ⁻_{2n}(q))²`. -/
theorem pomegaMinus_card_pow_le_minMaxIndex (K : Type) [Field K] [Fintype K] (n : ℕ) (hn : 4 ≤ n)
    (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    [IsSimpleGroup
      (CFSG.Open.StatedProj (CFSG.Open.StatedOmega (CFSG.Open.StatedQuadMinus n K b c)))] :
    Fintype.card K ^ n ≤ 4 * minMaxIndex
      (CFSG.Open.StatedProj (CFSG.Open.StatedOmega (CFSG.Open.StatedQuadMinus n K b c))) ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  rename_i hS
  haveI : IsSimpleGroup (OMinus.GP K d b c) := hS
  exact pomegaMinus_aux K d (by omega) b c

end RandomGeneration

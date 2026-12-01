module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.MaxClassDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.MaxClassCongr
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.OrbitBound
public import CFSG.Open.StatedDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.CharTransitive
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.MinIndex.OOddUnipotent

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

open CFSG.Open in
/-- Shortcut for the group structure on `PΩ_{2n+1}(K)`; the generic search through
`Subgroup.subgroupOf` normality is slow. -/
private instance statedProjOmegaOddGroup (n : ℕ) (K : Type) [Field K] :
    Group (StatedProj (StatedOmega (StatedQuadOdd n K))) :=
  QuotientGroup.Quotient.group _

open CFSG.Open in
private instance statedProjOmegaOddInv (n : ℕ) (K : Type) [Field K] :
    Inv (StatedProj (StatedOmega (StatedQuadOdd n K))) :=
  (statedProjOmegaOddGroup n K).toInv

open CFSG.Open OOdd CharTransitive in
/-- The homomorphisms `ε`, `γ` realise the shear action on the Eichler group. -/
private theorem exists_levi_data (K : Type) [Field K] (m : ℕ) (h2 : (2 : K) ≠ 0) :
    ∃ γ : Fin m → (Fin m → K) → StatedProj (StatedOmega (StatedQuadOdd (m + 1) K)),
      ∀ k c, c k = 0 → ∀ w, γ k c * epsHom h2 w * (γ k c)⁻¹ = epsHom h2 (shearHom k c w) := by
  classical
  refine ⟨fun k c => if hc : c k = 0 then
    QuotientGroup.mk (⟨gamEl k c hc, gamEl_mem_omega h2 k c hc⟩ :
      StatedOmega (StatedQuadOdd (m + 1) K)) else 1, ?_⟩
  intro k c hc w
  induction w using Multiplicative.rec with
  | ofAdd w =>
    simp only [hc, dite_true]
    rw [epsHom_apply]
    show QuotientGroup.mk _ * QuotientGroup.mk _ * (QuotientGroup.mk _)⁻¹ = _
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    show QuotientGroup.mk _ = QuotientGroup.mk _
    congr 1
    exact Subtype.ext (gamEl_conj_epsEl k c hc w)

open CFSG.Open OOdd CharTransitive in
/-- **Node M-O1**: `q ^ n ≤ 4 m(PΩ_{2n+1}(q))²` (`q` odd). -/
theorem pomegaOdd_card_pow_le_minMaxIndex (K : Type) [Field K] [Fintype K] (n : ℕ) (hn : 3 ≤ n)
    (hK : ringChar K ≠ 2)
    [IsSimpleGroup (CFSG.Open.StatedProj (CFSG.Open.StatedOmega (CFSG.Open.StatedQuadOdd n K)))] :
    Fintype.card K ^ n ≤ 4 * minMaxIndex
      (CFSG.Open.StatedProj (CFSG.Open.StatedOmega (CFSG.Open.StatedQuadOdd n K))) ^ 2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  obtain ⟨γ, hγ⟩ := exists_levi_data K m h2
  set p := ringChar K with hp
  haveI : CharP K p := ringChar.charP K
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  haveI : Finite (StatedProj (StatedOmega (StatedQuadOdd (m + 1) K))) := inferInstance
  have hinj := epsHom_injective (m := m) h2
  have hbound : Fintype.card K ^ m ≤ minMaxIndex (StatedProj (StatedOmega (StatedQuadOdd (m + 1) K))) := by
    apply le_minMaxIndex_of_faithful
    intro Ω _ _ _
    have := le_card_of_character_orbits (G := StatedProj (StatedOmega (StatedQuadOdd (m + 1) K))) (Ω := Ω) p (epsHom h2).range (genSub γ)
      ?_ ?_ ?_ (genSub_le_normalizer hγ) (Fintype.card K ^ m - 1)
      (fun χ hχ => card_le_ncard hm hinj hγ χ hχ)
    · have hpos : 0 < Fintype.card K ^ m := by positivity
      omega
    · intro hZ
      have h1 : epsHom h2 (Multiplicative.ofAdd (Pi.single ⟨0, by omega⟩ 1 : Fin m → K)) = 1 := by
        have : epsHom h2 (Multiplicative.ofAdd (Pi.single ⟨0, by omega⟩ 1 : Fin m → K)) ∈
            (epsHom h2).range := ⟨_, rfl⟩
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
  calc Fintype.card K ^ (m + 1) ≤ Fintype.card K ^ (2 * m) :=
        Nat.pow_le_pow_right hq (by omega)
    _ = (Fintype.card K ^ m) ^ 2 := by rw [pow_mul']
    _ ≤ minMaxIndex (StatedProj (StatedOmega (StatedQuadOdd (m + 1) K))) ^ 2 := Nat.pow_le_pow_left hbound 2
    _ ≤ 4 * minMaxIndex (StatedProj (StatedOmega (StatedQuadOdd (m + 1) K))) ^ 2 := by omega

end RandomGeneration

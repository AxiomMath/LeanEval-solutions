module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Basic
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.PA.Main
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.PB.Main

set_option maxSynthPendingDepth 3

/-!
# Node EX-P: from an endomorphism `γ` with `γ² - sγ + m = 0` in characteristic `p` to a curve over
`F_q` with trace `t` (Deuring's argument, TauCeti)

Let `κ` be algebraically closed of characteristic `p ≥ 5`, `Ē/κ` elliptic with an endomorphism
`γ` satisfying `γ² - (t + 2c) γ + (c² + t c + q) = 0`, where `q = pⁿ`, `p ∤ t`, `t² < 4q`. Put
`π̄ = γ - c`, so `π̄² - t π̄ + q = 0`.
1. (EX-P1) `deg π̄ = q`, `π̂̄ = t - π̄` (an endomorphism root of an irreducible quadratic: degree =
   constant term, dual = trace minus it; TauCeti `Dual/Degree.lean`, degree form).
2. (EX-P2) the invariant-differential character `End(Ē) → κ` (TauCeti `Isogeny/Differential.lean`,
   `Hom/Differential.lean`) is a ring hom; since `t ≠ 0` in `κ`, exactly one of `π̄`, `t - π̄` is
   inseparable; replace `π̄` by `t - π̄` if needed.
3. (EX-P3) the inseparable one is purely inseparable: `#ker[q](κ) ≤ q`, the other one is separable of
   degree `q` hence has `q` kernel points, and `π̄ ∘ π̂̄ = [q]` with `π̂̄` surjective on points.
4. (EX-P4) purely inseparable of degree `q` ⇒ `π̄ = λ ∘ Frob_q` (TauCeti
   `RelativeFrobenius/Factorisation.lean`), so `j(Ē)^q = j(Ē)`, i.e. `j ∈ F_q ⊆ κ`.
5. (EX-P5) a short model `W₀ = shortW a b` over `F_q` with `j(W₀) = j(Ē)`, and `W₀ ≅ Ē` over `κ`.
6. (EX-P6) twist: `π̄` transported to `W₀` is `u ∘ Φ` (`Φ` the `q`-Frobenius, `u ∈ Aut_κ(W₀)`, a root of
   unity acting by `(x, y) ↦ (ζ² x, ζ³ y)`); `(a, b) ↦ (v⁴ a, v⁶ b)` with `v^(q-1) = ζ` gives a model
   over `F_q` whose Frobenius is `π̄`.
7. (EX-P7) its trace is `t` (`Φ² - aΦ + q = 0` and `π̄² - tπ̄ + q = 0` with `Φ = π̄` in the domain
   `End`), and `traceFrob = frobeniusTrace` for short curves.
-/

@[expose] public section

namespace RamanujanPetersson

open TauCeti.Isogeny in
/-- **Node EX-P-A** (steps 1–3): a purely inseparable root `π̄` of `X² - tX + q` in `End(Ē)`. -/
theorem exists_separableDegree_eq_one_root (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [DecidableEq κ]
    (W : WeierstrassCurve κ) [W.IsElliptic] (c : ℤ)
    (γ : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hγ : γ * γ - (t + 2 * c) • γ + (c ^ 2 + t * c + (p : ℤ) ^ n) • (1 : TauCeti.Isogeny.Hom
      W.toAffine W.toAffine) = 0) :
    ∃ φ : TauCeti.Isogeny W.toAffine W.toAffine, φ.separableDegree = 1 ∧
      Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W.toAffine W.toAffine) = 0 := by
  have : Fact (p.Prime) := inferInstance
  refine exists_sepDeg_one_aux p n hn t hpt ht W (γ - c • (1 : Hom W.toAffine W.toAffine)) ?_
  rw [← hγ]
  simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_smul, add_smul]
  module

open TauCeti.Isogeny in
/-- **Node EX-P-B** (steps 4–7): a purely inseparable root of `X² - tX + q` gives `j ∈ F_q`, a model
over `F_q` and, after twisting, a short curve over `F_q` of trace `t`. -/
theorem exists_traceFrob_eq_of_separableDegree_eq_one (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [DecidableEq κ]
    (W : WeierstrassCurve κ) [W.IsElliptic] (φ : TauCeti.Isogeny W.toAffine W.toAffine)
    (hφ : φ.separableDegree = 1)
    (hrel : Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W.toAffine W.toAffine) = 0) :
    ∃ x : GaloisField p n × GaloisField p n,
      4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
  exact PB.exists_traceFrob_eq p hp5 n hn t ht W φ hφ hrel

/-- **Node EX-P.** -/
theorem exists_traceFrob_eq_of_endomorphism (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [DecidableEq κ]
    (W : WeierstrassCurve κ) [W.IsElliptic] (c : ℤ)
    (γ : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hγ : γ * γ - (t + 2 * c) • γ + (c ^ 2 + t * c + (p : ℤ) ^ n) • (1 : TauCeti.Isogeny.Hom
      W.toAffine W.toAffine) = 0) :
    ∃ x : GaloisField p n × GaloisField p n,
      4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
  obtain ⟨φ, hφ, hrel⟩ := exists_separableDegree_eq_one_root p hp5 n hn t hpt ht W c γ hγ
  exact exists_traceFrob_eq_of_separableDegree_eq_one p hp5 n hn t ht W φ hφ hrel

end RamanujanPetersson

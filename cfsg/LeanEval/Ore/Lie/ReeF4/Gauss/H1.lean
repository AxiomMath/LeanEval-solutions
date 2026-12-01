module

public import LeanEval.Ore.Lie.ReeF4.Gauss.Steps
public import LeanEval.Ore.Lie.ReeF4.Gauss.RankOneSL2
public import LeanEval.Ore.Lie.ReeF4.Gauss.SzTorus
public import LeanEval.Ore.Lie.ReeF4.Gauss.Step0
public import LeanEval.Ore.Lie.ReeF4.Gauss.Step1
public import LeanEval.Ore.Lie.GaussAbstract.Iterate
public import CFSG.LocalAnalysis.SectionRank.LargeRee.Torus

/-!
# ²F₄: eating the torus part (S2b / H1′)

`ree4_h1` follows from `iterate_of_step` over the two relative simple orbits:

* orbit 0 = `{α₁,α₄}` (SL₂-type, `X₀ = {ucElt (single 0 a)}`, torus `T₀ = reeTorus (fi 0)`),
* orbit 1 = `{α₂,α₃}` (Suzuki-type, `X₁ = {ucElt (single 1 b + single 2 c)}`, torus `T₁ = reeTorus (fi 1)`),

with the invariant
`Inv 0 = (V∈V, T∈H, x₀≠0)`, `Inv 1 = (V∈V, T∈T₁)`, `Inv 2 = (V∈V, T=1, U∈U)`.
The two step lemmas `ree4_h1_step0`, `ree4_h1_step1` are the leaves.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- **(d″) [sorried; task for the (d) worker]** Rank-one Gauss for the Suzuki-type orbit *with the
torus part*: in `L₁ = ⟨X₁, Y₁⟩` (≅ Sz(K)), every `y·T·x` with `x ∈ X₁` (also `x = 1`), `y ∈ Y₁`, `T ∈ T₁` is
conjugate by an element of `L₁` into `Y₁ · X₁`.  (SL₂ analogue: `y t x` has trace `t+t⁻¹+ctb`, and
every such non-identity element is conjugate to `y(c') x(b')` with `b'c' = trace − 2`.)
A proof route: the torus part of `x y` takes every value of `T₁` as `y` varies
(explicit norm `ν`), plus the two-step `stepR/stepX` pattern of `GaussAbstract`.  If this is false
for some `T` (hypotheses missing), report the counterexample. -/
theorem sz_torus_gauss (hm : 1 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {x : reeFixed ReeTag.F4 K m} (hx : x ∈ blockX (K := K) m 1)
    {y : reeFixed ReeTag.F4 K m} (hy : y ∈ szY m K) {T : reeFixed ReeTag.F4 K m}
    (hT : T ∈ reeTor1 hK) :
    ∃ g ∈ blockX (K := K) m 1 ⊔ szY m K, ∃ y'' ∈ szY m K, ∃ x'' ∈ blockX (K := K) m 1,
      g * (y * T * x) * g⁻¹ = y'' * x'' := by
  exact sz_torus_gauss_core hm hK hx hy hT

/-- Invariant of the two-step iteration. -/
@[expose] def H1Inv (hK : Nat.card K = 2 ^ (2 * m + 1)) (j : ℕ) (V T U : reeFixed ReeTag.F4 K m) :
    Prop :=
  V ∈ reeF4V m K ∧
    (j = 0 → T ∈ reeTorusPart ReeTag.F4 K m ∧ ∃ x : Fin 12 → K, U = ucElt hK x ∧ x 0 ≠ 0) ∧
    (j = 1 → T ∈ reeTor1 hK ∧ U ∈ reeUnipPart ReeTag.F4 K m) ∧
    (2 ≤ j → T = 1 ∧ U ∈ reeUnipPart ReeTag.F4 K m)

/-- **Orbit 0 step [sorried].**  Conjugate (by `x₀(s)·y₀(-c₀)`, `rank_one_sl2`, avoiding the bad
parameters by polynomial avoidance using the triangularity `mulCoord_tri` and the torus action
`uc_conj_torus`) so that the `T₀`-component of the torus part disappears and `x₁ ≠ 0` persists.
Template: `GaussAbstract.stepR/stepX/step`; needs `Rad₀ = {z₀ = 0}` normalised by `X₀,Y₀`. -/
theorem ree4_h1_step0 (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {V T : reeFixed ReeTag.F4 K m} (x : Fin 12 → K) (hV : V ∈ reeF4V m K)
    (hT : T ∈ reeTorusPart ReeTag.F4 K m) (hx0 : x 0 ≠ 0) :
    ∃ kk V' T' U' : reeFixed ReeTag.F4 K m, V' ∈ reeF4V m K ∧ T' ∈ reeTor1 hK ∧
      U' ∈ reeUnipPart ReeTag.F4 K m ∧ kk * (V * T * ucElt hK x) * kk⁻¹ = V' * T' * U' := by
  exact ree4_h1_step0_proof hm hK x hV hT hx0

/-- **Orbit 1 step [sorried].**  Same for the Suzuki-type orbit; needs the Sz rank-one identity with
*explicit torus part* (`x y = y' · reeTorus(fi 1)(ν) · x'`), which the group-level
`sz_gauss_coord` does not provide. -/
theorem ree4_h1_step1 (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {V T U : reeFixed ReeTag.F4 K m} (hV : V ∈ reeF4V m K)
    (hT : T ∈ reeTor1 hK) (hU : U ∈ reeUnipPart ReeTag.F4 K m) :
    ∃ kk V' U' : reeFixed ReeTag.F4 K m, V' ∈ reeF4V m K ∧ U' ∈ reeUnipPart ReeTag.F4 K m ∧
      kk * (V * T * U) * kk⁻¹ = V' * U' := by
  exact ree4_h1_step1_proof hK hm hV hT hU

theorem ree4_h1_proof (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {v t : reeFixed ReeTag.F4 K m} (x : Fin 12 → K) (hv : v ∈ reeF4V m K)
    (ht : t ∈ reeTorusPart ReeTag.F4 K m) (hx : x 0 ≠ 0) :
    ∃ c v' u' : reeFixed ReeTag.F4 K m, v' ∈ reeF4V m K ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧
      c * (v * t * ucElt hK x) * c⁻¹ = v' * u' := by
  have key := GaussAbstract.iterate_of_step (⊤ : Subgroup (reeFixed ReeTag.F4 K m))
    (reeF4V m K) (reeUnipPart ReeTag.F4 K m) 2 (H1Inv hK)
    (fun V T U h => by
      obtain ⟨hV, -, -, h2⟩ := h
      obtain ⟨hT, hU⟩ := h2 le_rfl
      exact ⟨hV, hT, hU⟩)
    (fun j hj V T U h => by
      obtain ⟨hV, h0, h1, -⟩ := h
      interval_cases j
      · obtain ⟨hT, x, rfl, hx0⟩ := h0 rfl
        obtain ⟨kk, V', T', U', hV', hT', hU', e⟩ := ree4_h1_step0 hm hK x hV hT hx0
        exact ⟨kk, Subgroup.mem_top _, V', T', U', e, hV', by intro h; omega,
          fun _ => ⟨hT', hU'⟩, by intro h; omega⟩
      · obtain ⟨hT, hU⟩ := h1 rfl
        obtain ⟨kk, V', U', hV', hU', e⟩ := ree4_h1_step1 hm hK hV hT hU
        exact ⟨kk, Subgroup.mem_top _, V', 1, U', by rw [e]; group, hV', by intro h; omega,
          by intro h; omega, fun _ => ⟨rfl, hU'⟩⟩)
    2 0 rfl v t (ucElt hK x) ⟨hv, fun _ => ⟨ht, x, rfl, hx⟩, by intro h; omega,
      by intro h; omega⟩
  obtain ⟨kk, -, V', U', hV', hU', e⟩ := key
  exact ⟨kk, V', U', hV', hU', e⟩

/-- Same statement as `ree4_h1` in `Gauss/Steps.lean` (only `x 0 ≠ 0` is used from `SimpleNeU x`);
`ree4_h1_final` is the proved version. -/
theorem ree4_h1_final (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {v t : reeFixed ReeTag.F4 K m} (x : Fin 12 → K) (hv : v ∈ reeF4V m K)
    (ht : t ∈ reeTorusPart ReeTag.F4 K m) (hx : SimpleNeU x) :
    ∃ c v' u' : reeFixed ReeTag.F4 K m, v' ∈ reeF4V m K ∧ u' ∈ reeUnipPart ReeTag.F4 K m ∧
      c * (v * t * Ree4.ucElt hK x) * c⁻¹ = v' * u' :=
  ree4_h1_proof hm hK x hv ht hx

end CFSG.LeanEval.Ore

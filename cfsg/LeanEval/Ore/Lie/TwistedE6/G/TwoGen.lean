module

public import LeanEval.Ore.Lie.TwistedE6.G.Z2Tor

/-!
# ²E₆(2): the 24 explicit generators of `G1two` (indexing data)

E₆ root indices `j` refer to `(Tag.rootCertificate .E6).root j`.  The 12 `ρ`-fixed weight-0 roots and the
6 `ρ`-pairs (`j' = ρ j`) of the ²D₄ Levi (coordinates `nd 0`, `nd 5` zero).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal CFSG.ClassicalInvolution.ModelFacts

/-- E₆ root indices of the `ρ`-fixed weight-0 roots -/
@[expose] def fixL : List ℕ := [1, 3, 8, 9, 12, 19, 23, 32, 34, 41, 43, 50]
/-- E₆ root indices of the `ρ`-pairs -/
@[expose] def pairL : List (ℕ × ℕ) := [(2, 4), (10, 14), (11, 13), (20, 21), (22, 24), (30, 31)]

@[expose] def rv (j : ℕ) : Fin (Tag.rank .E6) → ℤ := (Tag.rootCertificate .E6).root j

theorem roots_length : (Tag.rootCertificate .E6).roots.length = 72 := by decide +kernel

theorem fixL_lt : ∀ j ∈ fixL, j < (Tag.rootCertificate .E6).roots.length := by
  rw [roots_length]; decide

theorem pairL_lt : ∀ p ∈ pairL, p.1 < (Tag.rootCertificate .E6).roots.length ∧
    p.2 < (Tag.rootCertificate .E6).roots.length := by
  rw [roots_length]; decide

theorem fixL_rho : ∀ j ∈ fixL, rhoIdx j = j := by decide +kernel

theorem pairL_rho : ∀ p ∈ pairL, rhoIdx p.1 = p.2 ∧ rhoIdx p.2 = p.1 ∧ p.1 ≠ p.2 := by
  decide +kernel

theorem fixL_wt0 : ∀ j ∈ fixL, rv j (nd 0) = 0 ∧ rv j (nd 5) = 0 := by decide +kernel

theorem pairL_wt0 : ∀ p ∈ pairL, (rv p.1 (nd 0) = 0 ∧ rv p.1 (nd 5) = 0) := by decide +kernel

/-- every weight-0 `E₆` root is in the list or the `ρ`-partner of a listed pair root -/
theorem cover72 : ∀ j < 72, (rv j (nd 0) = 0 ∧ rv j (nd 5) = 0) →
    j ∈ fixL ∨ ∃ p ∈ pairL, j = p.1 ∨ j = p.2 := by decide +kernel

@[expose] def fixIdx (i : Fin 12) : ℕ := fixL.getD i 0
@[expose] def pairIdx (i : Fin 6) : ℕ × ℕ := pairL.getD i (0, 0)

theorem fixIdx_mem : ∀ i : Fin 12, fixIdx i ∈ fixL := by decide +kernel
theorem pairIdx_mem : ∀ i : Fin 6, pairIdx i ∈ pairL := by decide +kernel
theorem fixL_exists : ∀ j ∈ fixL, ∃ i : Fin 12, fixIdx i = j := by decide +kernel
theorem pairL_exists : ∀ p ∈ pairL, ∃ i : Fin 6, pairIdx i = p := by decide +kernel

theorem rv_isRoot {j : ℕ} (hj : j < 72) : IsRoot .E6 (rv j) :=
  RootCertificate.isRoot_root (Tag.rootCertificate_check .E6) j (by rw [roots_length]; exact hj)

theorem rho_rv {j : ℕ} (hj : j < 72) : TwistedE6.rho (rv j) = rv (rhoIdx j) :=
  ((rhoIdx_spec (by rw [roots_length]; exact hj)).2).symm

theorem rho_rv_fix {j : ℕ} (hj : j ∈ fixL) : TwistedE6.rho (rv j) = rv j := by
  have hj72 : j < 72 := by
    have := fixL_lt j hj; rwa [roots_length] at this
  rw [rho_rv hj72, fixL_rho j hj]

theorem rho_rv_pair {p : ℕ × ℕ} (hp : p ∈ pairL) : TwistedE6.rho (rv p.1) = rv p.2 := by
  have h72 : p.1 < 72 := by
    have := (pairL_lt p hp).1; rwa [roots_length] at this
  rw [rho_rv h72, (pairL_rho p hp).1]

theorem rho_rv_pair' {p : ℕ × ℕ} (hp : p ∈ pairL) : TwistedE6.rho (rv p.2) = rv p.1 := by
  have h72 : p.2 < 72 := by
    have := (pairL_lt p hp).2; rwa [roots_length] at this
  rw [rho_rv h72, (pairL_rho p hp).2.1]

theorem pairL_rv_ne : ∀ p ∈ pairL, rv p.1 ≠ rv p.2 := by decide +kernel

theorem rho_rv_pair_ne {p : ℕ × ℕ} (hp : p ∈ pairL) : TwistedE6.rho (rv p.1) ≠ rv p.1 := by
  rw [rho_rv_pair hp]
  exact (pairL_rv_ne p hp).symm

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- the 12 `ρ`-fixed root elements `x_j(1)` -/
@[expose] def gFix (i : Fin 12) : fixedGroup k θ :=
  xFixed θ (rv_isRoot (by have := fixL_lt _ (fixIdx_mem i); rwa [roots_length] at this))
    (rho_rv_fix (fixIdx_mem i)) 1 (map_one θ)

/-- the pair elements `x_j(c) x_{ρ j}(θ c)` -/
@[expose] def gPair (i : Fin 6) (c : k) : fixedGroup k θ :=
  xPair θ hθ (rv_isRoot (by have := (pairL_lt _ (pairIdx_mem i)).1; rwa [roots_length] at this))
    (rho_rv_pair_ne (pairIdx_mem i)) c

/-- the 24 generators, in the cover worker's order: the 12 fixed roots, then for each pair the
`c = 1` and the `c = ω` element. -/
@[expose] def gens (ω : k) : Fin 24 → fixedGroup k θ :=
  Fin.append (gFix (θ := θ)) (fun i : Fin 12 => gPair hθ ⟨i.val / 2, by omega⟩ (if i.val % 2 = 0 then 1 else ω))

end CFSG.LeanEval.Ore.TwistedE6Core

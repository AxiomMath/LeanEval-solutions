module

public import CFSG.Sporadic.HNSchreier.Faithful
public import LeanEval.Ore.Sporadic.HN5b.Orbit
public import LeanEval.Ore.Sporadic.HN5b.OMat
public import LeanEval.Ore.Sporadic.HN5b.OOrb
import Mathlib.Algebra.BigOperators.Intervals

/-! The orbit `Ω₂` as a `JH`-set, from the abstract facts established by the kernel checks. -/

public section

namespace HN5b

open CFSG.Sporadic.HNSchreier Matrix

/-- `JH` acts on `F_5^133` by matrix multiplication -/
noncomputable instance vecAction : MulAction JH (Fin 133 → ZMod 5) where
  smul g v := matJ g *ᵥ v
  one_smul v := by
    show matJ 1 *ᵥ v = v
    have : matJ (1 : JH) = 1 := rfl
    rw [this, Matrix.one_mulVec]
  mul_smul g h v := by
    show matJ (g * h) *ᵥ v = matJ g *ᵥ (matJ h *ᵥ v)
    have : matJ (g * h) = matJ g * matJ h := rfl
    rw [this, Matrix.mulVec_mulVec]

theorem smul_vec' (g : JH) (v : Fin 133 → ZMod 5) : g • v = matJ g *ᵥ v := rfl

/-- the key vector of lane `r` -/
@[expose] noncomputable def keyV (xs : ℕ → ℕ → ℕ) (r : ℕ) : Fin 133 → ZMod 5 :=
  fun j => ((xs j.val r : ℕ) : ZMod 5)

theorem mulVec_key {n : ℕ} {xs : ℕ → ℕ → ℕ} {α β : ℕ → ℕ} (F : OrbFacts n xs α β) {r : ℕ} (hr : r < n)
    (M : Matrix (Fin 133) (Fin 133) (ZMod 5)) (idx : ℕ) (hM : ∀ j l, M j l = ((Om.ent Om.mats idx j.val l.val : ℕ) : ZMod 5))
    (γ : ℕ → ℕ)
    (h : ∀ j, j < 133 → (∑ i ∈ Finset.range 133, Om.ent Om.mats idx j i * xs i r) % 5 = xs j (γ r)) :
    M *ᵥ keyV xs r = keyV xs (γ r) := by
  funext j
  show ∑ l : Fin 133, M j l * keyV xs r l = _
  simp only [hM, keyV]
  rw [Fin.sum_univ_eq_sum_range (fun l => ((Om.ent Om.mats idx j.val l : ℕ) : ZMod 5) * ((xs l r : ℕ) : ZMod 5)) 133]
  have := congrArg (Nat.cast : ℕ → ZMod 5) (h j.val j.2)
  rw [ZMod.natCast_mod] at this
  rw [← this]
  push_cast
  rfl

end HN5b

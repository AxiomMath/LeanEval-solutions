module

public import LeanEval.Ore.Lie.ExcResidue.LevelGen
public import LeanEval.Ore.Lie.ExcResidue.E64Path
public import LeanEval.Ore.Lie.ExcResidue.Q4Datum
public import LeanEval.Ore.Lie.ExcResidue.Q4Glue
public import LeanEval.Ore.Lie.ExcSmall.LeviInst

/-!
# E6(4): the level torus of the A5 Levi, from the generic `LevelGen`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

/-- node `α₂`, cocharacter `ω₂^∨ = (1,2,2,3,2,1)`, level `1` -/
@[expose] def levelSpecE6 : LevelSpec Tag.E6 where
  n := ⟨1, by decide⟩
  e := ![1, 2, 2, 3, 2, 1]
  D := 1
  key := by decide +kernel

theorem LJ_E6_eq : LJ levelSpecE6 = pathSet nodeE6A5 := by
  ext i
  simp only [LJ, Set.mem_setOf_eq, pathSet, Set.mem_range]
  constructor
  · intro h
    revert h; revert i
    decide +kernel
  · rintro ⟨a, rfl⟩
    revert a
    decide +kernel

variable {K : Type} [Field K]

@[expose] def e6lev (K : Type) [Field K] (ζ : Kˣ) : ModGL Tag.E6 K := levelEltG levelSpecE6 K ζ

theorem e6lev_mem [Finite K] (ζ : Kˣ) : e6lev K ζ ∈ torusGroup Tag.E6 K := by
  have := levelEltG_mem_torusGroup (L := levelSpecE6) (K := K) ζ
  simpa [levelSpecE6, e6lev] using this

theorem e6lev_mul (ζ ζ' : Kˣ) : e6lev K ζ * e6lev K ζ' = e6lev K (ζ * ζ') :=
  levelEltG_mul ζ ζ'

theorem e6lev_one : e6lev K 1 = 1 := levelEltG_one

theorem e6lev_act (ζ : Kˣ) (d : ℤ) (x : RootModule Tag.E6 K)
    (hx : x ∈ parabolicGraded Tag.E6 K (pathSet nodeE6A5) d) :
    (e6lev K ζ : Module.End K (RootModule Tag.E6 K)) x = ((ζ ^ d : Kˣ) : K) • x := by
  rw [← LJ_E6_eq] at hx
  exact levelEltG_act ζ hx

theorem e6_hsplit [Finite K] (hK : Nat.card K = 4)
    {ε₀ : Fin 6 → Fin 6 → ℤ} {π : Matrix.SpecialLinearGroup (Fin 6) K →* ModGL Tag.E6 K}
    (hπ : PathHomSpec nodeE6A5 ε₀ π) :
    ∀ t ∈ torusGroup Tag.E6 K, ∃ (ζ : Kˣ) (D : Matrix.SpecialLinearGroup (Fin 6) K),
      t = e6lev K ζ * π D := by
  intro t ht
  have hsurj : ∀ s : Kˣ, ∃ μ : Kˣ, μ ^ levelSpecE6.e levelSpecE6.n = s := by
    intro s
    refine ⟨s ^ 2, ?_⟩
    have h3 := units_pow_three hK s
    have : levelSpecE6.e levelSpecE6.n = 2 := by decide +kernel
    rw [this, zpow_ofNat, ← pow_mul]
    calc s ^ (2 * 2) = s ^ 3 * s := by group
      _ = s := by rw [h3, one_mul]
  obtain ⟨ζ, h, hth, hJ⟩ := coset_splitG (L := levelSpecE6) hsurj ht
  have hle := closure_torus_le_range hπ (J := LJ levelSpecE6) LJ_E6_eq
  obtain ⟨D, hD⟩ := hle hJ
  exact ⟨ζ, D, by rw [hth, ← hD]; rfl⟩

end CFSG.LeanEval.Ore.ExcResidue

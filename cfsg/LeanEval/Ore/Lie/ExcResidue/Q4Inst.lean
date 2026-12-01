module

public import LeanEval.Ore.Lie.ExcResidue.RouteP4
public import LeanEval.Ore.Lie.ExcResidue.Q4Glue
public import LeanEval.Ore.Lie.ExcSmall.LeviCT5
public import LeanEval.Ore.Lie.ExcSmall.LeviInst
public import LeanEval.Ore.Lie.ExcSmall.RoutePInst

/-!
# Route P at `q = 4`: the G2 and E7 instances, from the torus inputs

`Q4TorusIn τ K node` collects what the torus specialist provides: the level-torus family `lev`,
the splitting of the torus, and a word `w` (the reflection `w^P = w₀ w₀^J`) with
`ṅ_w` inverting `lev` and flipping the path.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

/-- Torus inputs for the route-P Levi `routePJ τ`, path `node` of length `m`. -/
structure Q4TorusIn (τ : Tag) (K : Type) [Field K] {m : ℕ} (node : Fin m → Fin τ.rank) where
  lev : Kˣ → ModGL τ K
  lev_mem : ∀ ζ, lev ζ ∈ torusGroup τ K
  lev_mul : ∀ ζ ζ', lev ζ * lev ζ' = lev (ζ * ζ')
  lev_one : lev 1 = 1
  lev_act : ∀ (ζ : Kˣ) (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K (routePJ τ) d →
    (lev ζ : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x
  split : ∀ t ∈ torusGroup τ K, ∃ (ζ : Kˣ) (h : ModGL τ K), t = lev ζ * h ∧
    h ∈ Subgroup.closure {x : ModGL τ K | ∃ i ∈ routePJ τ, ∃ u : Kˣ, x = torusElt τ K i u}
  w : List (Fin τ.rank)
  hw : ∀ i k : Fin (m + 1), i ≠ k →
    wordImage τ w (pathRoot node i k) = pathRoot node (Fin.rev k) (Fin.rev i)
  inv : ∀ ζ, nWord τ K w * lev ζ * (nWord τ K w)⁻¹ = lev ζ⁻¹

variable {τ : Tag} {K : Type} [Field K] [Finite K] [CharP K 2] {m : ℕ} {node : Fin m → Fin τ.rank}

theorem q4_of_in (hp : IsPath τ m node) (hR : PathRootsOK τ node)
    (hCB : m ≤ 2 ∨ RootOps.commConstBound τ = 1) (hJ : routePJ τ = pathSet node)
    (hK : Nat.card K = 4) (hm1 : 1 ≤ m) (hcop : Nat.Coprime (m + 1) 3)
    (hrad : ∀ α ∈ parabolicRadicalRoots τ (routePJ τ), parabolicDegree τ (routePJ τ) α ≤ 2)
    (T : Q4TorusIn τ K node) :
    commutatorSet (AdjointQuotient τ K) = Set.univ := by
  obtain ⟨ε₀, π, hπ⟩ := path_hom_ct (K := K) hp hR hCB
  have hc : Nat.card K - 1 = 3 := by omega
  rw [hJ] at hrad
  refine q4_adjointQuotient hp hR hπ hK hm1 (by rw [hc]; exact hcop) 2 le_rfl hrad
    T.lev T.lev_mem T.lev_mul T.lev_one (by rw [← hJ]; exact T.lev_act) ?_
    ⟨nWord τ K T.w, nWord_mem T.w⟩ T.inv (nWord_inv_chain hπ hp T.w T.hw)
  intro t ht
  obtain ⟨ζ, h, rfl, hh⟩ := T.split t ht
  have := closure_torus_le_range hπ hJ hh
  obtain ⟨D, rfl⟩ := this
  exact ⟨ζ, D, rfl⟩

theorem q4_G2 (hK : Nat.card K = 4) (T : Q4TorusIn Tag.G2 K nodeG2) :
    commutatorSet (AdjointQuotient Tag.G2 K) = Set.univ :=
  q4_of_in (isPath_one _) pathRootsOK_G2 (Or.inl (by decide)) (routePJ_eq_pathSet (by decide)) hK
    le_rfl (by decide) (routePm_spec Tag.G2) T

theorem q4_E7 (hK : Nat.card K = 4) (T : Q4TorusIn Tag.E7 K nodeE7) :
    commutatorSet (AdjointQuotient Tag.E7 K) = Set.univ :=
  q4_of_in isPath_E7 pathRootsOK_E7 (Or.inr rfl) (routePJ_eq_pathSet (by decide)) hK
    (by decide) (by decide) (routePm_spec Tag.E7) T

end CFSG.LeanEval.Ore.ExcResidue

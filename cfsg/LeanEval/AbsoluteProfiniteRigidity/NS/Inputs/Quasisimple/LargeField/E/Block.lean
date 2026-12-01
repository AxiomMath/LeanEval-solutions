module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.BlockPair
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur

/-!
# Node family `lf-E-block`: each simple root subgroup is `StdCover`ed

Ten slots = five pairs; `ex_pair` turns each pair into one scalar map `t ↦ μ λ^d φ(t) - t` on
`X_k`/`Y_k` (`d ≤ 3`), and `sur_a` (`M = 5 > c + 1 = 4`, `|K| > 12`) chooses the five `λ`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.E

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField

theorem ex_block_sg : ∃ K₀ L : ℕ, ∀ (τ : Tag), IsE τ → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (sg : Bool) (k : Fin τ.rank),
      StdCover (Set.range (rootElt τ K sg k)) (stdE τ K) L := by
  refine ⟨12, 5 * 2, fun τ hτ K _ _ hK sg k γ hγ => ?_⟩
  obtain ⟨d, hd0, hd3, H⟩ := ex_pair hτ
  have hpair := fun l : Fin 5 => H K sg k (γ (finProdFinEquiv (l, 0))) (γ (finProdFinEquiv (l, 1)))
    (hγ _) (hγ _)
  choose μ hμ φ hcc using hpair
  obtain ⟨lam, hne, hsur⟩ := sur_a (M := 5) (c := 3) (by norm_num) (by omega) φ μ hμ
    (fun _ => d) (fun _ => ⟨hd0, hd3⟩)
  choose ca cb hxx using fun l => hcc l (Units.mk0 (lam l) (hne l))
  refine ⟨fun i => ![ca (finProdFinEquiv.symm i).1, cb (finProdFinEquiv.symm i).1]
    (finProdFinEquiv.symm i).2, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨t, ht⟩ := hsur y
  choose xa xb hxe using fun l => hxx l (t l)
  refine ⟨fun i => ![xa (finProdFinEquiv.symm i).1,
    xb (finProdFinEquiv.symm i).1] (finProdFinEquiv.symm i).2,
    fun _ => Set.mem_univ _, ?_⟩
  rw [prodFin_blocks]
  have : ∀ l : Fin 5, (prodFin fun j : Fin 2 => twComm (MulAut.conj
      (![ca (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        cb (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1]
        (finProdFinEquiv.symm (finProdFinEquiv (l, j))).2) * γ (finProdFinEquiv (l, j)))
      (![xa (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        xb (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1]
        (finProdFinEquiv.symm (finProdFinEquiv (l, j))).2)) =
      rootElt τ K sg k ((μ l * (Units.mk0 (lam l) (hne l) : K) ^ d) * φ l (t l) - t l) := by
    intro l
    simp only [Equiv.symm_apply_apply, prodFin, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one]
    simpa using hxe l
  simp only [this]
  rw [prodFin_rootElt]
  congr 1

/-- (`lf-E-block-x`) Every `X_k` is covered by `L` twisted commutators with any `L`
standard automorphisms (after inner correction), for all `E`-types and large fields. -/
theorem ex_block_x : ∃ K₀ L : ℕ, ∀ (τ : Tag), IsE τ → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ k : Fin τ.rank,
      StdCover (Set.range (adjX τ K k)) (stdE τ K) L := by
  obtain ⟨K₀, L, h⟩ := ex_block_sg
  refine ⟨K₀, L, fun τ hτ K _ _ hK k => ?_⟩
  have e : rootElt τ K false k = adjX τ K k := by funext t; simp [rootElt]
  have := h τ hτ K hK false k
  rwa [e] at this

/-- (`lf-E-block-y`) Same for `Y_k`. -/
theorem ex_block_y : ∃ K₀ L : ℕ, ∀ (τ : Tag), IsE τ → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ k : Fin τ.rank,
      StdCover (Set.range (adjY τ K k)) (stdE τ K) L := by
  obtain ⟨K₀, L, h⟩ := ex_block_sg
  refine ⟨K₀, L, fun τ hτ K _ _ hK k => ?_⟩
  have e : rootElt τ K true k = adjY τ K k := by funext t; simp [rootElt]
  have := h τ hτ K hK true k
  rwa [e] at this

end NikolovSegal.Quasisimple.LargeField.E

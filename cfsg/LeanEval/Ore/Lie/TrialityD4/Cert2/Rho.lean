module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Perm
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Inj
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Coord
public import LeanEval.Ore.Lie.TrialityD4.Cert2.PermRep

/-! The 819-point representation `ρ : twistedGroup σ8 →* Perm (Fin 819)` over the corpus `GF8`,
sending the eight twisted root generators to `permOf 0..7`. -/

@[expose] public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

open CFSG.Quasithin CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.Steinberg.Adjoint
  CFSG.LieType.Chevalley.RootOps CFSG.LieType.Chevalley CFSG.Blueprint.Chevalley
  CFSG.LieType.SeitzGeneration.ExcWideThree.D4TwF2Link
  CFSG.LieType.SeitzGeneration.ExcWideThree.D4TwF2Chain
  CFSG.LieType.SeitzGeneration.ExcWideThree.D4TwF2Span

/-- The Frobenius `c ↦ c ^ 2` of `GF8`. -/
def σ8 : GF8 →+* GF8 where
  toFun := frobE
  map_one' := by decide
  map_mul' := by decide
  map_zero' := by decide
  map_add' := by decide

theorem σ8_apply (c : GF8) : σ8 c = c ^ 2 := rfl

theorem card_GF8 : Nat.card GF8 = 8 := by rw [Nat.card_eq_fintype_card]; rfl

/-- The generator `x` of `GF8`. -/
def a8 : GF8 := GF8.ofNat' 2

theorem a8_cube : a8 ^ 3 = a8 + 1 := by decide

theorem a8_sq : a8 ^ 2 = GF8.ofNat' 4 := by decide

theorem σ8_three : ∀ c, σ8 (σ8 (σ8 c)) = c := sigma3_of_card card_GF8 σ8 σ8_apply

/-- The eight twisted root generators of `³D₄(2)` over `GF8`. -/
abbrev gens8 : Fin 8 → twistedGroup σ8 := gens σ8 σ8_three a8

theorem closure_gens8 : Subgroup.closure (Set.range gens8) = ⊤ :=
  closure_gens_eq_top σ8 card_GF8 σ8_apply a8 a8_cube

/-- Point `i` as a vector of the root module. -/
def vec (i : Fin 819) : RootModule Tag.D4 GF8 :=
  ∑ q ∈ Finset.range 28, unp (rowsP.getD i 0) q • posVec Tag.D4 GF8 q

theorem dim_d4 : dim Tag.D4 = 28 := by decide +kernel

theorem pcoord_vec (i : Fin 819) (p : ℕ) :
    pcoord GF8 (vec i) p = if p < 28 then unp (rowsP.getD i 0) p else 0 := by
  unfold vec pcoord
  rw [map_sum]
  rw [Finset.sum_congr rfl fun q hq => by
    rw [map_smul, posCoord_posVec (by rw [dim_d4]; exact Finset.mem_range.1 hq), smul_eq_mul]]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem vec_injective : Function.Injective vec := by
  intro i j h
  refine Fin.ext (rows_inj i.2 j.2 fun q hq => ?_)
  have := congrArg (fun v => pcoord GF8 v q) h
  simpa only [pcoord_vec, if_pos hq] using this

theorem gens8_smul_vec (k : Fin 8) (i : Fin 819) : gens8 k • vec i = vec (permOf k i) := by
  rw [smul_def, gens_val]
  refine eq_of_pcoord _ _ fun q hq => ?_
  rw [dim_d4] at hq
  rw [pcoord_gensE, a8_sq, pcoord_vec, if_pos hq, permOf_val]
  have hf : (fun r => pcoord GF8 (vec i) r) =
      fun j => if j < 28 then unp (rowsP.getD i 0) j else 0 := funext (pcoord_vec i)
  rw [hf]
  exact genR_rows k k.2 i i.2 q hq

/-- The permutation attached to an element of the generating set. -/
def πgen (g : twistedGroup σ8) : Equiv.Perm (Fin 819) :=
  open Classical in if h : ∃ k, gens8 k = g then permOf h.choose else 1

theorem exists_rho : ∃ ρ : twistedGroup σ8 →* Equiv.Perm (Fin 819), ∀ k, ρ (gens8 k) = permOf k := by
  obtain ⟨ρ, -, hρ⟩ := exists_perm_rep vec vec_injective (Set.range gens8) closure_gens8 πgen
    (by
      rintro _ ⟨k, rfl⟩ i
      have h : ∃ k', gens8 k' = gens8 k := ⟨k, rfl⟩
      rw [πgen, dif_pos h]
      calc gens8 k • vec i = gens8 h.choose • vec i := by rw [h.choose_spec]
        _ = _ := gens8_smul_vec _ i)
  refine ⟨ρ, fun k => Equiv.ext fun i => vec_injective ?_⟩
  rw [← hρ, gens8_smul_vec]

end CFSG.LeanEval.Ore.TrialityD4Cert2

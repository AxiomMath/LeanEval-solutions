module

public import LeanEval.Ore.Lie.F4.GaussH1

/-!
# H2′ skeleton: shared definitions

H2′ (`exists_conj_cell_simple_ne`) is split into the lemmas of the files `GaussH2*.lean`.
See `tasks/gauss_h2_plan.md` for the dependency graph and the mathematics.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Steinberg.Adjoint Polynomial

variable {τ : Tag}

/-- Unit structure constants: the first-order coefficients of `x_j(c)`, `y_j(c)` on root vectors
(`stringDown+1`, `stringUp+1`) and the off-diagonal Cartan entries are nonzero in `K` (the diagonal `2` is excluded: it is zero
in characteristic 2, where `D4,E6,E7,E8` must still satisfy `UnitStr`).  True for `D4,E6,E7,E8`
in every characteristic, for `F4` iff `(2:K) ≠ 0`, for `G2` iff `(2:K) ≠ 0 ∧ (3:K) ≠ 0`. -/
@[expose] def UnitStr (τ : Tag) (K : Type) [Field K] : Prop :=
  (∀ (j : Fin τ.rank) (γ : Fin τ.rank → ℤ), IsRoot τ γ → γ ≠ Pi.single j 1 → γ ≠ -Pi.single j 1 →
      IsRoot τ (γ - Pi.single j 1) → (((stringUp τ j γ + 1 : ℕ)) : K) ≠ 0) ∧
  (∀ (j : Fin τ.rank) (γ : Fin τ.rank → ℤ), IsRoot τ γ → γ ≠ Pi.single j 1 → γ ≠ -Pi.single j 1 →
      IsRoot τ (γ + Pi.single j 1) → (((stringDown τ j γ + 1 : ℕ)) : K) ≠ 0) ∧
  (∀ i j : Fin τ.rank, i ≠ j → τ.cartan i j ≠ 0 → (((τ.cartan i j).natAbs : ℕ) : K) ≠ 0)

/-- Universal `x_j(X)` matrix over `ℤ[X]`. -/
abbrev Ax (τ : Tag) (j : Fin τ.rank) : Matrix (Fin (nLab τ)) (Fin (nLab τ)) ℤ[X] := AxP τ j

/-- Lowering operator `F_j`: the `X`-coefficient of the universal `y_j(X)` matrix. -/
@[expose] def Fmat (τ : Tag) (K : Type) [Field K] (j : Fin τ.rank) : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K :=
  fun a b => (((Ay τ j a b).coeff 1 : ℤ) : K)

/-- Raising operator `E_j`: the `X`-coefficient of the universal `x_j(X)` matrix. -/
@[expose] def Emat (τ : Tag) (K : Type) [Field K] (j : Fin τ.rank) : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K :=
  fun a b => (((Ax τ j a b).coeff 1 : ℤ) : K)

variable {K : Type} [Field K]

/-- Matrix of `y_j(w)` / `x_j(w)` in the label basis. -/
@[expose] def Ymat (j : Fin τ.rank) (w : K) : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K :=
  natMat τ K (yUnit τ K j w : Module.End K (RootModule τ K))

@[expose] def Xmat (j : Fin τ.rank) (w : K) : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K :=
  natMat τ K (xUnit τ K j w : Module.End K (RootModule τ K))

/-- `α_j + α_k` is a root. -/
@[expose] def AdjRoot (τ : Tag) (j k : Fin τ.rank) : Prop :=
  IsRoot τ (Pi.single j 1 + Pi.single k 1)

/-- Label index of `h_j`. -/
@[expose] def idxH (j : Fin τ.rank) : Fin (nLab τ) := eRow τ j

/-- Label index of `e_{-α_j}`. -/
@[expose] def idxNeg (j : Fin τ.rank) : Fin (nLab τ) := eCol τ j

/-- Label index of `e_{-(α_j+α_k)}`. -/
@[expose] def idxNegPair (j k : Fin τ.rank) (h : AdjRoot τ j k) : Fin (nLab τ) :=
  posEquiv τ (Sum.inr ⟨-(Pi.single j 1 + Pi.single k 1), IsRoot.neg h⟩)

open Classical in
/-- Entry `U[h_j ← e_{-(α_j+α_k)}]` (`0` if `α_j+α_k` is not a root). -/
@[expose] def Fjk (τ : Tag) (K : Type) [Field K] (j k : Fin τ.rank) (U : ModGL τ K) : K :=
  if h : AdjRoot τ j k then natMat τ K (U : Module.End K (RootModule τ K)) (idxH j) (idxNegPair j k h)
  else 0

/-- Some conjugate-free predicate: `h` has a cell decomposition `V T U` whose `U⁺` part has
nonzero simple coordinate at every index of `S`. -/
@[expose] def GoodAt (h : ModGL τ K) (S : Finset (Fin τ.rank)) : Prop :=
  ∃ V T U : ModGL τ K, V ∈ negUnipotent τ K ∧ T ∈ torusGroup τ K ∧ U ∈ posUnipotent τ K ∧
    h = V * T * U ∧ ∀ k ∈ S, ∃ b : K, b ≠ 0 ∧ Coord τ K k U b


theorem adjRoot_comm {j k : Fin τ.rank} (h : AdjRoot τ j k) : AdjRoot τ k j := by
  unfold AdjRoot at *; rwa [add_comm]

end CFSG.LeanEval.Ore.Chev

module

public import LeanEval.Ore.Lie.TrialityD4.Inst
public import CFSG.Adapters.TauCetiExceptional.BigCellNative
public import LeanEval.Ore.Lie.TrialityD4.GaussTwRaise

/-!
# ³D₄: the `U⁺` coordinate as a matrix entry (item I2, step (a))

Twisted analogue of `Lie/F4/GaussCoord.lean`.  `repD4 j` is a D₄ simple root representing the
relative simple root `j`: `0 ↦ α₂` (F-fixed, parameters in `F_q`), `1 ↦ α₁` (orbit `{α₁,α₃,α₄}`;
`x_1(c) = 𝕩_{α₁}(c)·𝕩_{α₃}(σ c)·𝕩_{α₄}(σ² c)`).  `Ecoordt hσ j U` is the matrix entry
`U[h_{rep j}, e_{-rep j}]` of `U` in the 28-dimensional root module of `D₄` over `K`.
`coordT_E`: if `U = q * x_j(b)` with `q` in the radical `Rad j` then this entry is `b`
(viewed in `K`).  Same proof as `Ecoord_decomp` once `Rad j` is known to act trivially on the
`U`-graded pieces (use `rad_le_pos`-type information of the radical in the D₄ carrier).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.TwistedD4
  CFSG.LeanEval.Ore.GaussAbstract CFSG.TauCetiBridge.BigCell CFSG.LieType.Steinberg.Adjoint

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- D₄ simple root representing the relative simple root `j`. -/
@[expose] def repD4 : Fin (Tag.rank .G2) → Fin d4.rank
  | ⟨0, _⟩ => nd 2
  | ⟨1, _⟩ => nd 0

/-- Parameter of orbit `j` as an element of `K`. -/
@[expose] def Apar.toK (σ : K →+* K) : (j : Fin (Tag.rank .G2)) → Apar σ j → K
  | ⟨0, _⟩ => fun (a : ↥(fixedField σ)) => (a : K)
  | ⟨1, _⟩ => fun (a : K) => a

/-- The `E` coordinate of `U ∈ twistedGroup σ` at the representative simple root of `j`. -/
@[expose] def Ecoordt (j : Fin (Tag.rank .G2)) (U : twistedGroup σ) : K :=
  natMat d4 K (((U : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K))
    (posEquiv d4 (Sum.inl (repD4 j)))
    (posEquiv d4 (Sum.inr ⟨-Pi.single (repD4 j) 1, isRoot_neg_single d4 (repD4 j)⟩))

theorem xx_zero_end (b : Apar σ ⟨0, by decide⟩) :
    (((xx hσ ⟨0, by decide⟩ b : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) =
      xUnit d4 K (nd 2) (Apar.toK σ ⟨0, by decide⟩ b) := by
  change ((slLong σ hσ (uSL (b : fixedField σ)) : twistedGroup σ) : adjointGroup d4 K).1 = _
  have h := congrArg (fun g : adjointGroup d4 K => (g : ModGL d4 K)) (slLongE_upper σ b)
  refine h.trans ?_
  rw [xPar_simple, eltElement_simpleRoot]
  rfl

theorem xx_one_end (b : K) :
    (((xx hσ ⟨1, by decide⟩ (b : Apar σ ⟨1, by decide⟩) : twistedGroup σ) : adjointGroup d4 K) :
      ModGL d4 K) = xUnit d4 K (nd 0) b * xUnit d4 K (nd 1) (σ b) * xUnit d4 K (nd 3) (σ (σ b)) := by
  change ((slShort σ hσ (uSL b) : twistedGroup σ) : adjointGroup d4 K).1 = _
  have h := congrArg (fun g : adjointGroup d4 K => (g : ModGL d4 K)) (slShort_upper hσ b)
  refine h.trans ?_
  simp only [xOuter, one_smul, Subgroup.coe_mul, xPar_simple, eltElement_simpleRoot]
  rfl

theorem d4_not_root_neg_add (i : Fin d4.rank) (hi : i = nd 1 ∨ i = nd 3) :
    (-(Pi.single (nd 0) 1 : Fin d4.rank → ℤ) + Pi.single i 1) ∉ rootFinset d4 := by
  rcases hi with rfl | rfl <;> decide +kernel

theorem xOp_fix_neg (i : Fin d4.rank) (hi : i = nd 1 ∨ i = nd 3) (c : K) :
    xOp d4 K i c (Finsupp.single (Sum.inr ⟨-Pi.single (nd 0) 1, isRoot_neg_single d4 (nd 0)⟩) 1) =
      Finsupp.single (Sum.inr ⟨-Pi.single (nd 0) 1, isRoot_neg_single d4 (nd 0)⟩) 1 := by
  classical
  have hne : (nd 0 : Fin d4.rank) ≠ i := by rcases hi with rfl | rfl <;> decide
  have h1 : (-(Pi.single (nd 0) 1 : Fin d4.rank → ℤ)) ≠ Pi.single i 1 := fun h => by
    have := congrFun h (nd 0)
    simp [Pi.single_apply, hne] at this
  have h2 : (-(Pi.single (nd 0) 1 : Fin d4.rank → ℤ)) ≠ -Pi.single i 1 := fun h => by
    have := congrFun (neg_injective h) (nd 0)
    simp [Pi.single_apply, hne] at this
  have hs : stringUp d4 i (-Pi.single (nd 0) 1) = 0 := by
    obtain ⟨-, hs⟩ := isRoot_add_smul_single_iff (isRoot_neg_single d4 (nd 0)) i h1 h2
    by_contra hp
    have := (hs 1).2 ⟨by omega, by omega⟩
    exact d4_not_root_neg_add i hi (mem_rootFinset.2 (by simpa using this))
  rw [xOp, Finsupp.linearCombination_single, one_smul]
  simp only [if_neg h1, if_neg h2, hs]
  simp [rootVec_eq_single (isRoot_neg_single d4 (nd 0))]

theorem raising_fix {wt : Label d4 → ℝ} {Q : ModGL d4 K}
    (hQ : Q ∈ labelRaisingSubgroup d4 K wt 1 zero_le_one) {a c : Label d4} (h : wt a ≤ wt c) :
    (Q : Module.End K (RootModule d4 K)) (Finsupp.single c 1) a = Finsupp.single c 1 a := by
  by_contra hne
  have h1 : ((Q : Module.End K (RootModule d4 K)) - 1) (Finsupp.single c 1) a ≠ 0 := by
    simpa [LinearMap.sub_apply, Finsupp.sub_apply, sub_ne_zero] using hne
  have := (mem_labelRaisingSubgroup.1 hQ).1 a c h1
  linarith

theorem entry_core (r : Fin d4.rank) (Q X : Module.End K (RootModule d4 K)) (b : K)
    (hx : X (Finsupp.single (Sum.inr ⟨-Pi.single r 1, isRoot_neg_single d4 r⟩) 1) =
      Finsupp.single (Sum.inr ⟨-Pi.single r 1, isRoot_neg_single d4 r⟩) 1 +
      b • Finsupp.single (Sum.inl r) 1 +
      b ^ 2 • Finsupp.single (Sum.inr ⟨Pi.single r 1, isRoot_single d4 r⟩) 1)
    (h1 : Q (Finsupp.single (Sum.inr ⟨-Pi.single r 1, isRoot_neg_single d4 r⟩) 1) (Sum.inl r) = 0)
    (h2 : Q (Finsupp.single (Sum.inl r) 1) (Sum.inl r) = 1)
    (h3 : Q (Finsupp.single (Sum.inr ⟨Pi.single r 1, isRoot_single d4 r⟩) 1) (Sum.inl r) = 0) :
    (Q * X) (Finsupp.single (Sum.inr ⟨-Pi.single r 1, isRoot_neg_single d4 r⟩) 1) (Sum.inl r) = b := by
  rw [Module.End.mul_apply, hx, map_add, map_add, map_smul, map_smul, Finsupp.add_apply,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h1, h2, h3]
  simp

theorem orbitMap_repD4 (j : Fin (Tag.rank .G2)) : orbitMap (repD4 j) = j := by
  fin_cases j <;> rfl

theorem phiOut_single_rep (j : Fin (Tag.rank .G2)) : phiOut j (Pi.single (repD4 j) 1) = 0 := by
  rw [phiOut_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := (Finset.mem_filter.1 hi).2
  have : i ≠ repD4 j := fun e => hi' (by rw [e, orbitMap_repD4])
  simp [Pi.single_apply, this]

theorem raising_rad (j : Fin (Tag.rank .G2)) {q : twistedGroup σ} (hq : q ∈ Rad (σ := σ) j)
    (a c : Label d4) (h : wtOut j a ≤ wtOut j c) :
    (((q : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K))
      (Finsupp.single c 1) a = Finsupp.single c 1 a :=
  raising_fix (rad_mem_labelRaising j hq) h

theorem entry_rad (j : Fin (Tag.rank .G2)) {q : twistedGroup σ} (hq : q ∈ Rad (σ := σ) j)
    (X : Module.End K (RootModule d4 K)) (b : K)
    (hx : X (Finsupp.single (Sum.inr ⟨-Pi.single (repD4 j) 1, isRoot_neg_single d4 (repD4 j)⟩) 1) =
      Finsupp.single (Sum.inr ⟨-Pi.single (repD4 j) 1, isRoot_neg_single d4 (repD4 j)⟩) 1 +
      b • Finsupp.single (Sum.inl (repD4 j)) 1 +
      b ^ 2 • Finsupp.single (Sum.inr ⟨Pi.single (repD4 j) 1, isRoot_single d4 (repD4 j)⟩) 1) :
    ((((q : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K)) * X)
      (Finsupp.single (Sum.inr ⟨-Pi.single (repD4 j) 1, isRoot_neg_single d4 (repD4 j)⟩) 1)
      (Sum.inl (repD4 j)) = b := by
  have w0 : wtOut j (Sum.inl (repD4 j) : Label d4) = 0 := by simp [wtOut, labelWt]
  have wp : wtOut j (Sum.inr ⟨Pi.single (repD4 j) 1, isRoot_single d4 (repD4 j)⟩ : Label d4) = 0 := by
    simp [wtOut, labelWt, phiOut_single_rep]
  have wn : wtOut j (Sum.inr ⟨-Pi.single (repD4 j) 1, isRoot_neg_single d4 (repD4 j)⟩ : Label d4) = 0 := by
    simp [wtOut, labelWt, phiOut_single_rep]
  refine entry_core (repD4 j) _ X b hx ?_ ?_ ?_
  · rw [raising_rad j hq _ _ (by rw [w0, wn])]; simp
  · rw [raising_rad j hq _ _ (by rw [w0])]; simp
  · rw [raising_rad j hq _ _ (by rw [w0, wp])]; simp

/-- **Twisted `Ecoord_decomp`.** -/
theorem coordT_E {bad} (j : Fin (Tag.rank .G2)) {U : twistedGroup σ} {b : Apar σ j}
    (h : GaussCore.Coord (d4tCore hσ bad) j U b) : Ecoordt j U = Apar.toK σ j b := by
  obtain ⟨q, hq, rfl⟩ := h
  have hq' : q ∈ Rad (σ := σ) j := hq
  unfold Ecoordt
  rw [natMat_apply_posEquiv]
  simp only [Subgroup.coe_mul, Units.val_mul]
  rcases j with ⟨_ | _ | n, hj⟩
  · have hx := xx_zero_end hσ b
    have e : (d4tCore hσ bad).x ⟨0, hj⟩ b = xx hσ ⟨0, hj⟩ b := rfl
    have hx' : ((((xx hσ ⟨0, hj⟩ b : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) :
        Module.End K (RootModule d4 K)) = xOp d4 K (nd 2) (Apar.toK σ ⟨0, hj⟩ b) := by
      rw [hx]; rfl
    rw [e, hx']
    refine entry_rad (σ := σ) ⟨0, hj⟩ hq' _ _ ?_
    have := xOp_rootVec_neg_single' (τ := d4) (K := K) (nd 2) (Apar.toK σ ⟨0, hj⟩ b)
    rw [rootVec_eq_single (isRoot_neg_single d4 _), rootVec_eq_single (isRoot_single d4 _)] at this
    exact this
  · have hx := xx_one_end hσ (b : K)
    have e : (d4tCore hσ bad).x ⟨1, hj⟩ b = xx hσ ⟨1, hj⟩ b := rfl
    have hx' : ((((xx hσ ⟨1, hj⟩ b : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) :
        Module.End K (RootModule d4 K)) = xOp d4 K (nd 0) (b : K) * xOp d4 K (nd 1) (σ b) *
          xOp d4 K (nd 3) (σ (σ b)) := by
      rw [hx]; rfl
    rw [e, hx']
    refine entry_rad (σ := σ) ⟨1, hj⟩ hq' _ _ ?_
    have := xOp_rootVec_neg_single' (τ := d4) (K := K) (nd 0) (b : K)
    rw [rootVec_eq_single (isRoot_neg_single d4 _), rootVec_eq_single (isRoot_single d4 _)] at this
    change (xOp d4 K (nd 0) (b : K) * xOp d4 K (nd 1) (σ b) * xOp d4 K (nd 3) (σ (σ b)))
      (Finsupp.single (Sum.inr ⟨-Pi.single (nd 0) 1, isRoot_neg_single d4 (nd 0)⟩) 1) = _
    simp only [Module.End.mul_apply]
    rw [xOp_fix_neg (nd 3) (Or.inr rfl), xOp_fix_neg (nd 1) (Or.inl rfl)]
    exact this
  · have : Tag.rank .G2 = 2 := rfl
    omega

end CFSG.LeanEval.Ore.TrialityD4Core

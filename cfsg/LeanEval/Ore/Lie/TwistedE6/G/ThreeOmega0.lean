module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeAct
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Data
public import CFSG.LieType.Steinberg.Minuscule.Ops

/-!
# ²E₆: signed-permutation calculus for words in the `nm i`, simple root operators

For a word `l` of `E₆` simple indices, `Om l = ∏ nm i` acts on the basis of `V₂₇` by a signed
permutation `spW l`; conjugation of `xm (± α_i) c` is checked on the 27 basis vectors.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.ClassicalInvolution.ModelFacts

/-- one signed step -/
@[expose] def sp (i : Fin (Tag.rank .E6)) (p : Fin e6Data.d × ℤ) : Fin e6Data.d × ℤ :=
  (sR i p.1, if e6Data.wt p.1 i = 1 then -p.2 else p.2)

/-- the signed permutation of a word (the last letter acts first) -/
@[expose] def spW (l : List (Fin (Tag.rank .E6))) (a : Fin e6Data.d) : Fin e6Data.d × ℤ :=
  l.foldr sp (a, 1)

variable {k : Type} [Field k]

/-- the product of the Weyl operators along a word -/
@[expose] def nProd (k : Type) [Field k] (l : List (Fin (Tag.rank .E6))) :
    Module.End k (Fin e6Data.d →₀ k) := (l.map (fun i => e6Data.nOp k i)).prod

theorem nProd_single (l : List (Fin (Tag.rank .E6))) (a : Fin e6Data.d) :
    nProd k l (Finsupp.single a 1) = ((spW l a).2 : k) • Finsupp.single (spW l a).1 1 := by
  induction l with
  | nil => simp [nProd, spW]
  | cons i l ih =>
    have e : nProd k (i :: l) (Finsupp.single a 1) = e6Data.nOp k i (nProd k l (Finsupp.single a 1)) := by
      simp [nProd]
    rw [e, ih, map_smul, e6Data_valid.nOp_single]
    have h : spW (i :: l) a = sp i (spW l a) := rfl
    rw [h]
    unfold sp
    rw [← sR_eq]
    split_ifs <;> simp

/-- a signed root -/
@[expose] def sgnRoot (i : Fin (Tag.rank .E6)) (ε : Bool) : Fin (Tag.rank .E6) → ℤ :=
  if ε then Pi.single i 1 else -Pi.single i 1

@[expose] def wtReq (ε : Bool) : ℤ := if ε then -1 else 1

/-- decidable check that `Ω E_{ε i} = σ E_{ε' i'} Ω` on the basis -/
@[expose] def ConjOK (l : List (Fin (Tag.rank .E6))) (i : Fin (Tag.rank .E6)) (ε : Bool)
    (i2 : Fin (Tag.rank .E6)) (ε2 : Bool) (σ : ℤ) : Prop :=
  ∀ a : Fin e6Data.d,
    (if e6Data.wt a i = wtReq ε then some (spW l (sR i a)) else none) =
    (if e6Data.wt (spW l a).1 i2 = wtReq ε2 then
      some (sR i2 (spW l a).1, σ * (spW l a).2) else none)

instance (l i ε i2 ε2 σ) : Decidable (ConjOK l i ε i2 ε2 σ) := by
  unfold ConjOK; infer_instance

theorem rootOp_sgn_apply (i : Fin (Tag.rank .E6)) (ε : Bool) (a : Fin e6Data.d) :
    e6Data.rootOp k (sgnRoot i ε) (Finsupp.single a 1) =
      if e6Data.wt a i = wtReq ε then Finsupp.single (sR i a) 1 else 0 := by
  rw [sR_eq]
  cases ε
  · simp only [sgnRoot, wtReq]
    simpa using e6Data_valid.rootOp_neg_single_apply (R := k) i a
  · simp only [sgnRoot, wtReq]
    simpa using e6Data_valid.rootOp_single_apply (R := k) i a

theorem nProd_conj_rootOp {l : List (Fin (Tag.rank .E6))} {i i2 : Fin (Tag.rank .E6)} {ε ε2 : Bool}
    {σ : ℤ} (h : ConjOK l i ε i2 ε2 σ) :
    nProd k l * e6Data.rootOp k (sgnRoot i ε) =
      (σ : k) • (e6Data.rootOp k (sgnRoot i2 ε2) * nProd k l) := by
  refine ext_single fun a => ?_
  have ha := h a
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, nProd_single, map_smul,
    rootOp_sgn_apply, rootOp_sgn_apply]
  by_cases hc : e6Data.wt a i = wtReq ε
  · rw [if_pos hc] at ha
    by_cases hc2 : e6Data.wt (spW l a).1 i2 = wtReq ε2
    · rw [if_pos hc2] at ha
      have hh := Option.some.inj ha
      have h1 : (spW l (sR i a)).1 = sR i2 (spW l a).1 := congrArg Prod.fst hh
      have h2 : (spW l (sR i a)).2 = σ * (spW l a).2 := congrArg Prod.snd hh
      rw [if_pos hc, if_pos hc2, nProd_single, h1, h2]
      simp [smul_smul]
    · rw [if_neg hc2] at ha
      exact absurd ha (by simp)
  · rw [if_neg hc] at ha
    by_cases hc2 : e6Data.wt (spW l a).1 i2 = wtReq ε2
    · rw [if_pos hc2] at ha
      exact absurd ha (by simp)
    · rw [if_neg hc, if_neg hc2]
      simp

end CFSG.LeanEval.Ore.TwistedE6Core

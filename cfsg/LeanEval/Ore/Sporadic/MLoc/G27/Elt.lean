module

public import LeanEval.Ore.Sporadic.MLoc.G27.Core

/-!
# H_27b: calculus in `Q ⋊ ⟨h⟩` through the coordinates `Elt 12`

Generic consequences of `IsAct tbSys g D` (corpus `MonsterThreeBAct`): conjugation of `nf x` by `g`
is `nf (subst B D x)`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.G27

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated

/-- inverse in the coordinates -/
@[expose] noncomputable def einv (x : Elt 12) : Elt 12 := epow tbSys.B x 2

theorem nf_einv (x : Elt 12) : tbSys.nf (einv x) = (tbSys.nf x)⁻¹ := (Sys.nf_inv tbSys_good x).symm

theorem nf_mul' (x y : Elt 12) : tbSys.nf x * tbSys.nf y = tbSys.nf (emul tbSys.B x y) :=
  Sys.nf_mul tbSys_good x y

theorem fst_emul (x y : Elt 12) : (emul tbSys.B x y).1 = x.1 + y.1 := rfl

theorem fst_epow (x : Elt 12) : ∀ k : ℕ, (epow tbSys.B x k).1 = k • x.1
  | 0 => by simp [epow, eone]
  | k + 1 => by
    rw [epow, fst_emul, fst_epow x k, succ_nsmul]

theorem fst_foldl (l : List (Elt 12)) : ∀ a : Elt 12,
    (l.foldl (emul tbSys.B) a).1 = a.1 + (l.map Prod.fst).sum := by
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    rw [List.foldl_cons, ih, fst_emul, List.map_cons, List.sum_cons, add_assoc]

theorem fst_eprod (l : List (Elt 12)) : (eprod tbSys.B l).1 = (l.map Prod.fst).sum := by
  rw [eprod, fst_foldl]
  simp [eone]

theorem fst_epow_apply (y : Elt 12) (c : ZMod 3) (j : Fin 12) :
    (epow tbSys.B y c.val).1 j = c * y.1 j := by
  rw [fst_epow]
  simp [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem fst_subst (D : ActD 12) (x : Elt 12) :
    (subst tbSys.B D x).1 = Matrix.vecMul x.1 (Matrix.of fun i j => (D.1 i).1 j) := by
  rw [subst, fst_emul, fst_eprod, List.map_ofFn, List.sum_ofFn]
  funext j
  simp only [Pi.add_apply, Function.comp_apply, Finset.sum_apply, Pi.zero_apply, add_zero,
    fst_epow_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]

theorem fst_einv (x : Elt 12) : (einv x).1 = -x.1 := by
  rw [einv, fst_epow]
  funext j
  simp only [Pi.smul_apply, Pi.neg_apply, nsmul_eq_mul]
  have : ∀ z : ZMod 3, ((2 : ℕ) : ZMod 3) * z = -z := by decide
  exact this _

/-! ### conjugation formulas -/

theorem conj_orbit {g : Gmat} {D : ActD 12} (hD : IsAct tbSys g D) (v e : Elt 12) :
    (tbSys.nf e)⁻¹ * (g * tbSys.nf v) * tbSys.nf e =
      g * tbSys.nf (emul tbSys.B (emul tbSys.B (subst tbSys.B D (einv e)) v) e) := by
  have h1 : (tbSys.nf e)⁻¹ * g = g * tbSys.nf (subst tbSys.B D (einv e)) := by
    rw [← nf_einv e]
    have := hD.conj_nf tbSys_good (einv e)
    calc tbSys.nf (einv e) * g = g * (g⁻¹ * tbSys.nf (einv e) * g) := by group
      _ = g * tbSys.nf (subst tbSys.B D (einv e)) := by rw [this]
  calc (tbSys.nf e)⁻¹ * (g * tbSys.nf v) * tbSys.nf e
      = ((tbSys.nf e)⁻¹ * g) * tbSys.nf v * tbSys.nf e := by group
    _ = g * (tbSys.nf (subst tbSys.B D (einv e)) * tbSys.nf v) * tbSys.nf e := by rw [h1]; group
    _ = g * ((tbSys.nf (subst tbSys.B D (einv e)) * tbSys.nf v) * tbSys.nf e) := by group
    _ = _ := by rw [nf_mul', nf_mul']

/-- the chain of `(g y)^n = g^n * nf (chain n)` -/
@[expose] noncomputable def chain (D : ActD 12) (y : Elt 12) : ℕ → Elt 12
  | 0 => eone
  | n + 1 => emul tbSys.B (subst tbSys.B D (chain D y n)) y

theorem pow_chain {g : Gmat} {D : ActD 12} (hD : IsAct tbSys g D) (y : Elt 12) :
    ∀ n : ℕ, (g * tbSys.nf y) ^ n = g ^ n * tbSys.nf (chain D y n)
  | 0 => by simp [chain, Sys.nf_eone]
  | n + 1 => by
    have hc := hD.conj_nf tbSys_good (chain D y n)
    have e : tbSys.nf (chain D y n) * g = g * tbSys.nf (subst tbSys.B D (chain D y n)) := by
      calc tbSys.nf (chain D y n) * g
          = g * (g⁻¹ * tbSys.nf (chain D y n) * g) := by group
        _ = _ := by rw [hc]
    calc (g * tbSys.nf y) ^ (n + 1) = (g * tbSys.nf y) ^ n * (g * tbSys.nf y) := pow_succ _ _
      _ = g ^ n * tbSys.nf (chain D y n) * (g * tbSys.nf y) := by rw [pow_chain hD y n]
      _ = g ^ n * (tbSys.nf (chain D y n) * g) * tbSys.nf y := by group
      _ = g ^ n * g * (tbSys.nf (subst tbSys.B D (chain D y n)) * tbSys.nf y) := by
        rw [e]; group
      _ = g ^ (n + 1) * tbSys.nf (chain D y (n + 1)) := by
        rw [nf_mul', ← pow_succ]; rfl

end CFSG.LeanEval.Ore.M.G27

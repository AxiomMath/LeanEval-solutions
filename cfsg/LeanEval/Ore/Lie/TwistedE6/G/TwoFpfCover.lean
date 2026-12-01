module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfF
public import LeanEval.Ore.Lie.TwistedE6.G.TwoCoverFinal

/-!
# ²E₆(2): T2-F's `f`, `R` are T2-C's `fCover` and `gens 15 * gens 0` (with `ω = φ w`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwoFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg CFSG.LeanEval.Ore.TwistedE6Core

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 2)

theorem lel_fix0 : lel E hFr (1, .o) = gens (Emb.invol E hFr) (E.phi .w) 0 := by
  have : (0 : Fin 24) = Fin.castAdd 12 (0 : Fin 12) := rfl
  rw [this, gens_castAdd]
  unfold lel gFix
  rw [dif_pos (by decide), dif_pos (by decide)]
  congr 1
  exact map_one E.phi

theorem lel_fix6 : lel E hFr (23, .o) = gens (Emb.invol E hFr) (E.phi .w) 6 := by
  have : (6 : Fin 24) = Fin.castAdd 12 (6 : Fin 12) := rfl
  rw [this, gens_castAdd]
  unfold lel gFix
  rw [dif_pos (by decide), dif_pos (by decide)]
  congr 1
  exact map_one E.phi

theorem lel_pair15 : lel E hFr (10, .w) = gens (Emb.invol E hFr) (E.phi .w) 15 := by
  have : (15 : Fin 24) = Fin.natAdd 12 (3 : Fin 12) := rfl
  rw [this, gens_natAdd]
  unfold lel gPair
  rw [dif_pos (by decide), dif_neg (by decide)]
  rfl

theorem lel_pair22 : lel E hFr (30, .o) = gens (Emb.invol E hFr) (E.phi .w) 22 := by
  have : (22 : Fin 24) = Fin.natAdd 12 (10 : Fin 12) := rfl
  rw [this, gens_natAdd]
  unfold lel gPair
  rw [dif_pos (by decide), dif_neg (by decide)]
  rw [if_pos (by decide)]
  congr 1
  exact map_one E.phi

theorem fE_eq_fCover : fE E hFr = fCover (Emb.invol E hFr) (E.phi .w) := by
  unfold fE fCover gw fWord
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, lel_fix0,
    lel_fix6, lel_pair15, lel_pair22, mul_assoc]

theorem RE_eq : RE E hFr = gens (Emb.invol E hFr) (E.phi .w) 15 * gens (Emb.invol E hFr) (E.phi .w) 0 := by
  unfold RE gw RWord
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, lel_fix0,
    lel_pair15]

end CFSG.LeanEval.Ore.TwoFpf

module

public import CFSG.LieType.Steinberg.CentralExt.MinusculeCenter

/-!
# `δ*`: conjugating the torus of a minuscule group by `n_j` (node `qs-dstar-asm`)
-/

public section

namespace NikolovSegal.Quasisimple.DStarFam

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg.CentralExt.MinusculeClosed CFSG.LieType.Chevalley.ExceptionalCover
  CFSG.LieType.Steinberg.CentralExt.AdjointClosed

variable {τ : Tag}

/-- The action of the Weyl lift `n_j` on torus coordinates. -/
@[expose] def tAct (τ : Tag) (K : Type) [Field K] (j : Fin τ.rank) :
    (Fin τ.rank → Kˣ) →* (Fin τ.rank → Kˣ) where
  toFun u := u * Pi.mulSingle j (∏ l, u l ^ (-τ.cartan l j))
  map_one' := by simp
  map_mul' u v := by
    funext l
    simp only [Pi.mul_apply, Pi.mulSingle_apply, mul_zpow, Finset.prod_mul_distrib]
    split_ifs <;> simp [mul_mul_mul_comm]

theorem tAct_apply (K : Type) [Field K] (j : Fin τ.rank) (u : Fin τ.rank → Kˣ) :
    tAct τ K j u = u * Pi.mulSingle j (∏ l, u l ^ (-τ.cartan l j)) := rfl

theorem nm_conj_minTorus {D : MinData τ} (hV : D.Valid) (k : Type) [Field k] (j : Fin τ.rank)
    (u : Fin τ.rank → kˣ) :
    hV.nm k j * minTorus hV k u * (hV.nm k j)⁻¹ = minTorus hV k (tAct τ k j u) := by
  induction u using torusVec_induction with
  | h1 => simp
  | hmul t t' ht ht' =>
    rw [map_mul, map_mul, map_mul]
    calc hV.nm k j * (minTorus hV k t * minTorus hV k t') * (hV.nm k j)⁻¹
        = (hV.nm k j * minTorus hV k t * (hV.nm k j)⁻¹) *
          (hV.nm k j * minTorus hV k t' * (hV.nm k j)⁻¹) := by group
      _ = _ := by rw [ht, ht']
  | hsingle l s =>
    rw [minTorus_mulSingle, MinData.Valid.nm_conj_hm, tAct_apply, map_mul, minTorus_mulSingle,
      minTorus_mulSingle]
    congr 2
    rw [Finset.prod_eq_single l (fun b _ hb => by rw [Pi.mulSingle_eq_of_ne hb, one_zpow])
      (by simp), Pi.mulSingle_eq_same]

/-- Exponent-vector version of `tAct`. -/
@[expose] def tPhi (τ : Tag) (j : Fin τ.rank) (m : Fin τ.rank → ℤ) : Fin τ.rank → ℤ :=
  fun l => m l + if l = j then -∑ l', m l' * τ.cartan l' j else 0

theorem tAct_zpow (K : Type) [Field K] (j : Fin τ.rank) (ζ : Kˣ) (m : Fin τ.rank → ℤ) :
    tAct τ K j (fun l => ζ ^ m l) = fun l => ζ ^ tPhi τ j m l := by
  funext l
  simp only [tAct_apply, Pi.mul_apply, Pi.mulSingle_apply, tPhi]
  have h : ∏ l', (ζ ^ m l') ^ (-τ.cartan l' j) = ζ ^ (-∑ l', m l' * τ.cartan l' j) := by
    calc ∏ l', (ζ ^ m l') ^ (-τ.cartan l' j) = ∏ l', ζ ^ (m l' * (-τ.cartan l' j)) := by
          simp [← zpow_mul]
      _ = ζ ^ (∑ l', m l' * (-τ.cartan l' j)) := (zpow_sum_eq_prod ζ _ _).symm
      _ = _ := by simp [mul_neg, Finset.sum_neg_distrib]
  split_ifs with hl
  · rw [h, zpow_add]
  · simp

end NikolovSegal.Quasisimple.DStarFam

module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.Classical
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.F4Bridge
public import CFSG.LocalAnalysis.SectionRank.LargeRee.SLTwo

/-!
# T1-LS: weak Landazuri–Seitz for `²F₄(q)` and the Tits group

The long-root `SL₂(K)` of `F₄` has a Frobenius-twisted diagonal embedding into `²F₄(K)`
(`CFSG.SectionRank.LargeRee.exists_sl2_rankOne`), injective, so `S` receives a nontrivial
`SL₂(K)` and is `(|K|-1)/2`-quasirandom.  The Tits group has `q = 2` and is `1`-quasirandom.

## Main results

* `exists_SL2_hom_reeF4`: nontrivial `SL₂(K)` map into `²F₄(K)`.
* `lieQuasirandomWeak_reeF4_tits`: the weak Landazuri–Seitz bound for `²F₄(q)` and the Tits group.

## Blueprint

Node `LS-Ree` (`²F₄`, Tits) of `BLUEPRINT.md`; assembled in `LS/Main.lean`.

## References

* V. Landazuri, G. Seitz, J. Algebra 32 (1974).
* N. Nikolov, D. Segal, Ann. Math. 165 (2007) (arXiv 1102.3037).
* R. Ree's `²F₄` groups; J. Tits (Tits group).
-/

@[expose] public section

set_option autoImplicit false

namespace NikolovSegal.KeyThm.T1

universe u

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.SectionRank.LargeRee

/-- A nontrivial (indeed injective) `SL₂(K) →* ²F₄(K)`. -/
theorem exists_SL2_hom_reeF4 {a : ℕ} {K : Type} [Field K] [Finite K]
    [CharP K ReeTag.F4.prime] (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    ∃ ι : Matrix.SpecialLinearGroup (Fin 2) K →* ReeTag.F4.reeGamma K a, ι ≠ 1 := by
  obtain ⟨ψ, hinj, -⟩ := exists_sl2_rankOne (K := K) (a := a) hK
  have hΓ : ReeTag.F4.reeGamma K a =
      (reeFixed ReeTag.F4 K a).map (adjointGroup ReeTag.F4.tag K).subtype :=
    ReeTag.reeGamma_eq_reeFixedGroup.trans (reeFixedGroup_eq_map_reeFixed ReeTag.F4 K a)
  have hmem : ∀ g : Matrix.SpecialLinearGroup (Fin 2) K,
      ((ψ g : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) ∈
      ReeTag.F4.reeGamma K a := fun g => by
    rw [hΓ]; exact ⟨ψ g, (ψ g).2, rfl⟩
  let ι : Matrix.SpecialLinearGroup (Fin 2) K →* ReeTag.F4.reeGamma K a :=
    { toFun := fun g => ⟨_, hmem g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h => Subtype.ext (by simp) }
  have hι : Function.Injective ι := fun g h e => hinj (Subtype.ext (by
    have := congrArg (fun z : ReeTag.F4.reeGamma K a => (z : ModGL ReeTag.F4.tag K)) e
    exact Subtype.ext this))
  refine ⟨ι, fun h => ?_⟩
  let g : Matrix.SpecialLinearGroup (Fin 2) K := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  have h1 : ι g = ι 1 := by rw [map_one, show ι g = (1 : _ →* _) g from congrArg (· g) h]; rfl
  have h2 := hι h1
  have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) K => (x : Matrix (Fin 2) (Fin 2) K) 0 1) h2
  simp [g] at this

open TauCeti in
/-- **Weak Landazuri–Seitz for `²F₄(q)` and the Tits group.** -/
theorem lieQuasirandomWeak_reeF4_tits (d : TauCeti.ValidLieTypeIndex)
    (hd : (∃ m, d.1 = .reeF4 m) ∨ d.1 = .tits)
    (S : Type u) [Group S] [Finite S] (hS : IsQuasisimple S)
    (e : S ⧸ Subgroup.center S ≃* d.Group) :
    ∃ m : ℕ, IsQuasirandom S m ∧
      (d.fieldOrder : ℝ) ^ (((NikolovSegal.T1.untwistedRank d.1 : ℝ) + 1) / 10) ≤ 10 * m := by
  rcases hd with hd | hd
  · obtain ⟨a, K, _, _, _, ha, hKa, hcard, ⟨b⟩⟩ := NikolovSegal.Quasisimple.LargeField.SR.sr_f4_bridge d hd
    obtain ⟨m, hm⟩ := hd
    have hrk : NikolovSegal.T1.untwistedRank d.1 = 1 := by rw [hm]; rfl
    rw [hrk, ← hcard]
    letI : Fintype K := Fintype.ofFinite K
    have hF : Fintype.card K = Nat.card K := (Nat.card_eq_fintype_card).symm
    have h2 : 2 ≤ Nat.card K := by
      rw [hKa]; exact Nat.le_self_pow (by omega) _ |>.trans' (by norm_num)
    refine weak_of_hom hS e (Nat.card K) 1 2 h2 le_rfl K hF.ge
      (fun _ => by omega) (fun h => by omega) (fun _ => ?_)
    obtain ⟨ι, hι⟩ := exists_SL2_hom_reeF4 (a := a) (K := K) hKa
    exact ⟨b.toMonoidHom.comp ι, fun h => hι (MonoidHom.ext fun g =>
      b.injective (by simpa using congrArg (fun f => f g) h))⟩
  · refine ⟨1, isQuasirandom_one_cl S, ?_⟩
    have hf : d.fieldOrder = 2 := by
      simp only [TauCeti.ValidLieTypeIndex.fieldOrder, hd, TauCeti.LieTypeIndex.fieldOrder_tits]
    have hr : NikolovSegal.T1.untwistedRank d.1 = 1 := by rw [hd]; rfl
    rw [hf, hr]
    have : ((2 : ℕ) : ℝ) ^ ((((1 : ℕ) : ℝ) + 1) / 10) ≤ ((2 : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at this
    have h2 : (((2 : ℕ) : ℝ)) ≤ 10 * ((1 : ℕ) : ℝ) := by norm_num
    exact this.trans h2

end NikolovSegal.KeyThm.T1

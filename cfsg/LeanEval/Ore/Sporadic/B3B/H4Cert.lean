module

public import LeanEval.Ore.Sporadic.B3B.H4Pairs
public import LeanEval.Ore.Sporadic.B3B.H4Wit

/-!
# H4 (model side): `W3Data D` and `W9Data D`

The commutator pairs of `H4Pairs` are checked by the kernel in `V × S` (the product of `Mod`, spelled out so that it
reduces for importers); `H4Wit` turns them into the witnesses.
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.B3B.H4

open scoped Matrix commutatorElement

@[expose] def pm (p q : V × S) : V × S := (p.1 + act p.2 q.1, p.2 * q.2)
@[expose] def pin (p : V × S) : V × S := (-(act p.2⁻¹ p.1), p.2⁻¹)
@[expose] def toP (X : Mod) : V × S := (X.u, X.A)
@[expose] def pcomm (a b : V × S) : V × S := pm (pm (pm a b) (pin a)) (pin b)

theorem toP_mul (X Y : Mod) : toP (X * Y) = pm (toP X) (toP Y) := rfl
theorem toP_inv (X : Mod) : toP X⁻¹ = pin (toP X) := rfl
theorem toP_inj : Function.Injective toP := fun _ _ h => Mod.ext' (congrArg Prod.fst h) (congrArg Prod.snd h)
theorem toP_comm (X Y : Mod) : toP ⁅X, Y⁆ = pcomm (toP X) (toP Y) := by
  simp only [commutatorElement_def, toP_mul, toP_inv, pcomm]

@[expose] def mk (p : PD) : V × S := (toVec p.1, wordS p.2)
@[expose] def pd (L : List PD) (k : ℕ) : PD := L.getD k ([], [])

theorem WT_length : WT.length = 4 := by decide +kernel

theorem cert9 : ∀ k < 4, pcomm (pin (mk (pd Y9 k))) (mk (pd X9 k)) =
    (toVec (WT.getD k ([], [], [])).1, wordS (WT.getD k ([], [], [])).2.1) := by decide +kernel

theorem W9_pairs : ∀ W ∈ Wset, ∃ A B : Mod, ⁅A, B⁆ = W := by
  intro W hW
  obtain ⟨e, he, rfl⟩ := hW
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  have hk4 : k < 4 := WT_length ▸ hk
  have h := cert9 k hk4
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h
  refine ⟨⟨(pin (mk (pd Y9 k))).1, (pin (mk (pd Y9 k))).2⟩, ⟨(mk (pd X9 k)).1, (mk (pd X9 k)).2⟩, ?_⟩
  apply toP_inj
  rw [toP_comm]
  exact h

theorem cert3 : ∀ c : Fin 3, pcomm (pin (mk (pd Y3 c))) (mk (pd X3 c)) = (0, hrep c) ∧
    act (mk (pd X3 c)).2 (toVec (Z3.getD c [])) = toVec (Z3.getD c []) ∧
    Om (mk (pd X3 c)).1 (toVec (Z3.getD c [])) ≠ 0 := by decide +kernel

theorem pairs3 : ∀ c : Fin 3, ∃ A B : Mod, ⁅A, B⁆ = ⟨0, hrep c⟩ ∧
    ∃ z₀ : V, act B.A z₀ = z₀ ∧ Om B.u z₀ ≠ 0 := by
  intro c
  obtain ⟨h1, h2, h3⟩ := cert3 c
  refine ⟨⟨(pin (mk (pd Y3 c))).1, (pin (mk (pd Y3 c))).2⟩, ⟨(mk (pd X3 c)).1, (mk (pd X3 c)).2⟩, ?_, _, h2, h3⟩
  apply toP_inj
  rw [toP_comm]
  exact h1

theorem hrep_pow : ∀ c : Fin 3, (hrep c) ^ (![4, 8, 20] : Fin 3 → ℕ) c = 1 := by decide +kernel

theorem mod_pow_zero (s : S) (n : ℕ) : (⟨0, s⟩ : Mod) ^ n = ⟨0, s ^ n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, pow_succ]; simp only [Mod.mul_def, act_zero, add_zero]

theorem hrep_coprime : ∀ c : Fin 3, Nat.Coprime (orderOf (⟨0, hrep c⟩ : Mod)) 3 := by
  intro c
  have hp : (⟨0, hrep c⟩ : Mod) ^ (![4, 8, 20] : Fin 3 → ℕ) c = 1 := by
    rw [mod_pow_zero, hrep_pow]; rfl
  have hd := orderOf_dvd_of_pow_eq_one hp
  refine Nat.Coprime.coprime_dvd_left hd ?_
  fin_cases c <;> norm_num

variable {G : Type*} [Group G] [Finite G]

/-- the four `9`-type witnesses -/
noncomputable def W9 (D : ConjData G) : W9Data D := W9_of_pairs W9_pairs

/-- the six signed `3'`-witnesses -/
noncomputable def W3 {D : ConjData G} (hD : Setup D) : W3Data D := W3_of_pairs hD pairs3 hrep_coprime

end CFSG.LeanEval.Ore.B3B.H4

module

public import CFSG.Monster.B.Fischer.Fi22Order
public import Certificates.Kernel.Sporadic.Fi22.X2069Final
public import CFSG.Certificates.Kernel.Spor.RawAgree
public import CFSG.Certificates.Kernel.Spor.RawOrbHead
public import LeanEval.Ore.Sporadic.Fi22b.Search

/-!
# Fi22: the corpus stabiliser chain `fi22Chain` in the form needed by `Search`

Base points `0, 1, 2, 3, 6, 4`.  `G^(i)` is the pointwise stabiliser in `fi22P` of the first `i`
base points.  The transversals are the corpus's packed level data `Fi22PC.LR/TR/TRI`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
  CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb CFSG.KC.Enum CertificateChecks.KernelSpor

/-- The base points. -/
@[expose] def bpL (j : ℕ) : ℕ := [0, 1, 2, 3, 6, 4].getD j 0

theorem hQ : ValidSchreier fi22Chain := fi22Chain_valid.1

theorem hF : ChainCheckFacts 3510 fi22OrigArrs fi22StrongArrs fi22BaseArr fi22WordArrs 4 :=
  chainCheckFacts fi22Order_check.1

theorem base_map : fi22Chain.base.toList.map Fin.val = [0, 1, 2, 3, 6, 4] := fi22Chain_base

theorem base_eq : fi22Chain.base.toList = (List.range 6).map (fun j => Fin.ofNat 3510 (bpL j)) := by
  apply List.map_injective_iff.2 Fin.val_injective
  rw [base_map, List.map_map]
  decide

theorem baseCount_eq : fi22Chain.baseCount = 6 := rfl

theorem bpL_lt (j : ℕ) (hj : j < 6) : bpL j < 3510 := by
  interval_cases j <;> decide

theorem fixes_iff (i : ℕ) (hi : i ≤ 6) (g : P) :
    (∀ b ∈ fi22Chain.base.toList.take i, g b = b) ↔ ∀ j < i, app g (bpL j) = bpL j := by
  rw [base_eq, ← List.map_take, List.take_range, Nat.min_eq_left hi]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  have hj' : bpL j < 3510 := bpL_lt j (by omega)
  have : (Fin.ofNat 3510 (bpL j)) = ⟨bpL j, hj'⟩ := Fin.ext (Nat.mod_eq_of_lt hj')
  rw [this, app, dif_pos hj', Fin.ext_iff]

theorem mem_level_iff (i : ℕ) (hi : i ≤ 6) (g : P) :
    g ∈ fi22Chain.levelSubgroup i ↔ g ∈ fi22P ∧ ∀ j < i, app g (bpL j) = bpL j := by
  rw [fi22Chain.mem_levelSubgroup_iff hQ i hi, ← fixes_iff i hi]
  rfl

theorem base_trivial : ∀ x ∈ fi22P, (∀ j < 6, app x (bpL j) = bpL j) → x = 1 := by
  intro x hx hfix
  have : x ∈ fi22Chain.levelSubgroup 6 := (mem_level_iff 6 le_rfl x).2 ⟨hx, hfix⟩
  have h6 : fi22Chain.levelSubgroup 6 = ⊥ := fi22Chain.levelSubgroup_terminal_eq_bot hQ
  rw [h6] at this
  exact Subgroup.mem_bot.1 this

end CFSG.LeanEval.Ore.Fi22S

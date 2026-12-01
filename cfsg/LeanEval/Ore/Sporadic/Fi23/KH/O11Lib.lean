module

public import LeanEval.Ore.Sporadic.Fi23.BigOrb
public import LeanEval.Ore.Sporadic.Fi23.BigWit

/-!
# Fi23 class 11: orbit-reduced centraliser bound for a *conjugate* representative

`Asm.cent_le_of_orbC` is `Asm.cent_le_of_orb` for an arbitrary valid code `g` with forcing table `frc`
(search configuration `Asm.cfgC ord frc g`, `ord` exponents), and `card_centralizer_conj` transports a
centraliser bound along conjugation.  Used for class 11 (`O11.lean`) with `g = invPath h ++ cs 11 ++ h`
chosen so that levels 1 and 3 are forced.
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig Fi23Tables CFSG.Sporadic.Fi23 CFSG.KD.Fi23K CFSG.KC.Fi23K

/-- the centraliser of a conjugate has the same cardinality -/
theorem card_centralizer_conj {G : Type*} [Group G] (x h : G) :
    Nat.card (Subgroup.centralizer ({h⁻¹ * x * h} : Set G)) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  refine Nat.card_congr
    { toFun := fun c => ⟨h * c.1 * h⁻¹, ?_⟩
      invFun := fun c => ⟨h⁻¹ * c.1 * h, ?_⟩
      left_inv := fun c => Subtype.ext (by simp [mul_assoc])
      right_inv := fun c => Subtype.ext (by simp [mul_assoc]) }
  · have hc := Subgroup.mem_centralizer_iff.1 c.2 (h⁻¹ * x * h) (Set.mem_singleton _)
    refine Subgroup.mem_centralizer_iff.2 fun z hz => ?_
    rw [Set.mem_singleton_iff] at hz
    subst hz
    calc z * (h * c.1 * h⁻¹) = h * ((h⁻¹ * z * h) * c.1) * h⁻¹ := by group
      _ = h * (c.1 * (h⁻¹ * z * h)) * h⁻¹ := by rw [hc]
      _ = h * c.1 * h⁻¹ * z := by group
  · have hc := Subgroup.mem_centralizer_iff.1 c.2 x (Set.mem_singleton _)
    refine Subgroup.mem_centralizer_iff.2 fun z hz => ?_
    rw [Set.mem_singleton_iff] at hz
    subst hz
    calc h⁻¹ * x * h * (h⁻¹ * c.1 * h) = h⁻¹ * (x * c.1) * h := by group
      _ = h⁻¹ * (c.1 * x) * h := by rw [hc]
      _ = h⁻¹ * c.1 * h * (h⁻¹ * x * h) := by group

namespace Asm

open Wit

/-- the search configuration for a code `g` with forcing table `frc` and `ord` exponents -/
@[expose] def cfgC (ord : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (g : List PA) : Cfg 31671 6 (List PA) :=
  Fi23Tab.fast.cfgF ord FXsP [] frc g g

/-- the representative check (Prop) for the configuration `cfgC ord frc g` -/
@[expose] def RepOKC (ord : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (g : List PA) (i r : ℕ) : Prop :=
  ¬ Fi23Tab.fast.pos i r < CNT i ∨
    (cfgC ord frc g).condK i [] [(false, i, Fi23Tab.fast.pos i r)] = false ∨
      (cfgC ord frc g).sub (6 - 1 - i) (i + 1) [(false, i, Fi23Tab.fast.pos i r)] = 0

theorem repOKC_of_subT (ord : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (g : List PA) (i r : ℕ)
    (h : (cfgC ord frc g).subT (6 - 1 - i) i [] (repT i r) = 0) : RepOKC ord frc g i r := by
  unfold RepOKC
  right
  unfold Cfg.subT at h
  by_cases hc : (cfgC ord frc g).condK i [] (repT i r) = true
  · right
    rw [if_pos hc] at h
    exact h
  · left
    have h2 : (cfgC ord frc g).condK i [] (repT i r) = false := by simpa using hc
    exact h2

/-- Boolean version of `RepOKC` -/
@[expose] def repBoolC (ord : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (g : List PA) (i r : ℕ) : Bool :=
  decide (¬ Fi23Tab.fast.pos i r < CNT i) ||
    ((cfgC ord frc g).condK i [] [(false, i, Fi23Tab.fast.pos i r)] == false ||
      (cfgC ord frc g).sub (6 - 1 - i) (i + 1) [(false, i, Fi23Tab.fast.pos i r)] == 0)

theorem repBoolC_sound {ord : ℕ} {frc : ℕ → Option (ℕ × ℕ)} {g : List PA} {i r : ℕ}
    (h : repBoolC ord frc g i r = true) : RepOKC ord frc g i r := by
  unfold repBoolC at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  unfold RepOKC
  tauto

/-- the scan test of the orbit-reduced `hcls` for `cfgC` -/
@[expose] def clsToC (ord : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (g : List PA) (A V : List ℕ) (i : ℕ)
    (t : List PA) : Bool :=
  decide (Fi23Tab.fast.path.ev t i ∈ A) || !((cfgC ord frc g).condK i [] t) ||
    decide (Fi23Tab.fast.path.ev t i ∈ V) || ((cfgC ord frc g).sub (6 - 1 - i) (i + 1) t == 0)

theorem hA_of_coverC (ord : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (g : List PA) (A V : List ℕ) (i : ℕ)
    (ws : List (ℕ × ℕ))
    (hcov : coverOK ws (forcedTs Fi23Tab.fast.path g frc Fi23Tab.fast.pos i []).length = true)
    (h : ∀ p ∈ ws, (((forcedTs Fi23Tab.fast.path g frc Fi23Tab.fast.pos i []).drop p.1).take
      p.2).all (clsToC ord frc g A V i) = true) :
    ∀ t ∈ forcedTs Fi23Tab.fast.path g frc Fi23Tab.fast.pos i [],
      Fi23Tab.fast.path.ev t i ∈ A ∨ (cfgC ord frc g).condK i [] t = false ∨
        (cfgC ord frc g).sub (6 - 1 - i) (i + 1) t = 0 ∨ Fi23Tab.fast.path.ev t i ∈ V := by
  intro t ht
  have := List.all_eq_true.1 (all_of_cover _ _ ws hcov h) t ht
  unfold clsToC at this
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at this
  tauto

/-- **Orbit-reduced centraliser bound for an arbitrary valid code `g`.** -/
theorem cent_le_of_orbC (ord : ℕ) (frc : ℕ → Option (ℕ × ℕ)) (g : List PA)
    (hg : Fi23Tab.fast.path.Valid g)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) →
      j < i ∧ app (Fi23Tab.fast.path.perm g ^ e) j = i)
    (A : ℕ → List ℕ) (R : ℕ → List ℕ)
    (F : ℕ → List (ℕ × ℕ × ℕ)) (Ys : ℕ → List (List PA))
    (hY : ∀ i < 6, ∀ y ∈ Ys i, chkY g y i = true)
    (hF : ∀ i < 6, forestGo 31671 (Ys i).length
      (fun j v => Fi23Tab.fast.path.ev ((Ys i).getD j []) v) (R i) (F i) = true)
    (hR : ∀ i < 6, ∀ r ∈ R i, RepOKC ord frc g i r)
    (hA : ∀ i < 6, ∀ t ∈ forcedTs Fi23Tab.fast.path g frc Fi23Tab.fast.pos i [],
      Fi23Tab.fast.path.ev t i ∈ A i ∨ (cfgC ord frc g).condK i [] t = false ∨
        (cfgC ord frc g).sub (6 - 1 - i) (i + 1) t = 0 ∨
        Fi23Tab.fast.path.ev t i ∈ R i ++ (F i).map (fun e => e.1)) :
    Nat.card (Subgroup.centralizer ({(⟨Fi23Tab.fast.path.perm g,
      Fi23Tab.fast.path.perm_mem _ hg⟩ : Gp)} : Set Gp)) ≤ Nprod A 0 6 := by
  have S := Fi23Tab.fast.setupF ord FXsP [] frc hg hg hfrc
    (fun fp hfp => absurd hfp List.not_mem_nil)
  refine cent_card_le_orb (Fi23Tab.fast.path.perm_mem _ hg) (c := cfgC ord frc g) S A R F
    (fun i => (Ys i).length) (fun i j v => Fi23Tab.fast.path.ev ((Ys i).getD j []) v)
    ?_ hF ?_ hA
  · intro i hi j hj
    have hy := hY i hi ((Ys i).getD j []) (by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    exact chkY_sound (by omega) hg hy
  · intro i hi t ht hr
    obtain ⟨k', hk', rfl⟩ := forcedTs_shape Fi23Tab.fast g frc hi ht
    have hev : Fi23Tab.fast.path.ev [(false, i, k')] i = Fi23Tab.fast.tev i k' i := rfl
    change Fi23Tab.fast.path.ev [(false, i, k')] i ∈ R i at hr
    rw [hev] at hr
    have hpos := Fi23Tab.fast.pos_eq i hi k' hk'
    have h := hR i hi _ hr
    unfold RepOKC at h
    rw [hpos] at h
    rcases h with h | h | h
    · exact absurd hk' h
    · exact Or.inl h
    · exact Or.inr h

end Asm

end CFSG.LeanEval.Ore.Fi23S

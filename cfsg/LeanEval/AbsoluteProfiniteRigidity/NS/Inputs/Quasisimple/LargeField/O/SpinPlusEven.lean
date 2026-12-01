module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinPlusRoot
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinSpecialBlock
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinTwin
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeO.Blocks
public import CFSG.LieType.Steinberg.CentralExt.SpinPlusCenter
public import CFSG.ClassicalInvolution.RouteD.TWU1Cliff
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinSignGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A1.SL2

/-!
# `Spin⁺_{2n}`, `n` even: the central element `ω` (node `om_lf_spinplus_even`)

`ω = ∏_l f_l(-1)` over the `n/2` disjoint coordinate pairs; the pair containing the plane is the
only one on which the standard automorphism may swap the twin `SL₂`'s.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LieType.Universal.Spin CFSG.LieType.Steinberg.SpinFrame
open scoped MatrixGroups
open CFSG.LieType.Steinberg NikolovSegal.Quasisimple.LargeField.A

variable {K : Type} [Field K]

section Pairs

variable (K) (m r : ℕ) (hr : m + 1 = 2 * r)

/-- first index of the `l`-th coordinate pair -/
@[expose] def pairI (l : Fin r) : Fin (m + 1) := ⟨2 * l.val, by have := l.isLt; omega⟩

/-- second index of the `l`-th coordinate pair -/
@[expose] def pairJ (l : Fin r) : Fin (m + 1) := ⟨2 * l.val + 1, by have := l.isLt; omega⟩

theorem pairI_ne_pairJ (l : Fin r) : pairI m r hr l ≠ pairJ m r hr l := by
  simp [Fin.ext_iff, pairI, pairJ]

variable (hm : 4 ≤ m)

/-- the `l`-th `tt` block -/
@[expose] noncomputable def blockA (l : Fin r) : SL(2, K) →* spinGroup (quadPlus (m + 1) K) :=
  (plusFrame (m + 1) K (by omega)).longSL2 (pairI_ne_pairJ m r hr l) true true

/-- the `l`-th `tf` block -/
@[expose] noncomputable def blockB (l : Fin r) : SL(2, K) →* spinGroup (quadPlus (m + 1) K) :=
  (plusFrame (m + 1) K (by omega)).longSL2 (pairI_ne_pairJ m r hr l) true false

theorem blockA_injective (l : Fin r) : Function.Injective (blockA K m r hr hm l) :=
  longSL2_injective _ _ _ _

theorem blockB_injective (l : Fin r) : Function.Injective (blockB K m r hr hm l) :=
  longSL2_injective _ _ _ _

theorem commute_blockAB (l : Fin r) (M N : SL(2, K)) :
    Commute (blockA K m r hr hm l M) (blockB K m r hr hm l N) :=
  HypFrame.commute_longSL2_twin _ (pairI_ne_pairJ m r hr l) true true M N

theorem commute_blockBA (l : Fin r) (M N : SL(2, K)) :
    Commute (blockB K m r hr hm l M) (blockA K m r hr hm l N) :=
  (HypFrame.commute_longSL2_twin _ (pairI_ne_pairJ m r hr l) true true N M).symm

theorem commute_blocks_ne {k l : Fin r} (hkl : k ≠ l) (X Y : Bool) (M N : SL(2, K)) :
    Commute ((plusFrame (m + 1) K (by omega)).longSL2 (pairI_ne_pairJ m r hr k) true X M)
      ((plusFrame (m + 1) K (by omega)).longSL2 (pairI_ne_pairJ m r hr l) true Y N) := by
  have : k.val ≠ l.val := fun h => hkl (Fin.ext h)
  refine DStar.TypeO.commute_longSL2_disjoint _ _ _ ?_ ?_ ?_ ?_ true X true Y M N <;>
    simp [Fin.ext_iff, pairI, pairJ] <;> omega

theorem blocks_type (ε : Bool) (φ : MulAut (spinGroup (quadPlus (m + 1) K)))
    (hφ : ∀ (i j : Fin (m + 1)) (hij : i ≠ j) (s t : Bool),
      ∀ x ∈ ((plusFrame (m + 1) K (by omega)).longSL2 hij s t).range,
        φ x ∈ ((plusFrame (m + 1) K (by omega)).longSL2 hij (plusFl m ε i s) (plusFl m ε j t)).range)
    (l : Fin r) :
    ((∀ x ∈ (blockA K m r hr hm l).range, φ x ∈ (blockA K m r hr hm l).range) ∧
      (∀ x ∈ (blockB K m r hr hm l).range, φ x ∈ (blockB K m r hr hm l).range)) ∨
    ((∀ x ∈ (blockA K m r hr hm l).range, φ x ∈ (blockB K m r hr hm l).range) ∧
      (∀ x ∈ (blockB K m r hr hm l).range, φ x ∈ (blockA K m r hr hm l).range)) := by
  have hI : ∀ s, plusFl m ε (pairI m r hr l) s = s := by
    intro s
    have : pairI m r hr l ≠ Fin.last m := by
      have := l.isLt
      simp [Fin.ext_iff, pairI]; omega
    simp [plusFl, this]
  have hA := hφ _ _ (pairI_ne_pairJ m r hr l) true true
  have hB := hφ _ _ (pairI_ne_pairJ m r hr l) true false
  rw [hI] at hA hB
  by_cases hP : ε = true ∧ pairJ m r hr l = Fin.last m
  · right
    have e1 : plusFl m ε (pairJ m r hr l) true = false := by simp [plusFl, hP]
    have e2 : plusFl m ε (pairJ m r hr l) false = true := by simp [plusFl, hP]
    rw [e1] at hA
    rw [e2] at hB
    exact ⟨hA, hB⟩
  · left
    have e1 : plusFl m ε (pairJ m r hr l) true = true := by simp [plusFl, hP]
    have e2 : plusFl m ε (pairJ m r hr l) false = false := by simp [plusFl, hP]
    rw [e1] at hA
    rw [e2] at hB
    exact ⟨hA, hB⟩

/-- the block playing the role of `R₁` -/
@[expose] noncomputable def gOne (κ : Bool) (l : Fin r) :
    SL(2, K) →* spinGroup (quadPlus (m + 1) K) :=
  if κ = false ∧ l.val + 1 = r then blockB K m r hr hm l else blockA K m r hr hm l

/-- the block playing the role of `R₂` -/
@[expose] noncomputable def gTwo (κ : Bool) (l : Fin r) :
    SL(2, K) →* spinGroup (quadPlus (m + 1) K) :=
  if κ = false ∧ l.val + 1 = r then blockA K m r hr hm l else blockB K m r hr hm l

theorem gOne_sup (κ : Bool) (l : Fin r) :
    (gOne K m r hr hm κ l).range ⊔ (gTwo K m r hr hm κ l).range =
      (blockA K m r hr hm l).range ⊔ (blockB K m r hr hm l).range := by
  unfold gOne gTwo
  split_ifs
  · exact sup_comm _ _
  · rfl

theorem plus_even_cover [Finite K] {M : ℕ} (hM : AutCover SL(2, K) M) (hK4 : 4 ≤ Nat.card K) :
    ∀ (γ : Fin M → MulAut (spinGroup (quadPlus (m + 1) K))) (κ : Bool),
      ∃ (a y : Fin M → spinGroup (quadPlus (m + 1) K)),
        prodFin (fun l : Fin r => gOne K m r hr hm κ l (-1)) =
          prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  intro γ κ
  choose c ε hcε using fun i => spinStab_plus_mono m hm hK4 (γ i)
  have hty : ∀ i l, ((∀ x ∈ (gOne K m r hr hm κ l).range,
        (γ i * MulAut.conj (c i)) x ∈ (gOne K m r hr hm κ l).range) ∧
      (∀ x ∈ (gTwo K m r hr hm κ l).range,
        (γ i * MulAut.conj (c i)) x ∈ (gTwo K m r hr hm κ l).range)) ∨
      ((∀ x ∈ (gOne K m r hr hm κ l).range,
        (γ i * MulAut.conj (c i)) x ∈ (gTwo K m r hr hm κ l).range) ∧
      (∀ x ∈ (gTwo K m r hr hm κ l).range,
        (γ i * MulAut.conj (c i)) x ∈ (gOne K m r hr hm κ l).range)) := by
    intro i l
    have := blocks_type K m r hr hm (ε i) (γ i * MulAut.conj (c i)) (hcε i) l
    unfold gOne gTwo
    split_ifs
    · rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩
    · exact this
  have hdis : ∀ k l, k ≠ l → ∀ x ∈ (gOne K m r hr hm κ k).range ⊔ (gTwo K m r hr hm κ k).range,
      ∀ y ∈ (gOne K m r hr hm κ l).range ⊔ (gTwo K m r hr hm κ l).range, Commute x y := by
    intro k l hkl
    rw [gOne_sup, gOne_sup]
    refine commute_sup _ _ _ _ ?_
    rintro x (⟨M1, rfl⟩ | ⟨M1, rfl⟩) y (⟨N1, rfl⟩ | ⟨N1, rfl⟩)
    · exact commute_blocks_ne K m r hr hm hkl true true M1 N1
    · exact commute_blocks_ne K m r hr hm hkl true false M1 N1
    · exact commute_blocks_ne K m r hr hm hkl false true M1 N1
    · exact commute_blocks_ne K m r hr hm hkl false false M1 N1
  obtain ⟨a, ha⟩ := blocks_special_cover hM (gOne K m r hr hm κ) (gTwo K m r hr hm κ)
    (fun l => by unfold gOne; split_ifs
                 · exact blockB_injective K m r hr hm l
                 · exact blockA_injective K m r hr hm l)
    (fun l => by
      unfold gOne gTwo; split_ifs
      · rintro _ ⟨M1, rfl⟩ _ ⟨N1, rfl⟩; exact commute_blockBA K m r hr hm l M1 N1
      · rintro _ ⟨M1, rfl⟩ _ ⟨N1, rfl⟩; exact commute_blockAB K m r hr hm l M1 N1)
    hdis (fun i => γ i * MulAut.conj (c i)) hty
  obtain ⟨y, hy⟩ := ha (fun _ => -1)
  refine ⟨fun i => c i * a i, y, hy.trans ?_⟩
  congr 1
  funext i
  simp [map_mul, mul_assoc]

theorem diagSL2_neg_one' : diagSL2 (-1 : Kˣ) = (-1 : SL(2, K)) := by
  apply Subtype.ext
  rw [coe_diagSL2, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem pairTorus_eq (l : Fin r) :
    CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed.pairTorus K (by omega : 3 ≤ m + 1) 0 l.val =
      blockA K m r hr hm l (-1) := by
  have h : 0 + 2 * l.val + 1 < m + 1 := by have := l.isLt; omega
  unfold CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed.pairTorus blockA
  rw [dif_pos h, HypFrame.longTorus_apply, diagSL2_neg_one']
  have key : ∀ (i j i' j' : Fin (m + 1)) (hij : i ≠ j) (hij' : i' ≠ j'), i = i' → j = j' →
      (plusFrame (m + 1) K (by omega)).longSL2 hij true true =
        (plusFrame (m + 1) K (by omega)).longSL2 hij' true true := by
    rintro i j i' j' _ _ rfl rfl; rfl
  rw [key _ _ (pairI m r hr l) (pairJ m r hr l) _ (pairI_ne_pairJ m r hr l)
    (Fin.ext (by simp [pairI])) (Fin.ext (by simp [pairJ]))]

theorem pairProd_eq (k : ℕ) (hk : k ≤ r) :
    CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed.pairProd K (by omega : 3 ≤ m + 1) 0 k =
      prodFin (fun l : Fin k => blockA K m r hr hm ⟨l.val, by omega⟩ (-1)) := by
  induction k with
  | zero => simp [CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed.pairProd, prodFin]
  | succ k ih =>
    rw [CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed.pairProd, ih (by omega), prodFin_castSucc]
    congr 1
    exact pairTorus_eq K m r hr hm ⟨k, by omega⟩

theorem negOne_eq_blocks (l : Fin r) :
    CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed.negOneS K (by omega : 3 ≤ m + 1) =
      blockA K m r hr hm l (-1) * blockB K m r hr hm l (-1) :=
  (CFSG.ClassicalInvolution.RouteD.TWU.longSL2_neg_one_mul_twin
    (CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed.quadPlus_ne_zero (by omega : 3 ≤ m + 1))
    (plusFrame (m + 1) K (by omega)) (pairI_ne_pairJ m r hr l) true true).symm

theorem Nomega_eq :
    CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed.negOneS K (by omega : 3 ≤ m + 1) *
        CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed.pairProd K (by omega : 3 ≤ m + 1) 0 r =
      prodFin (fun l : Fin r => gOne K m r hr hm false l (-1)) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [pairProd_eq K m (r' + 1) hr hm (r' + 1) le_rfl, prodFin_castSucc, prodFin_castSucc,
    negOne_eq_blocks K m (r' + 1) hr hm (Fin.last r')]
  have hlast : gOne K m (r' + 1) hr hm false (Fin.last r') = blockB K m (r' + 1) hr hm (Fin.last r') := by
    simp [gOne]
  have hcast : ∀ l : Fin r', gOne K m (r' + 1) hr hm false (Fin.castSucc l) =
      blockA K m (r' + 1) hr hm (Fin.castSucc l) := by
    intro l; have := l.isLt; simp [gOne]; omega
  rw [hlast]
  simp only [hcast]
  set a := blockA K m (r' + 1) hr hm (Fin.last r') (-1) with ha
  set b := blockB K m (r' + 1) hr hm (Fin.last r') (-1) with hb
  set P := prodFin fun l : Fin r' => blockA K m (r' + 1) hr hm (Fin.castSucc l) (-1) with hP
  have hab : a * b = b * a := (commute_blockAB K m (r' + 1) hr hm (Fin.last r') (-1) (-1)).eq
  have haP : Commute a P := by
    rw [hP]; unfold prodFin; apply Commute.list_prod_right; intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact commute_blocks_ne K m (r' + 1) hr hm (Fin.castSucc_lt_last k).ne.symm true true (-1) (-1)
  have hbP : Commute b P := by
    rw [hP]; unfold prodFin; apply Commute.list_prod_right; intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact commute_blocks_ne K m (r' + 1) hr hm (Fin.castSucc_lt_last k).ne.symm false true (-1) (-1)
  have haa : a * a = 1 := by rw [ha, ← map_mul, neg_one_mul, neg_neg, map_one]
  calc a * b * (P * a) = a * (b * P) * a := by simp only [mul_assoc]
    _ = a * (P * b) * a := by rw [hbP.eq]
    _ = (a * P) * (b * a) := by simp only [mul_assoc]
    _ = (P * a) * (a * b) := by rw [haP.eq, ← hab]
    _ = P * (a * a) * b := by simp only [mul_assoc]
    _ = P * b := by rw [haa]; simp

end Pairs

end NikolovSegal.Quasisimple.LargeField.O

namespace NikolovSegal.Quasisimple.LargeField.O

open CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed CFSG.LieType.Steinberg
open CFSG.LieType.Universal.Spin
open scoped MatrixGroups

/-- **Sub-leaf, plus type, `n` even**: `ω` and `Nω` are absorbed. -/
theorem spin_sign_plus_gap_even : ∃ K₀ L₁ : ℕ, ∀ (m r : ℕ) (hr : m + 1 = 2 * r) (hm : 4 ≤ m)
    (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
    ∀ γ : Fin L₁ → MulAut (spinGroup (quadPlus (m + 1) K)),
      ∃ a : Fin L₁ → spinGroup (quadPlus (m + 1) K),
      ∀ z ∈ Subgroup.center (spinGroup (quadPlus (m + 1) K)),
        z ≠ 1 → z ≠ negOneS K (by omega : 3 ≤ m + 1) →
        ∃ y : Fin L₁ → spinGroup (quadPlus (m + 1) K),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨K₁, M, hM⟩ := NikolovSegal.Quasisimple.LargeField.A1.sl2_autCover
  refine ⟨max K₁ 3, M + M, fun m r hr hm K _ _ hK γ => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK4 : 4 ≤ Nat.card K := by have := le_max_right K₁ 3; omega
  have hMK := hM K hK1
  have h3 : 3 ≤ m + 1 := by omega
  haveI : NeZero (m + 1) := ⟨by omega⟩
  obtain ⟨-, hker1, hker⟩ := spinToStatedProj_quadPlus (K := K) (n := m + 1) h3
  have hω : ActsBy (plusFrame (m + 1) K h3) (pairProd K h3 0 r) fun _ => -1 :=
    (actsBy_pairProd h3 0 (by omega)).congr (funext fun p => by
      rw [ite_eq_left ⟨Nat.zero_le _, by have := p.isLt; omega⟩])
  have hcls := coe_scalarSpin_eq_of_actsBy_neg h3 hω
  obtain ⟨a, ha⟩ := sign_combine {pairProd K h3 0 r}
    {negOneS K h3 * pairProd K h3 0 r}
    (fun γ' => by
      obtain ⟨a, y, hy⟩ := plus_even_cover K m r hr hm hMK hK4 γ' true
      refine ⟨a, fun z hz => ⟨y, ?_⟩⟩
      rw [Set.mem_singleton_iff.1 hz, pairProd_eq K m r hr hm r le_rfl]
      refine Eq.trans ?_ hy
      congr 1)
    (fun γ' => by
      obtain ⟨a, y, hy⟩ := plus_even_cover K m r hr hm hMK hK4 γ' false
      refine ⟨a, fun z hz => ⟨y, ?_⟩⟩
      rw [Set.mem_singleton_iff.1 hz, Nomega_eq K m r hr hm]
      exact hy) γ
  refine ⟨a, fun z hz hz1 hzN => ?_⟩
  have hzs : z ∈ ((scalarSpin (m + 1) K : Subgroup _) : Set (spinGroup (quadPlus (m + 1) K))) := by
    have h := hz
    rw [← hker, hker1] at h
    exact h
  rw [hcls] at hzs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzs
  rcases hzs with h | h | h | h
  · exact absurd h hz1
  · exact absurd h hzN
  · exact ha z (Or.inl h)
  · exact ha z (Or.inr h)

end NikolovSegal.Quasisimple.LargeField.O

module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinPlusEven

/-!
# `Spin⁺_{2n}`, `n` odd: the `ℤ/4` part of the centre (node `om_lf_spinplus_odd`)

`n = m + 1 = 2 r + 3`. The generator is `y = A · w`, `A = L₀₁(ι) R₀₁(ι)` and `w` the product of the
pair tori on `(1,2), (3,4), …`. Every factor lies in a long `SL₂` on non-last coordinates (hence
individually stable); the blocks `L₀₁, R₀₁, (1,2)` get dedicated slots, the pairs `(3,4), …` share
slots.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.LieType.Universal.Spin CFSG.LieType.Steinberg.SpinFrame
open scoped MatrixGroups Pointwise
open CFSG.LieType.Steinberg NikolovSegal.Quasisimple.LargeField.A

variable {K : Type} [Field K]

/-- `r` blocks with dedicated slot groups, general version of `sign_two_blocks`. -/
theorem sign_blocks {G : Type} [Group G] {M r : ℕ} (hM : AutCover SL(2, K) M)
    (f : Fin r → (SL(2, K) →* G)) (hinj : ∀ k, Function.Injective (f k))
    (γ : Fin (r * M) → MulAut G) (c : Fin (r * M) → G)
    (hc : ∀ i k x, x ∈ (f k).range ↔ (γ i * MulAut.conj (c i)) x ∈ (f k).range)
    (Z : Set G) (hZ : ∀ z ∈ Z, ∃ s : Fin r → G, (∀ k, s k ∈ (f k).range) ∧ z = prodFin s) :
    ∃ a : Fin (r * M) → G, ∀ z ∈ Z, ∃ y : Fin (r * M) → G,
      z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  have hA : ∀ k, AutCover (f k).range M := fun k =>
    AutCover.of_mulEquiv (MonoidHom.ofInjective (hinj k)) hM
  obtain ⟨a', ha'⟩ := blocks_cover (fun k => (f k).range) hA (fun i => γ i * MulAut.conj (c i))
    (fun k j x => hc (finProdFinEquiv (k, j)) k x) Z hZ
  refine ⟨fun i => c i * a' i, fun z hz => ?_⟩
  obtain ⟨y, hy⟩ := ha' z hz
  refine ⟨y, hy.trans ?_⟩
  congr 1
  funext i
  simp [map_mul, mul_assoc]

/-- Product of two covered sets, in concatenated slot families. -/
theorem sign_mul {G : Type} [Group G] {L₁ L₂ : ℕ} (Z₁ Z₂ : Set G)
    (h₁ : ∀ γ : Fin L₁ → MulAut G, ∃ a : Fin L₁ → G, ∀ z ∈ Z₁, ∃ y : Fin L₁ → G,
      z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i))
    (h₂ : ∀ γ : Fin L₂ → MulAut G, ∃ a : Fin L₂ → G, ∀ z ∈ Z₂, ∃ y : Fin L₂ → G,
      z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i))
    (γ : Fin (L₁ + L₂) → MulAut G) :
    ∃ a : Fin (L₁ + L₂) → G, ∀ z ∈ Z₁ * Z₂, ∃ y : Fin (L₁ + L₂) → G,
      z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨a₁, ha₁⟩ := h₁ (fun i => γ (Fin.castAdd L₂ i))
  obtain ⟨a₂, ha₂⟩ := h₂ (fun j => γ (Fin.natAdd L₁ j))
  have hβ : (fun i => γ i * MulAut.conj (Fin.append a₁ a₂ i)) =
      Fin.append (fun i => γ (Fin.castAdd L₂ i) * MulAut.conj (a₁ i))
        (fun j => γ (Fin.natAdd L₁ j) * MulAut.conj (a₂ j)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  refine ⟨Fin.append a₁ a₂, fun z hz => ?_⟩
  have c₁ : CoverSet Z₁ (Set.univ : Set G) (fun i => γ (Fin.castAdd L₂ i) * MulAut.conj (a₁ i)) :=
    fun z hz => by
      obtain ⟨y, hy⟩ := ha₁ z hz
      exact ⟨y, fun _ => trivial, hy⟩
  have c₂ : CoverSet Z₂ (Set.univ : Set G) (fun j => γ (Fin.natAdd L₁ j) * MulAut.conj (a₂ j)) :=
    fun z hz => by
      obtain ⟨y, hy⟩ := ha₂ z hz
      exact ⟨y, fun _ => trivial, hy⟩
  obtain ⟨y, -, hy⟩ := (c₁.mul c₂) z hz
  exact ⟨y, hy.trans (by congr 1; funext i; rw [← congrFun hβ i])⟩

section Pairs3

variable (K) (m r : ℕ) (hr : m + 1 = 2 * r + 3)

/-- first index of the `l`-th coordinate pair (offset `3`) -/
@[expose] def pairI3 (l : Fin r) : Fin (m + 1) := ⟨3 + 2 * l.val, by have := l.isLt; omega⟩

/-- second index of the `l`-th coordinate pair (offset `3`) -/
@[expose] def pairJ3 (l : Fin r) : Fin (m + 1) := ⟨3 + 2 * l.val + 1, by have := l.isLt; omega⟩

theorem pairI3_ne_pairJ3 (l : Fin r) : pairI3 m r hr l ≠ pairJ3 m r hr l := by
  simp [Fin.ext_iff, pairI3, pairJ3]

variable (hm : 4 ≤ m)

/-- the `l`-th `tt` block -/
@[expose] noncomputable def blockA3 (l : Fin r) : SL(2, K) →* spinGroup (quadPlus (m + 1) K) :=
  (plusFrame (m + 1) K (by omega)).longSL2 (pairI3_ne_pairJ3 m r hr l) true true

/-- the `l`-th `tf` block -/
@[expose] noncomputable def blockB3 (l : Fin r) : SL(2, K) →* spinGroup (quadPlus (m + 1) K) :=
  (plusFrame (m + 1) K (by omega)).longSL2 (pairI3_ne_pairJ3 m r hr l) true false

theorem blockA3_injective (l : Fin r) : Function.Injective (blockA3 K m r hr hm l) :=
  longSL2_injective _ _ _ _

theorem commute_blockA3B3 (l : Fin r) (M N : SL(2, K)) :
    Commute (blockA3 K m r hr hm l M) (blockB3 K m r hr hm l N) :=
  HypFrame.commute_longSL2_twin _ (pairI3_ne_pairJ3 m r hr l) true true M N

theorem commute_blocks3_ne {k l : Fin r} (hkl : k ≠ l) (X Y : Bool) (M N : SL(2, K)) :
    Commute ((plusFrame (m + 1) K (by omega)).longSL2 (pairI3_ne_pairJ3 m r hr k) true X M)
      ((plusFrame (m + 1) K (by omega)).longSL2 (pairI3_ne_pairJ3 m r hr l) true Y N) := by
  have : k.val ≠ l.val := fun h => hkl (Fin.ext h)
  refine DStar.TypeO.commute_longSL2_disjoint _ _ _ ?_ ?_ ?_ ?_ true X true Y M N <;>
    simp [Fin.ext_iff, pairI3, pairJ3] <;> omega

theorem blocks3_type (ε : Bool) (φ : MulAut (spinGroup (quadPlus (m + 1) K)))
    (hφ : ∀ (i j : Fin (m + 1)) (hij : i ≠ j) (s t : Bool),
      ∀ x ∈ ((plusFrame (m + 1) K (by omega)).longSL2 hij s t).range,
        φ x ∈ ((plusFrame (m + 1) K (by omega)).longSL2 hij (plusFl m ε i s) (plusFl m ε j t)).range)
    (l : Fin r) :
    ((∀ x ∈ (blockA3 K m r hr hm l).range, φ x ∈ (blockA3 K m r hr hm l).range) ∧
      (∀ x ∈ (blockB3 K m r hr hm l).range, φ x ∈ (blockB3 K m r hr hm l).range)) ∨
    ((∀ x ∈ (blockA3 K m r hr hm l).range, φ x ∈ (blockB3 K m r hr hm l).range) ∧
      (∀ x ∈ (blockB3 K m r hr hm l).range, φ x ∈ (blockA3 K m r hr hm l).range)) := by
  have hI : ∀ s, plusFl m ε (pairI3 m r hr l) s = s := by
    intro s
    have : pairI3 m r hr l ≠ Fin.last m := by
      have := l.isLt
      simp [Fin.ext_iff, pairI3]; omega
    simp [plusFl, this]
  have hA := hφ _ _ (pairI3_ne_pairJ3 m r hr l) true true
  have hB := hφ _ _ (pairI3_ne_pairJ3 m r hr l) true false
  rw [hI] at hA hB
  by_cases hP : ε = true ∧ pairJ3 m r hr l = Fin.last m
  · right
    have e1 : plusFl m ε (pairJ3 m r hr l) true = false := by simp [plusFl, hP]
    have e2 : plusFl m ε (pairJ3 m r hr l) false = true := by simp [plusFl, hP]
    rw [e1] at hA
    rw [e2] at hB
    exact ⟨hA, hB⟩
  · left
    have e1 : plusFl m ε (pairJ3 m r hr l) true = true := by simp [plusFl, hP]
    have e2 : plusFl m ε (pairJ3 m r hr l) false = false := by simp [plusFl, hP]
    rw [e1] at hA
    rw [e2] at hB
    exact ⟨hA, hB⟩

theorem plus_odd_pairs_cover [Finite K] {M : ℕ} (hM : AutCover SL(2, K) M) (hK4 : 4 ≤ Nat.card K) :
    ∀ γ : Fin M → MulAut (spinGroup (quadPlus (m + 1) K)),
      ∃ a : Fin M → spinGroup (quadPlus (m + 1) K), ∀ u : Fin r → SL(2, K),
        ∃ y : Fin M → spinGroup (quadPlus (m + 1) K),
          prodFin (fun l : Fin r => blockA3 K m r hr hm l (u l)) =
            prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  intro γ
  choose c ε hcε using fun i => spinStab_plus_mono m hm hK4 (γ i)
  have hty : ∀ i l, ((∀ x ∈ (blockA3 K m r hr hm l).range,
        (γ i * MulAut.conj (c i)) x ∈ (blockA3 K m r hr hm l).range) ∧
      (∀ x ∈ (blockB3 K m r hr hm l).range,
        (γ i * MulAut.conj (c i)) x ∈ (blockB3 K m r hr hm l).range)) ∨
      ((∀ x ∈ (blockA3 K m r hr hm l).range,
        (γ i * MulAut.conj (c i)) x ∈ (blockB3 K m r hr hm l).range) ∧
      (∀ x ∈ (blockB3 K m r hr hm l).range,
        (γ i * MulAut.conj (c i)) x ∈ (blockA3 K m r hr hm l).range)) := fun i l =>
    blocks3_type K m r hr hm (ε i) (γ i * MulAut.conj (c i)) (hcε i) l
  have hdis : ∀ k l, k ≠ l → ∀ x ∈ (blockA3 K m r hr hm k).range ⊔ (blockB3 K m r hr hm k).range,
      ∀ y ∈ (blockA3 K m r hr hm l).range ⊔ (blockB3 K m r hr hm l).range, Commute x y := by
    intro k l hkl
    refine commute_sup _ _ _ _ ?_
    rintro x (⟨M1, rfl⟩ | ⟨M1, rfl⟩) y (⟨N1, rfl⟩ | ⟨N1, rfl⟩)
    · exact commute_blocks3_ne K m r hr hm hkl true true M1 N1
    · exact commute_blocks3_ne K m r hr hm hkl true false M1 N1
    · exact commute_blocks3_ne K m r hr hm hkl false true M1 N1
    · exact commute_blocks3_ne K m r hr hm hkl false false M1 N1
  obtain ⟨a, ha⟩ := blocks_special_cover hM (blockA3 K m r hr hm) (blockB3 K m r hr hm)
    (blockA3_injective K m r hr hm)
    (fun l => by rintro _ ⟨M1, rfl⟩ _ ⟨N1, rfl⟩; exact commute_blockA3B3 K m r hr hm l M1 N1)
    hdis (fun i => γ i * MulAut.conj (c i)) hty
  refine ⟨fun i => c i * a i, fun u => ?_⟩
  obtain ⟨y, hy⟩ := ha u
  refine ⟨y, hy.trans ?_⟩
  congr 1
  funext i
  simp [map_mul, mul_assoc]

end Pairs3


section Ded

open CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed

theorem ne01 (m : ℕ) (hm : 4 ≤ m) : (⟨0, by omega⟩ : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by
  simp [Fin.ext_iff]
theorem ne12 (m : ℕ) (hm : 4 ≤ m) : (⟨1, by omega⟩ : Fin (m + 1)) ≠ ⟨2, by omega⟩ := by
  simp [Fin.ext_iff]

variable {K : Type} [Field K] {m : ℕ}

/-- the three dedicated blocks `L₀₁`, `R₀₁`, `(1,2)` -/
@[expose] noncomputable def ded (hm : 4 ≤ m) : Fin 3 → (SL(2, K) →* spinGroup (quadPlus (m + 1) K)) :=
  ![(plusFrame (m + 1) K (by omega)).longSL2 (ne01 m hm) true true,
    (plusFrame (m + 1) K (by omega)).longSL2 (ne01 m hm) true false,
    (plusFrame (m + 1) K (by omega)).longSL2 (ne12 m hm) true true]

theorem ded_injective (hm : 4 ≤ m) (k : Fin 3) : Function.Injective (ded (K := K) hm k) := by
  fin_cases k <;> exact longSL2_injective _ _ _ _

theorem ded_cover (hm : 4 ≤ m) [Finite K] {M : ℕ} (hM : AutCover SL(2, K) M) (hK4 : 4 ≤ Nat.card K)
    (γ : Fin (3 * M) → MulAut (spinGroup (quadPlus (m + 1) K))) :
    ∃ a : Fin (3 * M) → spinGroup (quadPlus (m + 1) K), ∀ u₀ u₁ u₂ : SL(2, K),
      ∃ y : Fin (3 * M) → spinGroup (quadPlus (m + 1) K),
        ded hm 0 u₀ * ded hm 1 u₁ * ded hm 2 u₂ =
          prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  choose c hc using fun i : Fin (3 * M) => spinStab_plus m hm hK4 (γ i)
  obtain ⟨a, ha⟩ := sign_blocks hM (ded hm) (ded_injective hm) γ c
    (fun i k x => by
      fin_cases k
      · exact hc i ⟨0, by omega⟩ ⟨1, by omega⟩ (by show 0 < m; omega) (by show 1 < m; omega)
          (ne01 m hm) true true x
      · exact hc i ⟨0, by omega⟩ ⟨1, by omega⟩ (by show 0 < m; omega) (by show 1 < m; omega)
          (ne01 m hm) true false x
      · exact hc i ⟨1, by omega⟩ ⟨2, by omega⟩ (by show 1 < m; omega) (by show 2 < m; omega)
          (ne12 m hm) true true x)
    {z | ∃ u₀ u₁ u₂ : SL(2, K), z = ded hm 0 u₀ * ded hm 1 u₁ * ded hm 2 u₂}
    (by
      rintro z ⟨u₀, u₁, u₂, rfl⟩
      refine ⟨![ded hm 0 u₀, ded hm 1 u₁, ded hm 2 u₂], fun k => ?_, ?_⟩
      · fin_cases k
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · simp [prodFin, List.ofFn_succ, mul_assoc])
  exact ⟨a, fun u₀ u₁ u₂ => ha _ ⟨u₀, u₁, u₂, rfl⟩⟩

end Ded

section Elt

open CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed

variable (K) (m r : ℕ) (hr : m + 1 = 2 * r + 3) (hm : 4 ≤ m)

theorem pairTorus3_eq (l : Fin r) :
    pairTorus K (by omega : 3 ≤ m + 1) 3 l.val = blockA3 K m r hr hm l (-1) := by
  have h : 3 + 2 * l.val + 1 < m + 1 := by have := l.isLt; omega
  unfold pairTorus blockA3
  rw [dif_pos h, HypFrame.longTorus_apply, diagSL2_neg_one']
  have key : ∀ (i j i' j' : Fin (m + 1)) (hij : i ≠ j) (hij' : i' ≠ j'), i = i' → j = j' →
      (plusFrame (m + 1) K (by omega)).longSL2 hij true true =
        (plusFrame (m + 1) K (by omega)).longSL2 hij' true true := by
    rintro i j i' j' _ _ rfl rfl; rfl
  rw [key _ _ (pairI3 m r hr l) (pairJ3 m r hr l) _ (pairI3_ne_pairJ3 m r hr l)
    (Fin.ext (by simp [pairI3])) (Fin.ext (by simp [pairJ3]))]

theorem pairProd3_eq (k : ℕ) (hk : k ≤ r) :
    pairProd K (by omega : 3 ≤ m + 1) 3 k =
      prodFin (fun l : Fin k => blockA3 K m r hr hm ⟨l.val, by omega⟩ (-1)) := by
  induction k with
  | zero => simp [pairProd, prodFin]
  | succ k ih =>
    rw [pairProd, ih (by omega), prodFin_castSucc]
    congr 1
    exact pairTorus3_eq K m r hr hm ⟨k, by omega⟩

theorem pairTorus_succ (n : ℕ) (hn : 3 ≤ n) (o l : ℕ) :
    pairTorus K hn o (l + 1) = pairTorus K hn (o + 2) l := by
  unfold pairTorus
  have : o + 2 * (l + 1) = o + 2 + 2 * l := by ring
  simp only [this]

theorem pairProd_shift (n : ℕ) (hn : 3 ≤ n) (o k : ℕ) :
    pairProd K hn o (k + 1) = pairTorus K hn o 0 * pairProd K hn (o + 2) k := by
  induction k with
  | zero => simp [pairProd]
  | succ k ih =>
    rw [pairProd, ih, pairTorus_succ, pairProd, mul_assoc]

theorem pairTorus_one_zero :
    pairTorus K (by omega : 3 ≤ m + 1) 1 0 = ded hm 2 (-1) := by
  have h : 1 + 2 * 0 + 1 < m + 1 := by omega
  unfold pairTorus
  rw [dif_pos h, HypFrame.longTorus_apply, diagSL2_neg_one']
  rfl

end Elt


section Gen

open CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed

variable {K : Type} [Field K] {m : ℕ}

/-- the candidate generator `y_ι = L₀₁(ι) R₀₁(ι) · w` of the `ℤ/4` centre -/
@[expose] noncomputable def yElt (hm : 4 ≤ m) (ι : Kˣ) : spinGroup (quadPlus (m + 1) K) :=
  ((plusFrame (m + 1) K (by omega)).longTorus (ne01 m hm) true true ι *
    (plusFrame (m + 1) K (by omega)).longTorus (ne01 m hm) true false ι) *
  pairProd K (by omega : 3 ≤ m + 1) 1 ((m + 1 - 1) / 2)

theorem plus_odd_cover (hm : 4 ≤ m) (r : ℕ) (hr : m + 1 = 2 * r + 3) [Finite K] {M : ℕ}
    (hM : AutCover SL(2, K) M) (hK4 : 4 ≤ Nat.card K)
    (γ : Fin (3 * M + M) → MulAut (spinGroup (quadPlus (m + 1) K))) :
    ∃ a : Fin (3 * M + M) → spinGroup (quadPlus (m + 1) K), ∀ ι : Kˣ,
      ∃ y : Fin (3 * M + M) → spinGroup (quadPlus (m + 1) K),
        yElt hm ι = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨a, ha⟩ := sign_mul
    {z | ∃ u₀ u₁ u₂ : SL(2, K), z = ded hm 0 u₀ * ded hm 1 u₁ * ded hm 2 u₂}
    {z | ∃ u : Fin r → SL(2, K), z = prodFin (fun l : Fin r => blockA3 K m r hr hm l (u l))}
    (fun γ' => by
      obtain ⟨a, ha⟩ := ded_cover hm hM hK4 γ'
      exact ⟨a, by rintro z ⟨u₀, u₁, u₂, rfl⟩; exact ha u₀ u₁ u₂⟩)
    (fun γ' => by
      obtain ⟨a, ha⟩ := plus_odd_pairs_cover K m r hr hm hM hK4 γ'
      exact ⟨a, by rintro z ⟨u, rfl⟩; exact ha u⟩) γ
  refine ⟨a, fun ι => ha _ ?_⟩
  refine ⟨ded hm 0 (diagSL2 ι) * ded hm 1 (diagSL2 ι) * ded hm 2 (-1),
    ⟨_, _, _, rfl⟩, prodFin (fun l : Fin r => blockA3 K m r hr hm l (-1)),
    ⟨fun _ => -1, rfl⟩, ?_⟩
  have h1 : (m + 1 - 1) / 2 = r + 1 := by omega
  unfold yElt
  rw [h1, pairProd_shift, pairTorus_one_zero K m r hr hm]
  have e3 := pairProd3_eq K m r hr hm r le_rfl
  change _ = _ * (_ * pairProd K _ 3 r)
  rw [e3]
  simp only [mul_assoc]
  rfl

end Gen


section Centre

open CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed

variable {K : Type} [Field K] {m : ℕ}

theorem N_mul_yElt (hm : 4 ≤ m) (ι : Kˣ) :
    negOneS K (by omega : 3 ≤ m + 1) * yElt hm ι = yElt hm (-ι) := by
  have hQ0 := quadPlus_ne_zero (K := K) (by omega : 3 ≤ m + 1)
  set F := plusFrame (m + 1) K (by omega) with hF
  have hN : negOneS K (by omega : 3 ≤ m + 1) = F.longSL2 (ne01 m hm) true true (-1) *
      F.longSL2 (ne01 m hm) true false (-1) :=
    (CFSG.ClassicalInvolution.RouteD.TWU.longSL2_neg_one_mul_twin hQ0 F (ne01 m hm) true true).symm
  have hL : F.longTorus (ne01 m hm) true true (-ι) =
      F.longSL2 (ne01 m hm) true true (-1) * F.longTorus (ne01 m hm) true true ι := by
    rw [← neg_one_mul, map_mul, HypFrame.longTorus_apply (F := F) (τ := -1), diagSL2_neg_one']
  have hR : F.longTorus (ne01 m hm) true false (-ι) =
      F.longSL2 (ne01 m hm) true false (-1) * F.longTorus (ne01 m hm) true false ι := by
    rw [← neg_one_mul, map_mul, HypFrame.longTorus_apply (F := F) (τ := -1), diagSL2_neg_one']
  have hc : Commute (F.longSL2 (ne01 m hm) true false (-1)) (F.longTorus (ne01 m hm) true true ι) :=
    (HypFrame.commute_longSL2_twin F (ne01 m hm) true true _ (-1)).symm
  unfold yElt
  rw [hN, hL, hR]
  change _ = (F.longSL2 (ne01 m hm) true true (-1) * F.longTorus (ne01 m hm) true true ι *
    (F.longSL2 (ne01 m hm) true false (-1) * F.longTorus (ne01 m hm) true false ι)) * _
  calc _ = F.longSL2 (ne01 m hm) true true (-1) * (F.longSL2 (ne01 m hm) true false (-1) *
        F.longTorus (ne01 m hm) true true ι) * F.longTorus (ne01 m hm) true false ι *
        pairProd K (by omega : 3 ≤ m + 1) 1 ((m + 1 - 1) / 2) := by
        simp only [mul_assoc]; rfl
    _ = _ := by rw [hc.eq]; simp only [mul_assoc]

theorem yElt_acts (hm : 4 ≤ m) (ho : Odd (m + 1)) {ι : Kˣ} (hι : ι ^ 2 = -1) :
    ActsBy (plusFrame (m + 1) K (by omega : 3 ≤ m + 1)) (yElt hm ι) (fun _ => -1) := by
  have hA := actsBy_longTorus_mul_longTorus (plusFrame (m + 1) K (by omega : 3 ≤ m + 1))
    (ne01 m hm) hι
  have hw := actsBy_pairProd_one (K := K) (by omega : 3 ≤ m + 1) ho
  exact (hA.mul hw).congr (funext fun p => by
    simp only [Pi.mul_apply]
    split_ifs <;> norm_num)

end Centre


section Final

open CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed

/-- **Sub-leaf, plus type, `n` odd**: the `ℤ/4` part of the centre is absorbed. -/
theorem spin_sign_plus_gap_odd : ∃ K₀ L₁ : ℕ, ∀ (n : ℕ) (hn : 5 ≤ n), Odd n →
    ∀ (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
    ∀ γ : Fin L₁ → MulAut (spinGroup (quadPlus n K)), ∃ a : Fin L₁ → spinGroup (quadPlus n K),
      ∀ z ∈ Subgroup.center (spinGroup (quadPlus n K)),
        z ≠ 1 → z ≠ CliffordAlgebra.spinGroup.negOne _ (quadPlus_ne_zero (by omega : 3 ≤ n)) →
        ∃ y : Fin L₁ → spinGroup (quadPlus n K),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨K₁, M, hM⟩ := NikolovSegal.Quasisimple.LargeField.A1.sl2_autCover
  refine ⟨max K₁ 3, 3 * M + M, fun n hn ho K _ _ hK γ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, m + 1 = 2 * r + 3 := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k - 1, by omega⟩
  have hm : 4 ≤ m := by omega
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK4 : 4 ≤ Nat.card K := by have := le_max_right K₁ 3; omega
  have h3 : 3 ≤ m + 1 := by omega
  haveI : NeZero (m + 1) := ⟨by omega⟩
  obtain ⟨a, ha⟩ := plus_odd_cover hm r hr (hM K hK1) hK4 γ
  refine ⟨a, fun z hz hz1 hzN => ?_⟩
  obtain ⟨-, hker1, hker⟩ := spinToStatedProj_quadPlus (K := K) (n := m + 1) h3
  have hzs : z ∈ ((scalarSpin (m + 1) K : Subgroup _) : Set (spinGroup (quadPlus (m + 1) K))) := by
    have h := hz
    rw [← hker, hker1] at h
    exact h
  by_cases hex : ∃ ι : Kˣ, ι ^ 2 = -1
  · obtain ⟨ι, hι⟩ := hex
    have hcls := coe_scalarSpin_eq_of_actsBy_neg h3 (yElt_acts hm ho hι)
    rw [hcls] at hzs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzs
    rcases hzs with h | h | h | h
    · exact absurd h hz1
    · exact absurd h hzN
    · obtain ⟨y, hy⟩ := ha ι
      exact ⟨y, h.trans hy⟩
    · obtain ⟨y, hy⟩ := ha (-ι)
      exact ⟨y, (h.trans (N_mul_yElt hm ι)).trans hy⟩
  · exfalso
    have h2 : (2 : K) ≠ 0 := by
      intro h2
      apply hex
      refine ⟨1, ?_⟩
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, one_pow, Units.val_neg]
      linear_combination h2
    obtain ⟨c, hc, hxc⟩ := exists_sign_of_mem h3 hzs
    rcases hc with rfl | rfl
    · rcases eq_one_or_eq_negOneS_of_mem_ker h3
          (mem_ker_of_forall_eq fun v => by rw [hxc, one_smul]) with h | h
      · exact hz1 h
      · exact hzN h
    · have hx' : ActsBy (plusFrame (m + 1) K h3) z fun _ => -1 := fun m r => hxc _
      obtain ⟨c', hc', -⟩ := exists_sq_eq_neg_one_of_actsBy h3 h2
        ((hx'.mul (actsBy_pairProd_one h3 ho)).congr (funext fun p => by
          simp only [Pi.mul_apply]
          split_ifs <;> norm_num))
      refine hex ⟨Units.mk0 c' ?_, ?_⟩
      · rintro rfl
        simp at hc'
      · apply Units.ext
        simpa [pow_two] using hc'

end Final

end NikolovSegal.Quasisimple.LargeField.O

module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinStabShort
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinPlusOdd
public import CFSG.LieType.Steinberg.CentralExt.SpinMinusCenter
public import CFSG.ClassicalInvolution.WeakCT.SpinMinus6Generated

/-!
# `Spin⁻_{2n}`, `n` odd: the `ℤ/4` part of the centre (node `om_lf_spinminus_z4`)

The generator is `y₀ · w'` with `y₀` the product of the pair tori and `w'` a torus element of the
short-root `SL₂(q²)` at the coordinate `0`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix CFSG.LieType.Universal.Spin CFSG.LieType.Universal.Spin.Twisted
open CFSG.LieType.Steinberg CFSG.LieType.Steinberg.CentralExt.SpinMinusClosed

variable {K : Type} [Field K] {b c : K}

theorem planeRefl_comp_neg {u : Fin 2 → K}
    (hperp : polarPlane b c planeOne u = 0) (hN : planeNorm b c u = 1) (p : Fin 2 → K) :
    planeRefl b c u (planeRefl b c planeOne p) = -p := by
  have hperp' : 2 * u 0 + b * u 1 = 0 := by
    simp [polarPlane, planeOne] at hperp
    linear_combination hperp
  have hN' : u 0 ^ 2 + b * u 0 * u 1 + c * u 1 ^ 2 = 1 := hN
  have h1 : planeNorm b c (planeOne : Fin 2 → K) = 1 := planeNorm_planeOne
  ext k
  fin_cases k
  · simp only [planeRefl, hN, h1, div_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    simp only [polarPlane, planeOne, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.mk_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (b * p 1) * hN' - (p 1 * (b * u 0 + c * u 1)) * hperp' + ((p 0 + b * p 1) * u 0) * hperp'
  · simp only [planeRefl, hN, h1, div_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    simp only [polarPlane, planeOne, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.mk_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-2 * p 1) * hN' + (p 1 * u 0 - (-p 0 - b * p 1) * u 1) * hperp'


section Centre

open CFSG.ClassicalInvolution.Models.TwistedPairs CFSG.ClassicalInvolution.WeakCT
open scoped MatrixGroups

variable [Finite K] {n : ℕ}

theorem negOneM_mem_short [Fact (∀ r : K, r ^ 2 ≠ -c + b * r)]
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (h2 : (2 : K) ≠ 0) (k : Fin (n - 1)) :
    negOneM n K b c ∈ (shortBlock hirr n k).range := by
  have := finite_shortField (b := b) (c := c)
  set h := shortBlock hirr n k (torusHom (ShortField b c) (-1)) with hh
  have hfc : fieldCoord (((-1 : (ShortField b c)ˣ)) : ShortField b c) = -planeOne := by
    ext j
    fin_cases j <;> simp [fieldCoord, planeOne, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hker : h ∈ (spinMatrix (quadMinus n K b c)).ker := by
    rw [ker_spinMatrix, MonoidHom.mem_ker, hh, shortBlock_torus, hfc]
    exact CFSG.ClassicalInvolution.WeakCT.spinAction_shortTorusElt_neg_planeOne hirr n k
  have hne : h ≠ 1 := by
    intro h1
    have hinj := shortBlock_injective hirr h2 n k
    have h1' : torusHom (ShortField b c) (-1) = 1 := hinj (h1.trans (map_one _).symm)
    have := congrArg (fun M : SL(2, ShortField b c) => (M : Matrix (Fin 2) (Fin 2) (ShortField b c)) 0 0) h1'
    simp [coe_torusHom] at this
    have h3 : (2 : ShortField b c) = 0 := by linear_combination -this
    exact h2 ((algebraMap K (ShortField b c)).injective (by rw [map_ofNat, map_zero]; exact h3))
  rcases eq_one_or_eq_negOneM_of_mem_ker hirr hker with h1 | h1
  · exact absurd h1 hne
  · exact ⟨_, h1⟩


theorem u₀_acts [Fact (∀ r : K, r ^ 2 ≠ -c + b * r)] (hn : 4 ≤ n)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hev : Even (n - 1)) (k : Fin (n - 1))
    {u : Fin 2 → K} (hperp : polarPlane b c planeOne u = 0) (hN : planeNorm b c u = 1) (v : Vm n K) :
    spinAction _ (pairProdM (K := K) n b c ((n - 1) / 2) * shortTorusElt n hirr k u) v = -v := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [planeNorm] at hN
  have hyF : ∀ (m : Fin (n - 1)) (u : Bool),
      spinAction _ (pairProdM (K := K) n b c ((n - 1) / 2)) (minusVec n m u) = -minusVec n m u :=
    fun m u => by
    have h := actsBy_pairProdM (K := K) (b := b) (c := c) (m := (n - 1) / 2) (by omega) m u
    simp only [minusFrame_vec] at h
    rw [ite_eq_left (by obtain ⟨k, hk⟩ := hev; have := m.isLt; omega), neg_one_smul] at h
    exact h
  have hwF : ∀ (m : Fin (n - 1)) (r : Bool),
      spinAction _ (shortTorusElt n hirr k u) (minusVec n m r) = minusVec n m r := fun m r => by
    rw [spinAction_shortTorusElt_minusVec n hirr k hu0, shortTorusScalar, hN]
    split_ifs <;> simp
  have hwP : ∀ p : Fin 2 → K, spinAction _ (shortTorusElt n hirr k u) (planeVec n p) =
      -planeVec n p := fun p => by
    rw [spinAction_shortTorusElt_planeVec n hirr k hu0, planeRefl_comp_neg hperp hN, planeVec_neg]
  have hbasis : ∀ a, spinAction _ (pairProdM (K := K) n b c ((n - 1) / 2) *
      shortTorusElt n hirr k u) (Pi.single a 1) = -Pi.single a 1 := by
    intro a
    rcases a with i | i | t
    · rw [show (Pi.single (Sum.inl i) 1 : Vm n K) = minusVec n i true from
        (minusVec_eq_single n i true).symm, map_mul, LinearEquiv.mul_apply, hwF, hyF]
    · rw [show (Pi.single (Sum.inr (Sum.inl i)) 1 : Vm n K) = minusVec n i false from
        (minusVec_eq_single n i false).symm, map_mul, LinearEquiv.mul_apply, hwF, hyF]
    · have hp : (Pi.single (Sum.inr (Sum.inr t)) 1 : Vm n K) = planeVec n (Pi.single t 1) := by
        funext v
        rcases v with j | j | u <;> simp [planeVec, Pi.single_apply]
      rw [hp, map_mul, LinearEquiv.mul_apply, hwP, map_neg, spinAction_pairProdM_planeVec]
  have hlin : ((spinAction _ (pairProdM (K := K) n b c ((n - 1) / 2) * shortTorusElt n hirr k u) :
      Vm n K ≃ₗ[K] Vm n K) : Vm n K →ₗ[K] Vm n K) = -LinearMap.id :=
    (Pi.basisFun K _).ext fun a => by
      rw [Pi.basisFun_apply, LinearEquiv.coe_coe, hbasis, LinearMap.neg_apply, LinearMap.id_apply]
  exact LinearMap.congr_fun hlin v


theorem minus_centre [Fact (∀ r : K, r ^ 2 ≠ -c + b * r)] (hn : 4 ≤ n)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) {z : spinGroup (quadMinus n K b c)}
    (hz : z ∈ Subgroup.center _) (hz1 : z ≠ 1) (hzN : z ≠ negOneM n K b c) :
    Odd n ∧ (2 : K) ≠ 0 ∧ ∃ s ∈ (shortBlock hirr n ⟨0, by omega⟩).range,
      z = pairProdM n b c ((n - 1) / 2) * s := by
  obtain ⟨-, hker1, hker⟩ := spinToStatedProj_quadMinus (n := n) (K := K) hn hirr
  have hzs : z ∈ scalarSpinM n K b c := by
    have h := hz
    rw [← hker, hker1] at h
    exact h
  by_cases h2 : (2 : K) = 0
  · exfalso
    rw [scalarSpinM_eq_bot_of_two_eq_zero hirr h2] at hzs
    exact hz1 (Subgroup.mem_bot.1 hzs)
  obtain ⟨e, he, hze⟩ := exists_sign_of_mem hzs
  rcases he with rfl | rfl
  · exfalso
    rcases eq_one_or_eq_negOneM_of_mem_ker hirr
      (mem_ker_of_forall_eq fun v => by rw [hze, one_smul]) with h | h
    · exact hz1 h
    · exact hzN h
  have hzneg : ∀ v, spinAction _ z v = -v := fun v => by rw [hze, neg_one_smul]
  have hS := isSquare_of_actsNeg hirr h2 hn hzneg
  have hν : ¬IsSquare (b ^ 2 - 4 * c) := by
    rintro ⟨r, hr⟩
    apply hirr ((r - b) / 2)
    field_simp
    linear_combination -hr
  have heven : Even (n - 1) := by
    by_contra hodd
    obtain ⟨r, hr⟩ := hS
    rw [(Nat.not_even_iff_odd.1 hodd).neg_one_pow] at hr
    exact hν ⟨r, by linear_combination hr⟩
  have hnodd : Odd n := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨k, by omega⟩
  refine ⟨hnodd, h2, ?_⟩
  obtain ⟨r, hr⟩ := hS
  rw [heven.neg_one_pow, one_mul] at hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hν ⟨0, by linear_combination -hr⟩
  have ht : (2 / r : K) ≠ 0 := div_ne_zero h2 hr0
  set u : Fin 2 → K := (2 / r) • planePerp b with hu
  have hperp : polarPlane b c planeOne u = 0 := polarPlane_planeOne_smul_planePerp h2 _
  have hN : planeNorm b c u = 1 := by
    rw [hu, planeNorm_smul_planePerp h2, hr]
    field_simp
    rw [show (4 : K) = 2 ^ 2 by norm_num]
    exact div_self (pow_ne_zero 2 h2)
  set k0 : Fin (n - 1) := ⟨0, by omega⟩ with hk0
  have hu0 : u ≠ 0 := by
    rintro h0
    rw [h0] at hN
    simp [planeNorm] at hN
  set y₀ := pairProdM (K := K) n b c ((n - 1) / 2) with hy₀
  set w' := shortTorusElt n hirr k0 u with hw'
  have hw'mem : w' ∈ (shortBlock hirr n k0).range := by
    have := finite_shortField (b := b) (c := c)
    refine ⟨torusHom (ShortField b c) (Units.mk0 ⟨u 0, u 1⟩ ?_), ?_⟩
    · intro h0
      apply hu0
      ext j; fin_cases j
      · exact congrArg QuadraticAlgebra.re h0
      · exact congrArg QuadraticAlgebra.im h0
    · rw [shortBlock_torus]
      congr 1
      ext j; fin_cases j <;> rfl
  have hacts := u₀_acts hn hirr heven k0 hperp hN
  have hcls := coe_scalarSpinM_eq_of_actsNeg hirr hacts
  have hzs' : z ∈ ((scalarSpinM n K b c : Subgroup _) : Set (spinGroup (quadMinus n K b c))) := hzs
  rw [hcls] at hzs'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzs'
  rcases hzs' with h | h | h | h
  · exact absurd h hz1
  · exact absurd h hzN
  · exact ⟨w', hw'mem, h⟩
  · refine ⟨negOneM n K b c * w', Subgroup.mul_mem _ (negOneM_mem_short hirr h2 k0) hw'mem, ?_⟩
    rw [h, ← mul_assoc, (commute_negOneM y₀).eq, mul_assoc]

end Centre


section Cover

open CFSG.ClassicalInvolution.Models.TwistedPairs CFSG.ClassicalInvolution.WeakCT
open NikolovSegal.Quasisimple.LargeField.A
open scoped MatrixGroups

variable [Finite K] {n : ℕ}

theorem idxI_ne (R : ℕ) (hR : n - 1 = 2 * R) (l : Fin R) :
    (⟨2 * l.val, by have := l.isLt; omega⟩ : Fin (n - 1)) ≠ ⟨2 * l.val + 1, by have := l.isLt; omega⟩ := by
  simp [Fin.ext_iff]

/-- the `l`-th pair block of `Spin⁻` -/
@[expose] noncomputable def mBlock (b c : K) (R : ℕ) (hR : n - 1 = 2 * R) (l : Fin R) :
    SL(2, K) →* spinGroup (quadMinus n K b c) :=
  (minusFrame n b c).toHypFrame.longSL2 (idxI_ne R hR l) true true

theorem mBlock_injective (b c : K) (R : ℕ) (hR : n - 1 = 2 * R) (l : Fin R) :
    Function.Injective (mBlock (n := n) b c R hR l) :=
  CFSG.LieType.Steinberg.SpinFrame.longSL2_injective _ _ _ _

theorem pairTorusM_eq (b c : K) (R : ℕ) (hR : n - 1 = 2 * R) (l : Fin R) :
    pairTorusM (K := K) n b c l.val = mBlock b c R hR l (-1) := by
  have h : 2 * l.val + 1 < n - 1 := by have := l.isLt; omega
  unfold pairTorusM mBlock
  rw [dif_pos h, HypFrame.longTorus_apply, diagSL2_neg_one']

theorem pairProdM_eq (b c : K) (R : ℕ) (hR : n - 1 = 2 * R) (k : ℕ) (hk : k ≤ R) :
    pairProdM (K := K) n b c k =
      prodFin (fun l : Fin k => mBlock b c R hR ⟨l.val, by omega⟩ (-1)) := by
  induction k with
  | zero => simp [pairProdM, prodFin]
  | succ k ih =>
    rw [pairProdM, ih (by omega), prodFin_castSucc]
    congr 1
    exact pairTorusM_eq b c R hR ⟨k, by omega⟩

theorem commute_mBlock_ne (b c : K) (R : ℕ) (hR : n - 1 = 2 * R) {k l : Fin R} (hkl : k ≠ l)
    (x y : spinGroup (quadMinus n K b c)) (hx : x ∈ (mBlock b c R hR k).range)
    (hy : y ∈ (mBlock b c R hR l).range) : Commute x y := by
  obtain ⟨M1, rfl⟩ := hx
  obtain ⟨N1, rfl⟩ := hy
  have : k.val ≠ l.val := fun h => hkl (Fin.ext h)
  refine DStar.TypeO.commute_longSL2_disjoint _ _ _ ?_ ?_ ?_ ?_ true true true true M1 N1 <;>
    simp [Fin.ext_iff] <;> omega

theorem minus_shared_cover (hn : 4 ≤ n) (b c : K) (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hK4 : 4 ≤ Nat.card K) {M : ℕ} (hM : AutCover SL(2, K) M) (R : ℕ) (hR : n - 1 = 2 * R)
    (γ : Fin M → MulAut (spinGroup (quadMinus n K b c))) :
    ∃ a : Fin M → spinGroup (quadMinus n K b c), ∃ y : Fin M → spinGroup (quadMinus n K b c),
      pairProdM (K := K) n b c R = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  choose cc hcc using fun i : Fin M => spinStab_minus n hn b c hirr hK4 (γ i)
  have hφ : ∀ i l x, x ∈ (mBlock b c R hR l).range ↔
      (γ i * MulAut.conj (cc i)) x ∈ (mBlock b c R hR l).range := fun i l x =>
    hcc i _ _ (idxI_ne R hR l) true true x
  have hA : ∀ l, AutCover (mBlock b c R hR l).range M := fun l =>
    AutCover.of_mulEquiv (MonoidHom.ofInjective (mBlock_injective b c R hR l)) hM
  obtain ⟨a', ha', hcs⟩ := coverSet_blocks (fun i => γ i * MulAut.conj (cc i))
    (fun l => (mBlock b c R hR l).range) (fun l => {mBlock b c R hR l (-1)})
    (fun k l hkl x hx y hy => commute_mBlock_ne b c R hR hkl x y hx hy)
    (fun i l x hx => (hφ i l x).1 hx)
    (fun l => by
      obtain ⟨a, ha, hc⟩ := block_cover (mBlock b c R hR l).range (hA l)
        (fun i => γ i * MulAut.conj (cc i)) (hφ · l)
      refine ⟨a, ha, ?_⟩
      rintro g (rfl : g = _)
      obtain ⟨y, hy, e⟩ := hc _ ⟨-1, rfl⟩
      exact ⟨y, hy, e⟩)
  obtain ⟨x, -, hx⟩ := hcs (prodFin fun l : Fin R => mBlock b c R hR l (-1))
    ⟨fun l => mBlock b c R hR l (-1), fun l => rfl, rfl⟩
  refine ⟨fun i => cc i * a' i, x, ?_⟩
  rw [pairProdM_eq b c R hR R le_rfl]
  refine hx.trans ?_
  congr 1
  funext i
  simp [map_mul, mul_assoc]

end Cover


section Final

open CFSG.ClassicalInvolution.Models.TwistedPairs
open NikolovSegal.Quasisimple.LargeField.A
open scoped MatrixGroups Pointwise

theorem minus_ded_cover {K : Type} [Field K] [Finite K] {b c : K} {n : ℕ}
    [Fact (∀ r : K, r ^ 2 ≠ -c + b * r)] (hn : 4 ≤ n)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (h2 : (2 : K) ≠ 0) (hK4 : 4 ≤ Nat.card K) {M : ℕ}
    (hM : AutCover SL(2, ShortField b c) M) (k : Fin (n - 1))
    (γ : Fin (1 * M) → MulAut (spinGroup (quadMinus n K b c))) :
    ∃ a : Fin (1 * M) → spinGroup (quadMinus n K b c),
      ∀ s ∈ (shortBlock hirr n k).range, ∃ y : Fin (1 * M) → spinGroup (quadMinus n K b c),
        s = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  have := finite_shortField (b := b) (c := c)
  choose cc hcc using fun i : Fin (1 * M) => spinStab_short n hn b c hirr hK4 (γ i)
  obtain ⟨a, ha⟩ := sign_blocks hM (fun _ : Fin 1 => shortBlock hirr n k)
    (fun _ => shortBlock_injective hirr h2 n k) γ cc
    (fun i _ x => hcc i k x) ((shortBlock hirr n k).range : Set _)
    (fun z hz => ⟨fun _ => z, fun _ => hz, by simp [prodFin]⟩)
  exact ⟨a, fun s hs => ha s hs⟩


/-- **Sub-leaf**: the part of the centre of `Spin⁻` outside `{1, N}` (`ℤ/4`, `n` odd). -/
theorem spin_sign_minus_gap : ∃ K₀ L₁ : ℕ, ∀ (n : ℕ), 4 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (b c : K) (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0),
    ∀ γ : Fin L₁ → MulAut (spinGroup (quadMinus n K b c)),
      ∃ a : Fin L₁ → spinGroup (quadMinus n K b c),
      ∀ z ∈ Subgroup.center (spinGroup (quadMinus n K b c)),
        z ≠ 1 → z ≠ CliffordAlgebra.spinGroup.negOne _
          (nondegenerate_quadMinus_of_finite n K hirr).ne_zero →
        ∃ y : Fin L₁ → spinGroup (quadMinus n K b c),
        z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i) := by
  obtain ⟨K₁, M, hM⟩ := NikolovSegal.Quasisimple.LargeField.A1.sl2_autCover
  refine ⟨max K₁ 3, M + 1 * M, fun n hn K _ _ hK b c hirr γ => ?_⟩
  haveI := fact_shortField hirr
  haveI := finite_shortField (b := b) (c := c)
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK4 : 4 ≤ Nat.card K := by have := le_max_right K₁ 3; omega
  have hcardS : Nat.card K ≤ Nat.card (ShortField b c) := by
    rw [Nat.card_congr (QuadraticAlgebra.equivProd (-c) b), Nat.card_prod]
    have : 0 < Nat.card K := Nat.card_pos
    nlinarith
  by_cases hodd : Odd n ∧ (2 : K) ≠ 0
  · obtain ⟨hodd, h2⟩ := hodd
    obtain ⟨R, hR⟩ : ∃ R, n - 1 = 2 * R := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    have hRd : (n - 1) / 2 = R := by omega
    obtain ⟨a, ha⟩ := sign_mul {pairProdM (K := K) n b c R}
      ((shortBlock hirr n ⟨0, by omega⟩).range : Set (spinGroup (quadMinus n K b c)))
      (fun γ' => by
        obtain ⟨a, y, hy⟩ := minus_shared_cover hn b c hirr hK4 (hM K hK1) R hR γ'
        exact ⟨a, by rintro z rfl; exact ⟨y, hy⟩⟩)
      (fun γ' => by
        obtain ⟨a, ha⟩ := minus_ded_cover hn hirr h2 hK4 (hM (ShortField b c)
          (lt_of_lt_of_le hK1 hcardS)) ⟨0, by omega⟩ γ'
        exact ⟨a, fun s hs => ha s hs⟩) γ
    refine ⟨a, fun z hz hz1 hzN => ?_⟩
    obtain ⟨-, -, s, hs, rfl⟩ := minus_centre hn hirr hz hz1 hzN
    rw [hRd] at *
    exact ha _ ⟨_, rfl, s, hs, rfl⟩
  · refine ⟨fun _ => 1, fun z hz hz1 hzN => ?_⟩
    obtain ⟨h1, h2, -⟩ := minus_centre hn hirr hz hz1 hzN
    exact absurd ⟨h1, h2⟩ hodd

end Final

end NikolovSegal.Quasisimple.LargeField.O

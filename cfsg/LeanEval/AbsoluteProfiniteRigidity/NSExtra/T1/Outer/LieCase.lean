module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Lie.Case
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.CenterBound
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.OrderBound
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.InnerBdd
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Mono
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.AutQuot
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Clifford
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Overgroup
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Skeleton
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# T1, groups of Lie type: assembly of the outer route

Real-analysis and arithmetic part: polylogarithmic quantities in the quasirandomness degree `m`
are eventually below `m^(3/5)`.

Blueprint node: `Lie-L` (`lieLargeFieldCase_of_outer`) in `BLUEPRINT.md`.
Main result: `lieLargeFieldCase_of_outer`, the outer-route assembly of the Lie type large field
case from the three Lie-theoretic inputs of `Outer/Interface.lean`.
Reference: Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv:1102.3037).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

open Filter Asymptotics

/-- `c (log x)^k ≤ x^(3/5)` for large `x`. -/
lemma exists_mul_log_pow_le_rpow (c : ℝ) (k : ℕ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → c * (Real.log x) ^ k ≤ x ^ (3 / 5 : ℝ) := by
  have h := isLittleO_log_rpow_rpow_atTop (s := 3 / 5) (k : ℝ) (by norm_num)
  have h2 := h.bound (c := 1 / (|c| + 1)) (by positivity)
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h2.and (eventually_ge_atTop 1))
  refine ⟨max X 1, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨hb, hx1⟩ := hX x ((le_max_left _ _).trans hx)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hx0 : 0 ≤ x := by linarith
  rw [Real.rpow_natCast] at hb
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hb
  have hp : 0 ≤ Real.log x ^ k := by positivity
  have habs : c * Real.log x ^ k ≤ |c| * Real.log x ^ k :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hp
  have : (|c| + 1) * Real.log x ^ k ≤ x ^ (3 / 5 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ |c| + 1)
    have e : (|c| + 1) * (1 / (|c| + 1) * x ^ (3 / 5 : ℝ)) = x ^ (3 / 5 : ℝ) := by
      field_simp
    linarith
  nlinarith

/-- The arithmetic core: if `q^(u/10) ≤ 10 m`, `z ≤ Cz u`, `e ≤ Co u (log₂ q + 1)` and `m` is
large, then `4 C₀ z e^(4D) ≤ m^(3/5)`. -/
lemma exists_polylog_le (C₀ : ℝ) (D Cz Co : ℕ) :
    ∃ M₀ : ℕ, 3 ≤ M₀ ∧ ∀ u q m z e : ℕ, 2 ≤ q → 1 ≤ u →
      (q : ℝ) ^ ((u : ℝ) / 10) ≤ 10 * m → z ≤ Cz * u → e ≤ Co * u * (Nat.log 2 q + 1) →
      M₀ ≤ m → 4 * C₀ * z * (e : ℝ) ^ (4 * D) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
  set c : ℝ := 10 * (4 * |C₀| * Cz * 30 * (30 * Co) ^ (4 * D))
  obtain ⟨X, hX1, hX⟩ := exists_mul_log_pow_le_rpow c (4 * D + 1)
  refine ⟨max 3 ⌈X⌉₊, le_max_left _ _, fun u q m z e hq hu hqu hz he hm => ?_⟩
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hmX : X ≤ m := (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hm0 : (0 : ℝ) < m := by linarith
  set lg := Real.log (10 * m) with hlg
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  -- take logs of the hypothesis
  have h1 : (u : ℝ) / 10 * Real.log q ≤ lg := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by positivity) hqu
  have hnl : (Nat.log 2 q : ℝ) ≤ Real.log q / Real.log 2 := by
    have := Real.natLog_le_logb q 2
    simpa [Real.logb] using this
  have hl : (Nat.log 2 q : ℝ) + 1 ≤ 2 * Real.log q / Real.log 2 := by
    have : (1 : ℝ) ≤ Real.log q / Real.log 2 := by
      rw [le_div_iff₀ (by linarith)]; linarith
    calc (Nat.log 2 q : ℝ) + 1 ≤ Real.log q / Real.log 2 + Real.log q / Real.log 2 := by linarith
      _ = 2 * Real.log q / Real.log 2 := by ring
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hul : (u : ℝ) * ((Nat.log 2 q : ℝ) + 1) ≤ 30 * lg := by
    have : (u : ℝ) * ((Nat.log 2 q : ℝ) + 1) ≤ u * (2 * Real.log q / Real.log 2) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    refine this.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    have hlg0' : 0 ≤ lg := by
      have : 0 ≤ (u : ℝ) / 10 * Real.log q := by
        have : 0 ≤ Real.log q := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2)]
        positivity
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog2.le hlg0']
  have hl1 : (1 : ℝ) ≤ (Nat.log 2 q : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Nat.log 2 q := Nat.cast_nonneg _
    linarith
  have hu30 : (u : ℝ) ≤ 30 * lg := by nlinarith
  have hlg0 : 0 ≤ lg := by linarith [show (0 : ℝ) ≤ u from by positivity]
  have hz' : (z : ℝ) ≤ Cz * (30 * lg) := by
    calc (z : ℝ) ≤ (Cz : ℝ) * u := by exact_mod_cast hz
      _ ≤ Cz * (30 * lg) := mul_le_mul_of_nonneg_left hu30 (Nat.cast_nonneg _)
  have he' : (e : ℝ) ≤ Co * (30 * lg) := by
    calc (e : ℝ) ≤ (Co : ℝ) * u * ((Nat.log 2 q : ℝ) + 1) := by exact_mod_cast he
      _ = Co * (u * ((Nat.log 2 q : ℝ) + 1)) := by ring
      _ ≤ Co * (30 * lg) := mul_le_mul_of_nonneg_left hul (Nat.cast_nonneg _)
  have hpow : (e : ℝ) ^ (4 * D) ≤ (Co * (30 * lg)) ^ (4 * D) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) he' _
  have hmain : 4 * C₀ * z * (e : ℝ) ^ (4 * D) ≤
      (4 * |C₀| * Cz * 30 * (30 * Co) ^ (4 * D)) * lg ^ (4 * D + 1) := by
    have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
    calc 4 * C₀ * z * (e : ℝ) ^ (4 * D) ≤ 4 * |C₀| * z * (e : ℝ) ^ (4 * D) := by
          gcongr; exact le_abs_self _
      _ ≤ 4 * |C₀| * (Cz * (30 * lg)) * (Co * (30 * lg)) ^ (4 * D) := by gcongr
      _ = (4 * |C₀| * Cz * 30 * (30 * Co) ^ (4 * D)) * lg ^ (4 * D + 1) := by
          rw [mul_pow, mul_pow, pow_succ]; ring
  have hx := hX (10 * m) (by linarith)
  have h10 : (10 * (m : ℝ)) ^ (3 / 5 : ℝ) ≤ 10 * (m : ℝ) ^ (3 / 5 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hm0.le]
    have : (10 : ℝ) ^ (3 / 5 : ℝ) ≤ 10 := by
      calc (10 : ℝ) ^ (3 / 5 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 10 := Real.rpow_one _
    gcongr
  have : 10 * ((4 * |C₀| * Cz * 30 * (30 * Co) ^ (4 * D)) * lg ^ (4 * D + 1)) ≤
      10 * (m : ℝ) ^ (3 / 5 : ℝ) := by
    have : c * lg ^ (4 * D + 1) ≤ 10 * (m : ℝ) ^ (3 / 5 : ℝ) := hx.trans h10
    simpa [c, mul_assoc] using this
  linarith

/-- The rank of a valid Lie type index is at most four times its untwisted rank. -/
theorem rank_le_four_mul_untwistedRank (d : TauCeti.ValidLieTypeIndex) :
    d.rank ≤ 4 * NikolovSegal.T1.untwistedRank d.1 := by
  obtain ⟨d, hd⟩ := d
  cases d <;> simp [TauCeti.ValidLieTypeIndex.rank, TauCeti.ValidLieTypeIndex.dynkinType,
    TauCeti.LieTypeIndex.dynkinType, NikolovSegal.T1.untwistedRank] <;> omega

/-- A finite non-abelian simple group is quasisimple. -/
lemma isQuasisimple_of_simple {T : Type u} [Group T] [IsSimpleGroup T]
    (hnc : ¬ ∀ a b : T, a * b = b * a) : IsQuasisimple T := by
  have hc : Subgroup.center T = ⊥ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center T) with h | h
    · exact h
    · exfalso; apply hnc; intro a b
      have : a ∈ Subgroup.center T := h ▸ Subgroup.mem_top a
      exact ((Subgroup.mem_center_iff.1 this) b).symm
  have hd : commutator T = ⊤ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (commutator T) with h | h
    · exfalso; apply hnc; intro a b
      have : a * b * a⁻¹ * b⁻¹ ∈ commutator T := Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
        (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot] at this
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = b * a := by rw [this, one_mul]
    · exact h
  refine ⟨hd, ?_⟩
  exact ((QuotientGroup.quotientMulEquivOfEq hc).trans (QuotientGroup.quotientBot)).isSimpleGroup

/-- The kernel of the conjugation homomorphism `S → Aut S` is the center. -/
lemma ker_conj_eq_center (S : Type*) [Group S] :
    (MulAut.conj (G := S)).ker = Subgroup.center S := by
  ext z
  rw [Subgroup.mem_center_iff, MonoidHom.mem_ker]
  constructor
  · intro h g
    have := congrArg (fun φ : MulAut S => φ g) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    calc g * z = (z * g * z⁻¹) * z := by rw [this]
      _ = z * g := by group
  · intro h
    ext g
    simp only [MulAut.conj_apply, MulAut.one_apply]
    have h2 : z * g = g * z := (h g).symm
    rw [h2]; group

/-- `Inn(S) ≅ S/Z(S)` is quasisimple when `S` is. -/
lemma isQuasisimple_inn {S : Type u} [Group S] [Finite S] (hS : IsQuasisimple S) :
    IsQuasisimple (MulAut.conj (G := S)).range := by
  haveI := hS.2
  let e : S ⧸ Subgroup.center S ≃* (MulAut.conj (G := S)).range :=
    (QuotientGroup.quotientMulEquivOfEq (ker_conj_eq_center S).symm).trans
      (QuotientGroup.quotientKerEquivRange (MulAut.conj (G := S)))
  haveI : IsSimpleGroup (MulAut.conj (G := S)).range := e.symm.isSimpleGroup
  have hnab := NikolovSegal.Quasisimple.isNonabSimple_center_quotient hS
  refine isQuasisimple_of_simple fun hcomm => hnab.2.2 ⟨⟨fun a b => ?_⟩⟩
  have := hcomm (e a) (e b)
  rw [← map_mul, ← map_mul] at this
  exact e.injective this

/-- Group-level robustness (needs the Clifford inequality). -/
theorem robust_top_lam (hcoll : CollisionBounded.{u}) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ C : ℝ, 0 < C ∧ ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
      Robust (⊤ : Subgroup (MulAut S)) D (1 / 2)
        (1 / (4 * C * (Nat.card (Subgroup.center S) : ℝ) *
          ((MulAut.conj (G := S)).range.index : ℝ) ^ (4 * D))) := by
  obtain ⟨D, hD, C, hC, hbd⟩ := hcoll
  refine ⟨D, hD, C, hC, fun S _ _ hS => ?_⟩
  classical
  haveI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S → S))
    (fun f g h => MulEquiv.ext (congrFun h))
  set H := (MulAut.conj (G := S)).range with hHdef
  have hH := hbd H (isQuasisimple_inn hS)
  have hCl := prodCommCollisions_le_index_mul H hD
  have hrob := robust_of_overgroup (⊤ : Subgroup (MulAut S)) (le_top (a := H)) hD
    (ε := 1 / 2) (by norm_num) (by norm_num)
  refine hrob.mono_lam ?_
  rw [prodCommCollisions_congr Subgroup.topEquiv D]
  -- cardinalities
  set n := 4 * D - 1 with hn
  have h4 : 4 * D = n + 1 := by omega
  have hHcard : Nat.card S = Nat.card (Subgroup.center S) * Nat.card H := by
    have e : S ⧸ Subgroup.center S ≃* H :=
      (QuotientGroup.quotientMulEquivOfEq (ker_conj_eq_center S).symm).trans
        (QuotientGroup.quotientKerEquivRange (MulAut.conj (G := S)))
    rw [← Nat.card_congr e.toEquiv, mul_comm]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center S)
  have hGcard : Nat.card (MulAut S) = H.index * Nat.card H := by
    rw [mul_comm]; exact (Subgroup.card_mul_index H).symm
  have hPCpos : (0 : ℝ) < prodCommCollisions (MulAut S) D := by
    have : 0 < prodCommCollisions (MulAut S) D := by
      unfold prodCommCollisions
      haveI : Finite (Fin D → MulAut S × MulAut S) := inferInstance
      haveI : Nonempty {q : (Fin D → MulAut S × MulAut S) × (Fin D → MulAut S × MulAut S) //
          commProd q.1 = commProd q.2} := ⟨⟨(fun _ => 1, fun _ => 1), rfl⟩⟩
      exact Nat.card_pos
    exact_mod_cast this
  have hh : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hz : (0 : ℝ) < Nat.card (Subgroup.center S) := by exact_mod_cast Nat.card_pos
  have he : (0 : ℝ) < H.index := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hhn : (0 : ℝ) < (Nat.card H : ℝ) ^ n := by positivity
  have hGn : (0 : ℝ) < (Nat.card (MulAut S) : ℝ) ^ n := by
    have : (0 : ℝ) < Nat.card (MulAut S) := by exact_mod_cast Nat.card_pos
    positivity
  -- PC(G) ≤ e C |G|^n
  have h1 : (prodCommCollisions (MulAut S) D : ℝ) ≤ H.index * C * (Nat.card (MulAut S) : ℝ) ^ n := by
    rw [div_le_iff₀ hGn] at hCl
    have h2 : (prodCommCollisions H D : ℝ) / (Nat.card H : ℝ) ^ n ≤ C := by
      rw [div_le_iff₀ hhn]; exact hH
    calc (prodCommCollisions (MulAut S) D : ℝ)
        ≤ H.index * ((prodCommCollisions H D : ℝ) / (Nat.card H : ℝ) ^ n) *
            (Nat.card (MulAut S) : ℝ) ^ n := hCl
      _ ≤ H.index * C * (Nat.card (MulAut S) : ℝ) ^ n := by gcongr
  have hGR : (Nat.card (MulAut S) : ℝ) = H.index * Nat.card H := by exact_mod_cast hGcard
  have hSR : (Nat.card S : ℝ) = Nat.card (Subgroup.center S) * Nat.card H := by
    exact_mod_cast hHcard
  rw [hGR, mul_pow] at h1
  rw [h4, hSR, mul_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hz' := hz
  calc 1 * ((Nat.card (Subgroup.center S) : ℝ) ^ (n + 1) * (prodCommCollisions (MulAut S) D : ℝ))
      ≤ (Nat.card (Subgroup.center S) : ℝ) ^ (n + 1) *
          (H.index * C * ((H.index : ℝ) ^ n * (Nat.card H : ℝ) ^ n)) := by
        rw [one_mul]; gcongr
    _ = (1 - 1 / 2) ^ 2 * ((Nat.card (Subgroup.center S) : ℝ) ^ n * (Nat.card H : ℝ) ^ n) *
          (4 * C * Nat.card (Subgroup.center S) * (H.index : ℝ) ^ (n + 1)) := by
        ring

/-- **The outer route** closes the Lie-type large-field case. -/
theorem lieLargeFieldCase_of_outer (hcoll : CollisionBounded.{u}) (hLS : LieQuasirandomWeak.{u})
    (hout : LieOuterPolylog) : LieLargeFieldCase.{u} := by
  obtain ⟨D, hD, C, hC, hrob⟩ := robust_top_lam hcoll
  obtain ⟨Cz, hCz⟩ := card_center_le_of_lie.{u}
  obtain ⟨Co, hCo⟩ := hout
  obtain ⟨M₀, hM₃, hM⟩ := exists_polylog_le C D Cz Co
  set B : ℕ := (10 * M₀) ^ 10 with hB
  refine ⟨1, Cz * B * B ^ (128 * B * B), D, 1 / 2, by norm_num, fun d hK S _ _ hS e hN => ?_⟩
  obtain ⟨m, hmq, hmd⟩ := hLS d S hS e
  set r := NikolovSegal.T1.untwistedRank d.1 with hr
  set q := d.fieldOrder with hq
  have hq2 : 2 ≤ q := hK
  have hZ : Nat.card (Subgroup.center S) ≤ Cz * (r + 1) := hCz d S hS e
  have hrk := rank_le_four_mul_untwistedRank d
  -- m is large
  have hmM : M₀ ≤ m := by
    by_contra hlt
    push Not at hlt
    have h1 : (q : ℝ) ^ (((r : ℝ) + 1) / 10) < 10 * M₀ := by
      refine hmd.trans_lt ?_
      have : (m : ℝ) < M₀ := by exact_mod_cast hlt
      linarith
    have h2 : (q : ℝ) ^ (r + 1) ≤ B := by
      have h3 : ((q : ℝ) ^ (((r : ℝ) + 1) / 10)) ^ 10 ≤ (10 * M₀ : ℝ) ^ 10 :=
        pow_le_pow_left₀ (by positivity) h1.le _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
      have : (((r : ℝ) + 1) / 10 * ((10 : ℕ) : ℝ)) = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast] at h3
      simpa [hB] using h3
    have h2' : q ^ (r + 1) ≤ B := by exact_mod_cast h2
    have hqB : q ≤ B := (Nat.le_self_pow (by omega) q).trans h2'
    have huB : r + 1 ≤ B := by
      have : r + 1 < 2 ^ (r + 1) := Nat.lt_two_pow_self
      exact this.le.trans ((Nat.pow_le_pow_left hq2 _).trans h2')
    have hcard : Nat.card S = Nat.card (Subgroup.center S) * Nat.card d.Group := by
      rw [← Nat.card_congr e.toEquiv, mul_comm]
      exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center S))
    have hG := card_group_le_fieldOrder_pow d
    have hexp : 8 * (d.rank + 1) ^ 2 ≤ 128 * B * B := by
      have : d.rank + 1 ≤ 4 * (r + 1) := by omega
      calc 8 * (d.rank + 1) ^ 2 ≤ 8 * (4 * (r + 1)) ^ 2 := by gcongr
        _ = 128 * ((r + 1) * (r + 1)) := by ring
        _ ≤ 128 * (B * B) := by gcongr
        _ = 128 * B * B := by ring
    have hq1 : 1 ≤ q := by omega
    have hpow : q ^ (8 * (d.rank + 1) ^ 2) ≤ B ^ (128 * B * B) :=
      (Nat.pow_le_pow_right hq1 hexp).trans (Nat.pow_le_pow_left hqB _)
    have : Nat.card S ≤ Cz * B * B ^ (128 * B * B) := by
      rw [hcard]
      calc Nat.card (Subgroup.center S) * Nat.card d.Group
          ≤ (Cz * (r + 1)) * B ^ (128 * B * B) := Nat.mul_le_mul hZ (hG.trans hpow)
        _ ≤ Cz * B * B ^ (128 * B * B) := by gcongr
    omega
  have hm3 : 3 ≤ m := hM₃.trans hmM
  refine ⟨m, hm3, hmq, ?_⟩
  have hPC := hM (r + 1) q m _ _ hq2 (Nat.succ_pos r) (by push_cast; exact hmd) hZ
    ((index_conj_range_le_quot hS.1).trans ((index_conj_range_congr e).le.trans (hCo d))) hmM
  have hz0 : (0 : ℝ) < Nat.card (Subgroup.center S) := by exact_mod_cast Nat.card_pos
  have he0 : (0 : ℝ) < ((MulAut.conj (G := S)).range.index : ℝ) := by
    haveI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S → S))
      (fun f g h => MulEquiv.ext (congrFun h))
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hP : (0 : ℝ) < 4 * C * (Nat.card (Subgroup.center S) : ℝ) *
      ((MulAut.conj (G := S)).range.index : ℝ) ^ (4 * D) := by positivity
  refine (hrob S hS).mono_lam ?_
  rw [twistLam, if_pos hm3, Real.rpow_neg (by positivity), ← one_div]
  exact one_div_le_one_div_of_le hP hPC

end NikolovSegal.KeyThm.T1

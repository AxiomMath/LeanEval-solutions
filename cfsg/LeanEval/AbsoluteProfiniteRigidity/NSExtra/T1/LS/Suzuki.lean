module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.TorusOrbit
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.CenterBound
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Torus
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Candidate
public import CFSG.StronglyEmbedded.Catalog.Suzuki

/-!
# T1-LS: weak Landazuri–Seitz for the Suzuki groups

In `Sz(q) ≤ GL₄(q)`, `q = 2^(2m+1)`, the root group `Z = {u(0,b)} ≅ (F_q, +)` is acted on by the
torus element `h(κ)` as multiplication by `κ^(-θ)`, which has order `q - 1` for a generator `κ`.
By the torus-orbit lemma every quasisimple cover `S` of `Sz(q)` (`q > 8`, so `S ≅ Sz(q)`) is
`(q-1)`-quasirandom; for `q = 8` we use the trivial bound.

## Main results

* `suzukiRoot`, `suzukiTorus_conj`: the root group `(F_q, +)` and the torus action on it.
* `lieQuasirandomWeak_suzuki`: the weak Landazuri–Seitz bound for the Suzuki groups.

## Blueprint

Node `LS-Sz` of `BLUEPRINT.md`; uses `LS/TorusOrbit.lean` and is assembled in `LS/Main.lean`.

## References

* M. Suzuki, *On a class of doubly transitive groups*, Ann. Math. 75 (1962).
* V. Landazuri, G. Seitz, J. Algebra 32 (1974).
* N. Nikolov, D. Segal, Ann. Math. 165 (2007) (arXiv 1102.3037).
-/

@[expose] public section

set_option autoImplicit false

namespace NikolovSegal.KeyThm.T1

open TauCeti TauCeti.Suzuki

universe u

variable (m : ℕ)

/-- The root group `u(0, ·)` of the Suzuki group as a homomorphism from the additive group of the
field. -/
noncomputable def suzukiRoot : Multiplicative (GaloisField 2 (2 * m + 1)) →* suzukiGroup m where
  toFun b := ⟨unipotent m 0 b.toAdd, unipotent_mem_suzukiGroup _ _⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)

/-- The root-group embedding `suzukiRoot` is non-trivial. -/
theorem suzukiRoot_ne_one : suzukiRoot m ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : Multiplicative (GaloisField 2 (2 * m + 1)) →* suzukiGroup m =>
    ((f (Multiplicative.ofAdd 1) : suzukiGroup m) : GL (Fin 4) (GaloisField 2 (2 * m + 1)))) h
  have h2 := congrArg (fun g : GL (Fin 4) (GaloisField 2 (2 * m + 1)) =>
    (g : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * m + 1))) 3 1) h1
  simp [suzukiRoot] at h2

/-- The torus conjugates the root group by `κ^(-θ)`. -/
theorem suzukiTorus_conj (κ : (GaloisField 2 (2 * m + 1))ˣ)
    (u : Multiplicative (GaloisField 2 (2 * m + 1))) :
    (⟨torus m κ, torus_mem_suzukiGroup m κ⟩ : suzukiGroup m) * suzukiRoot m u *
        (⟨torus m κ, torus_mem_suzukiGroup m κ⟩ : suzukiGroup m)⁻¹ =
      suzukiRoot m (.ofAdd (((κ ^ 2 ^ (m + 1))⁻¹ : (GaloisField 2 (2 * m + 1))ˣ) * u.toAdd)) := by
  apply Subtype.ext
  simp [suzukiRoot, div_eq_inv_mul]

open CFSG.Blueprint.Multiplier CFSG.Assembly.LowTwoRank CFSG.Models in
/-- For `m ≥ 2` (i.e. `q > 8`) a quasisimple cover of `Sz(2^(2m+1))` has trivial centre
(Schur multiplier of `Sz(q)` is trivial for `q ≠ 8`, Griess). -/
theorem card_center_suzuki_le_one (hv : (LieTypeIndex.suzuki m).Valid) (hm : 2 ≤ m)
    (S : Type u) [Group S] [Finite S] (hS : IsQuasisimple S)
    (e : S ⧸ Subgroup.center S ≃* ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩) :
    Nat.card (Subgroup.center S) ≤ 1 := by
  classical
  have e0 : ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩ ≃* ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩ :=
    MulEquiv.refl _
  have hmod : LieModel (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩) .twistedB2 0 2 (2 * m + 1) :=
    lieModel_of_namesTag (t := .twistedB2) (p := 2) (f := 2 * m + 1)
      ⟨Nat.prime_two, by omega, rfl, rfl, odd_two_mul_add_one m, by omega⟩ ⟨_, hv⟩ ⟨rfl, rfl⟩ e0
  obtain ⟨hcomm, ⟨g⟩⟩ := CFSG.Milestones.cl_lit_griess_schur_multipliers_all_models _
    .twistedB2 0 2 (2 * m + 1) hmod
  have hg : genericOrders .twistedB2 0 2 (2 * m + 1) = (1, 1) := by simp [genericOrders]
  have hex : exceptionalOrders .twistedB2 0 2 (2 * m + 1) = (1, 1) := by
    unfold exceptionalOrders
    split <;> first | rfl | (simp_all <;> omega)
  have hone : Nat.card (Multiplicative (ZMod 1)) = 1 := by
    rw [Nat.card_congr Multiplicative.toAdd]; exact Nat.card_zmod 1
  have hcard : Nat.card (generic .twistedB2 0 2 (2 * m + 1) ×
      exceptional .twistedB2 0 2 (2 * m + 1)) = 1 := by
    simp only [generic, exceptional, Nat.card_prod, hg, hex, hone]
  have hfin : Finite (generic .twistedB2 0 2 (2 * m + 1) ×
      exceptional .twistedB2 0 2 (2 * m + 1)) := by
    have : Nat.card (generic .twistedB2 0 2 (2 * m + 1) ×
      exceptional .twistedB2 0 2 (2 * m + 1)) ≠ 0 := by rw [hcard]; exact one_ne_zero
    exact Nat.finite_of_card_ne_zero this
  haveI : Group.IsPerfect S := ⟨hS.1⟩
  haveI : Group.IsPerfect (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩) := ⟨hcomm⟩
  haveI : Finite (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩) := Finite.of_equiv _ e.toEquiv
  let q : S →* ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩ :=
    (e : S ⧸ Subgroup.center S →* _).comp (QuotientGroup.mk' _)
  have hq : Function.Surjective q := e.surjective.comp (QuotientGroup.mk_surjective)
  have hker : q.ker = Subgroup.center S := by
    ext x
    simp [q, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  obtain ⟨_, h, -, -, -, -, e', -⟩ :=
    CFSG.RankThree.PerfectCover.perfect_central_kernel_quotient_of_hopf_multiplier
      q hq hker.le
  haveI : Finite (CFSG.RankThree.PerfectCover.hopfMultiplier
      (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩)) :=
    Finite.of_equiv _ (g.toEquiv.symm.trans
      (CFSG.RankThree.PerfectCover.hopfMultiplierEquivGriess _).toEquiv)
  rw [← hker, ← Nat.card_congr e'.toEquiv]
  have h1 : Nat.card (CFSG.RankThree.PerfectCover.hopfMultiplier
      (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩)) ≤ 1 := by
    rw [Nat.card_congr ((CFSG.RankThree.PerfectCover.hopfMultiplierEquivGriess _).toEquiv.symm.trans
      g.toEquiv), hcard]
  exact le_trans (Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective)) h1

/-- **Weak Landazuri–Seitz for the Suzuki groups.** -/
theorem lieQuasirandomWeak_suzuki (hv : (LieTypeIndex.suzuki m).Valid)
    (S : Type u) [Group S] [Finite S] (hS : IsQuasisimple S)
    (e : S ⧸ Subgroup.center S ≃* ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩) :
    ∃ k : ℕ, IsQuasirandom S k ∧
      (ValidLieTypeIndex.fieldOrder ⟨.suzuki m, hv⟩ : ℝ) ^
        (((NikolovSegal.T1.untwistedRank (.suzuki m) : ℝ) + 1) / 10) ≤ 10 * k := by
  classical
  have hm1 : 1 ≤ m :=
    (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  have hfo : ValidLieTypeIndex.fieldOrder ⟨.suzuki m, hv⟩ = 2 ^ (2 * m + 1) :=
    LieTypeIndex.fieldOrder_suzuki m
  have hur : NikolovSegal.T1.untwistedRank (.suzuki m) = 1 := rfl
  rw [hfo, hur]
  have hq1 : (1 : ℝ) ≤ ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow
  have hrpow : (((2 ^ (2 * m + 1) : ℕ) : ℝ)) ^ ((((1 : ℕ) : ℝ) + 1) / 10) ≤
      ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by
    calc _ ≤ (((2 ^ (2 * m + 1) : ℕ) : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ = _ := Real.rpow_one _
  by_cases hm2 : 2 ≤ m
  swap
  · obtain rfl : m = 1 := by omega
    refine ⟨1, fun n hn ρ => ?_, ?_⟩
    · obtain rfl : n = 0 := by omega
      exact MonoidHom.ext fun x => by ext i; exact i.elim0
    · refine hrpow.trans ?_
      norm_num
  -- the main case `q > 8`
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
  have hcardF : Fintype.card (GaloisField 2 (2 * m + 1)) = 2 ^ (2 * m + 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (2 * m + 1) (by omega)
  obtain ⟨κ, hκ⟩ := IsCyclic.exists_generator (α := (GaloisField 2 (2 * m + 1))ˣ)
  have hord : orderOf κ = 2 ^ (2 * m + 1) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hκ, Nat.card_eq_fintype_card, Fintype.card_units,
      hcardF]
  have hodd : Nat.Coprime (orderOf κ) 2 := by
    rw [hord]
    have h2 : 2 ∣ 2 ^ (2 * m + 1) := dvd_pow_self 2 (by omega)
    have h3 : 0 < 2 ^ (2 * m + 1) := by positivity
    obtain ⟨y, hy⟩ := h2
    rw [Nat.coprime_two_right]
    exact ⟨y - 1, by omega⟩
  have hcord : orderOf ((κ ^ 2 ^ (m + 1))⁻¹) = 2 ^ (2 * m + 1) - 1 := by
    rw [orderOf_inv, Nat.Coprime.orderOf_pow (Nat.Coprime.pow_right _ hodd), hord]
  let E0 : ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩ ≃* suzukiGroup m :=
    (CFSG.BenderSuzuki.Catalog.groupEquivSuzukiMatrixGroup hv).trans
      (CFSG.BenderSuzuki.Catalog.suzukiGroupEquiv m).symm
  let E := e.trans E0
  let φ : Multiplicative (GaloisField 2 (2 * m + 1)) →* S ⧸ Subgroup.center S :=
    (E.symm : suzukiGroup m →* _).comp (suzukiRoot m)
  let t : S ⧸ Subgroup.center S := E.symm ⟨torus m κ, torus_mem_suzukiGroup m κ⟩
  have hφ : φ ≠ 1 := by
    intro h
    apply suzukiRoot_ne_one m
    refine MonoidHom.ext fun u => ?_
    have := DFunLike.congr_fun h u
    simpa [φ] using this
  have hcop : Nat.Coprime (Nat.card (Subgroup.center S)) (ringChar (GaloisField 2 (2 * m + 1))) := by
    have h1 := card_center_suzuki_le_one m hv hm2 S hS e
    have h2 : 0 < Nat.card (Subgroup.center S) := Nat.card_pos
    rw [show Nat.card (Subgroup.center S) = 1 by omega]
    exact Nat.coprime_one_left _
  refine ⟨2 ^ (2 * m + 1) - 1, ?_, ?_⟩
  · have := isQuasirandom_of_torus_orbit_cover hS φ t ((κ ^ 2 ^ (m + 1))⁻¹) (fun u => by
      have key := congrArg E.symm (suzukiTorus_conj m κ u)
      simp only [map_mul, map_inv] at key
      exact key) hφ hcop
    rwa [hcord] at this
  · have h2 : (2 : ℕ) ≤ 2 ^ (2 * m + 1) := Nat.le_self_pow (by omega) 2
    refine hrpow.trans ?_
    have : ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ) = ((2 ^ (2 * m + 1) : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this]
    have h2' : (2 : ℝ) ≤ ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    linarith

end NikolovSegal.KeyThm.T1

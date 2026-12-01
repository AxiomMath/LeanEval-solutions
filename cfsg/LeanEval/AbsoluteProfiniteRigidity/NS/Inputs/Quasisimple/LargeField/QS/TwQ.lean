module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.CoverQ
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.TransferF
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.TwE.Main

/-!
# Node `lf-QS-twq`: `AutCover` for a central cover `Q` of the twisted carrier `TwC t K σ`

Twisted analogue of `CoverQ`: relative simple root elements `q sg a c` (`c ∈ F_a`) of the cover.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.QS

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  NikolovSegal.Quasisimple.LargeField NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.TwE
open scoped Pointwise

/-- Data of a central cover of `TwC t K σ` by relative simple-root elements. -/
structure TwQCtx (t : TwistTag) (K : Type) [Field K] [Finite K] (σ : K ≃+* K) (Q : Type)
    [Group Q] where
  ι : Q →* TwC t K σ
  surj : Function.Surjective ι
  kerEq : ι.ker = Subgroup.center Q
  perf : commutator Q = ⊤
  closed : CentrallyClosedF.{0} Q
  q : Bool → (a : Fin t.foldedTag.rank) → TwF t K σ a → Q
  q_ι : ∀ sg a c, ι (q sg a c) = twRoot t K σ sg a c
  q_add : ∀ sg a s c, q sg a (s + c) = q sg a s * q sg a c
  q_zero : ∀ sg a, q sg a 0 = 1
  Zp : ∀ z ∈ ι.ker, z ^ ringChar K = 1 → z = 1
  pat : ∀ z ∈ ι.ker, ∃ u : (a : Fin t.foldedTag.rank) → (TwF t K σ a)ˣ, z =
    (List.ofFn fun a : Fin t.foldedTag.rank => q false a (u a) * q true a (-((u a)⁻¹ : (TwF t K σ a)ˣ)) *
      q false a ((u a : TwF t K σ a) - 1) * q true a 1 * q false a (-1)).prod

variable {t : TwistTag} {K : Type} [Field K] [Finite K] {σ : K ≃+* K} {Q : Type} [Group Q] [Finite Q]

namespace TwQCtx

variable (C : TwQCtx t K σ Q)

theorem q_pow (sg : Bool) (a : Fin t.foldedTag.rank) (c : TwF t K σ a) :
    ∀ n : ℕ, C.q sg a c ^ n = C.q sg a (n • c)
  | 0 => by simp [C.q_zero]
  | n + 1 => by rw [pow_succ, q_pow sg a c n, ← C.q_add, succ_nsmul]

theorem q_pow_char (sg : Bool) (a : Fin t.foldedTag.rank) (c : TwF t K σ a) :
    C.q sg a c ^ ringChar K = 1 := by
  rw [q_pow, nsmul_eq_mul]
  have : ((ringChar K : ℕ) : TwF t K σ a) = 0 := by
    apply Subtype.ext
    simp
  rw [this, zero_mul, C.q_zero]

theorem q_neg (sg : Bool) (a : Fin t.foldedTag.rank) (c : TwF t K σ a) :
    (C.q sg a c)⁻¹ = C.q sg a (-c) := by
  rw [inv_eq_iff_mul_eq_one, ← C.q_add, add_neg_cancel, C.q_zero]

theorem q_prod (sg : Bool) (a : Fin t.foldedTag.rank) :
    ∀ {n : ℕ} (f : Fin n → TwF t K σ a), prodFin (fun i => C.q sg a (f i)) =
      C.q sg a (∑ i, f i)
  | 0, f => by simp [prodFin, C.q_zero]
  | n + 1, f => by
    have ih := q_prod sg a (fun i : Fin n => f i.succ)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, C.q_add] at ih ⊢
    rw [ih]

theorem p_unique {u v : Q} (h : C.ι u = C.ι v) (hu : u ^ ringChar K = 1) (hv : v ^ ringChar K = 1) :
    u = v := by
  have hz : u⁻¹ * v ∈ C.ι.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have hc : u⁻¹ * v ∈ Subgroup.center Q := C.kerEq ▸ hz
  have hcomm : Commute u (u⁻¹ * v) := Subgroup.mem_center_iff.1 hc u
  have hv' : v = u * (u⁻¹ * v) := by group
  have h1 : (u⁻¹ * v) ^ ringChar K = 1 := by
    have := congrArg (· ^ ringChar K) hv'
    simp only [hcomm.mul_pow, hu, hv, one_mul] at this
    exact this.symm
  have := C.Zp _ hz h1
  rw [inv_mul_eq_one] at this
  exact this

/-- Lifting torus conjugations. -/
theorem tor_lift (sg : Bool) (a : Fin t.foldedTag.rank) (lam : (TwF t K σ a)ˣ) :
    ∃ h : Q, ∀ c, h * C.q sg a c * h⁻¹ = C.q sg a (((lam : TwF t K σ a)) ^ 2 * c) := by
  obtain ⟨hbar, hhb⟩ := tw_torus (t := t) (K := K) (σ := σ) sg a lam
  obtain ⟨h, hh⟩ := C.surj hbar
  refine ⟨h, fun c => C.p_unique ?_ ?_ (C.q_pow_char _ _ _)⟩
  · rw [map_mul, map_mul, map_inv, hh, C.q_ι, C.q_ι, hhb]
  · have : (h * C.q sg a c * h⁻¹) ^ ringChar K = h * (C.q sg a c ^ ringChar K) * h⁻¹ := by
      rw [← MulAut.conj_apply, ← map_pow]
      simp [MulAut.conj_apply, mul_assoc]
    rw [this, C.q_pow_char]; group

/-- Descent of an automorphism of `Q` to `TwC`. -/
@[expose] def bar (β : MulAut Q) : MulAut (TwC t K σ) :=
  let e1 := QuotientGroup.quotientKerEquivOfSurjective C.ι C.surj
  e1.symm.trans ((QuotientGroup.congr C.ι.ker C.ι.ker β
    (by rw [C.kerEq]; exact QCtx.map_center_aut β)).trans e1)

theorem bar_spec (β : MulAut Q) (x : Q) : C.bar β (C.ι x) = C.ι (β x) := by
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective C.ι C.surj).symm (C.ι x) =
      (QuotientGroup.mk x : Q ⧸ C.ι.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  simp only [bar, MulEquiv.trans_apply, h1]
  rw [show (QuotientGroup.mk x : Q ⧸ C.ι.ker) = QuotientGroup.mk' _ x from rfl,
    QuotientGroup.congr_mk']
  rfl

/-- Automorphisms acting on the root elements by `q sg a c ↦ q sg a (μ * φ c)`. -/
@[expose] def cls : Set (MulAut Q) :=
  {γ | ∀ (sg : Bool) (a : Fin t.foldedTag.rank), ∃ μ : TwF t K σ a, μ ≠ 0 ∧
    ∃ φ : TwF t K σ a ≃+* TwF t K σ a, ∀ c, γ (C.q sg a c) = C.q sg a (μ * φ c)}

theorem aut_form {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (p ^ f) ^ t.order)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) (β : MulAut Q) :
    ∃ g : Q, ∃ γ ∈ C.cls, β = MulAut.conj g * γ := by
  obtain ⟨gb, γb, hγb, hbeta⟩ := tw_stdForm t K σ hp hf hK hσ (C.bar β)
  have hkc : C.ι.ker ≤ Subgroup.center Q := C.kerEq.le
  obtain ⟨γ, hγ⟩ := lift_autF C.closed C.perf C.ι C.surj hkc γb
  obtain ⟨g, hg⟩ := C.surj gb
  have hβ' : ∀ x, C.ι ((MulAut.conj g * γ) x) = C.ι (β x) := by
    intro x
    calc C.ι ((MulAut.conj g * γ) x)
        = (MulAut.conj gb * γb) (C.ι x) := by
          simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, hg, hγ]
      _ = C.bar β (C.ι x) := by rw [hbeta]
      _ = C.ι (β x) := C.bar_spec β x
  refine ⟨g, γ, ?_, ?_⟩
  · intro sg a
    obtain ⟨μ, hμ, φ, hφ⟩ := tw_act γb hγb sg a
    refine ⟨μ, hμ, φ, fun c => C.p_unique ?_ ?_ (C.q_pow_char _ _ _)⟩
    · rw [hγ, C.q_ι, C.q_ι, hφ]
    · rw [← map_pow, C.q_pow_char, map_one]
  · have hf : (β : Q →* Q) = ((MulAut.conj g * γ : MulAut Q) : Q →* Q) := by
      apply central_dev_eq C.perf
      intro x
      have : C.ι ((((MulAut.conj g * γ : MulAut Q) : Q →* Q) x)⁻¹ * (β : Q →* Q) x) = 1 := by
        simp only [map_mul, map_inv]
        change (C.ι ((MulAut.conj g * γ) x))⁻¹ * C.ι (β x) = 1
        rw [hβ', inv_mul_cancel]
      rw [← C.kerEq]
      exact this
    exact MulEquiv.ext fun x => congrArg (fun f : Q →* Q => f x) hf

theorem block_sg (sg : Bool) (a : Fin t.foldedTag.rank)
    (hK : 2 * (2 + 1) < Nat.card (TwF t K σ a)) :
    StdCover (Set.range (C.q sg a)) C.cls (2 + 2) := by
  intro γ hγ
  have hact := fun l : Fin (2 + 2) => hγ l sg a
  choose μ hμ φ hφ using hact
  obtain ⟨lam, hne, hsur⟩ := sur_a (M := 2 + 2) (c := 2) (by omega) hK φ μ hμ
    (fun _ => 2) (fun _ => ⟨by norm_num, le_rfl⟩)
  choose h hh using fun l => C.tor_lift sg a (Units.mk0 (lam l) (hne l))
  refine ⟨h, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨s, hs⟩ := hsur y
  refine ⟨fun l => C.q sg a (s l), fun _ => Set.mem_univ _, ?_⟩
  have key : ∀ l, twComm (MulAut.conj (h l) * γ l) (C.q sg a (s l)) =
      C.q sg a (μ l * (lam l) ^ 2 * φ l (s l) - s l) := by
    intro l
    unfold twComm
    rw [MulAut.mul_apply, hφ, MulAut.conj_apply, hh, C.q_neg, ← C.q_add]
    congr 1
    simp only [Units.val_mk0]
    ring
  simp only [key]
  rw [C.q_prod]
  congr 1

end TwQCtx

theorem tw_stdCover_Q (t : TwistTag) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K),
      (∀ a, 2 * (2 + 1) < Nat.card (TwF t K σ a)) → ∀ (Q : Type) [Group Q] [Finite Q]
      (C : TwQCtx t K σ Q), StdCover (Set.univ : Set Q) C.cls (N * (2 + 2)) := by
  obtain ⟨N0, hN0⟩ := tw_decomp t
  refine ⟨N0 + 5 * t.foldedTag.rank, fun K _ _ σ hF Q _ _ C => ?_⟩
  obtain ⟨a, sg, g, hg⟩ := hN0 K σ
  choose gt hgt using fun j => C.surj (g j)
  have hGblk := fun j : Fin N0 =>
    (C.block_sg (sg j) (a j) (hF _)).conj (gt j)
  have hSG := StdCover.prod (𝒜 := C.cls) (N := N0) (L := 2 + 2)
    (fun j => MulAut.conj (gt j) '' Set.range (C.q (sg j) (a j))) hGblk
  have hH : ∀ b : Fin t.foldedTag.rank, StdCover
      (Set.range (C.q false b) * Set.range (C.q true b) * Set.range (C.q false b) *
        Set.range (C.q true b) * Set.range (C.q false b)) C.cls (2 + 2 + (2 + 2) + (2 + 2) + (2 + 2) + (2 + 2)) :=
    fun b => stdCover_mul (stdCover_mul (stdCover_mul (stdCover_mul (C.block_sg false b (hF b))
      (C.block_sg true b (hF b))) (C.block_sg false b (hF b))) (C.block_sg true b (hF b)))
      (C.block_sg false b (hF b))
  have hST := StdCover.prod (𝒜 := C.cls) (N := t.foldedTag.rank)
    (L := 2 + 2 + (2 + 2) + (2 + 2) + (2 + 2) + (2 + 2))
    (fun b => Set.range (C.q false b) * Set.range (C.q true b) * Set.range (C.q false b) *
        Set.range (C.q true b) * Set.range (C.q false b)) hH
  have hall := stdCover_mul hSG hST
  have hlen : N0 * (2 + 2) + t.foldedTag.rank * (2 + 2 + (2 + 2) + (2 + 2) + (2 + 2) + (2 + 2)) =
      (N0 + 5 * t.foldedTag.rank) * (2 + 2) := by ring
  rw [hlen] at hall
  refine StdCover.mono_set hall ?_
  intro x _
  obtain ⟨c, hc⟩ := hg (C.ι x)
  set y : Q := prodFin fun j : Fin N0 => gt j * C.q (sg j) (a j) (c j) * (gt j)⁻¹ with hy
  have hιy : C.ι y = C.ι x := by
    rw [hy, map_prodFin, hc]
    unfold twPat
    simp only [map_mul, map_inv, hgt, C.q_ι]
  have hz : y⁻¹ * x ∈ C.ι.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hιy, inv_mul_cancel]
  obtain ⟨u, hu⟩ := C.pat _ hz
  have hmemG : ∀ j, gt j * C.q (sg j) (a j) (c j) * (gt j)⁻¹ ∈
      MulAut.conj (gt j) '' Set.range (C.q (sg j) (a j)) :=
    fun j => ⟨_, ⟨c j, rfl⟩, by simp [MulAut.conj_apply]⟩
  have hmemT : ∀ b : Fin t.foldedTag.rank, C.q false b (u b) * C.q true b (-((u b)⁻¹ : (TwF t K σ b)ˣ)) *
      C.q false b ((u b : TwF t K σ b) - 1) * C.q true b 1 * C.q false b (-1) ∈
      Set.range (C.q false b) * Set.range (C.q true b) * Set.range (C.q false b) *
        Set.range (C.q true b) * Set.range (C.q false b) :=
    fun b => Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩)
      ⟨_, rfl⟩) ⟨_, rfl⟩) ⟨_, rfl⟩
  exact ⟨y, ⟨fun j => gt j * C.q (sg j) (a j) (c j) * (gt j)⁻¹, hmemG, rfl⟩, y⁻¹ * x,
    ⟨fun b => C.q false b (u b) * C.q true b (-((u b)⁻¹ : (TwF t K σ b)ˣ)) *
      C.q false b ((u b : TwF t K σ b) - 1) * C.q true b 1 * C.q false b (-1), hmemT, hu⟩, by group⟩

/-- `AutCover` of a central cover of the twisted carrier. -/
theorem tw_autCover_Q (t : TwistTag) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K) {p f : ℕ}, p.Prime → 1 ≤ f →
      Nat.card K = (p ^ f) ^ t.order → (∀ c, σ c = c ^ (p ^ f)) →
      (∀ a, 2 * (2 + 1) < Nat.card (TwF t K σ a)) → ∀ (Q : Type) [Group Q] [Finite Q]
      (C : TwQCtx t K σ Q), AutCover Q (N * (2 + 2)) := by
  obtain ⟨N, hN⟩ := tw_stdCover_Q t
  exact ⟨N, fun K _ _ σ p f hp hf hK hσ hF Q _ _ C =>
    autCover_of_stdCover (fun β => C.aut_form hp hf hK hσ β) (hN K σ hF Q C)⟩

end NikolovSegal.Quasisimple.LargeField.QS

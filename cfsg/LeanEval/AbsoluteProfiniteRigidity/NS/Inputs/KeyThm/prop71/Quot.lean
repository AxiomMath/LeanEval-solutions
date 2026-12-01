module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Eval
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.KLine2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The `G`-module `M = N / Z` and the commutator pairing -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

/-- The hypotheses of the soluble case: `Z < N` normal, `Z` maximal normal in `N` and central in
`G`, `1 ≠ [N,N] ≤ Z`. -/
class SolCtx (N Z : Subgroup G) : Prop where
  normal_left : N.Normal
  normal_right : Z.Normal
  lt : Z < N
  comm_le : ⁅N, N⁆ ≤ Z
  center_le : Z ≤ Subgroup.center G
  max : ∀ Y : Subgroup G, Y.Normal → Y < N → Y ≤ Z
  ne_bot : ⁅N, N⁆ ≠ ⊥

attribute [instance low] SolCtx.normal_left SolCtx.normal_right

section Defs

variable (N Z : Subgroup G) [SolCtx N Z]

theorem SolCtx.comm_center (N Z : Subgroup G) [SolCtx N Z] : ⁅N, N⁆ ≤ Subgroup.center G :=
  (SolCtx.comm_le (N := N) (Z := Z)).trans (SolCtx.center_le N (Z := Z))

/-- `N / Z`, written additively. -/
@[expose] def MQ : Type u := Additive (↥N ⧸ Z.subgroupOf N)

noncomputable instance : AddGroup (MQ N Z) :=
  inferInstanceAs (AddGroup (Additive (↥N ⧸ Z.subgroupOf N)))

/-- The quotient map `N → N/Z`. -/
@[expose] def qMQ (n : N) : MQ N Z := Additive.ofMul (QuotientGroup.mk n)

theorem qMQ_mul (a b : N) : qMQ N Z (a * b) = qMQ N Z a + qMQ N Z b := rfl

theorem qMQ_surj : Function.Surjective (qMQ N Z) := by
  intro x
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
  exact ⟨n, hn⟩

theorem qMQ_eq_iff (a b : N) : qMQ N Z a = qMQ N Z b ↔ (a⁻¹ * b : N).1 ∈ Z := by
  constructor
  · intro h
    have h' : (QuotientGroup.mk a : ↥N ⧸ Z.subgroupOf N) = QuotientGroup.mk b :=
      congrArg Additive.toMul h
    have h2 : a⁻¹ * b ∈ Z.subgroupOf N := QuotientGroup.eq.mp h'
    exact h2
  · intro h
    have h' : (QuotientGroup.mk a : ↥N ⧸ Z.subgroupOf N) = QuotientGroup.mk b :=
      QuotientGroup.eq.mpr (show a⁻¹ * b ∈ Z.subgroupOf N from h)
    exact congrArg Additive.ofMul h'

end Defs

section Conj

variable (N : Subgroup G) [N.Normal]

/-- Conjugation by `g` as an endomorphism of `N`. -/
@[expose] def conjN (g : G) : ↥N →* ↥N := (MulAut.conjNormal g : MulAut ↥N).toMonoidHom

theorem conjN_val (g : G) (n : N) : ((conjN N g n : N) : G) = g * n * g⁻¹ := by
  simp [conjN, MulAut.conjNormal_apply]

theorem conjN_mem (Z : Subgroup G) [Z.Normal] (g : G) :
    Z.subgroupOf N ≤ (Z.subgroupOf N).comap (conjN N g) := by
  intro n hn
  rw [Subgroup.mem_subgroupOf] at hn
  rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, conjN_val]
  have := (inferInstance : Z.Normal).conj_mem _ hn g
  exact this

end Conj

section Action

variable (N Z : Subgroup G) [SolCtx N Z]

/-- The action of `g` on `N/Z`. -/
@[expose] def rhoMQ (g : G) : MQ N Z →+ MQ N Z :=
  MonoidHom.toAdditive (QuotientGroup.map (Z.subgroupOf N) (Z.subgroupOf N) (conjN N g)
    (conjN_mem N Z g))

theorem rhoMQ_q (g : G) (n : N) : rhoMQ N Z g (qMQ N Z n) = qMQ N Z (conjN N g n) := rfl

theorem rhoMQ_one (a : MQ N Z) : rhoMQ N Z 1 a = a := by
  obtain ⟨n, rfl⟩ := qMQ_surj N Z a
  rw [rhoMQ_q]
  congr 1
  apply Subtype.ext
  simp [conjN_val]

theorem rhoMQ_mul (g h : G) (a : MQ N Z) : rhoMQ N Z (g * h) a = rhoMQ N Z g (rhoMQ N Z h a) := by
  obtain ⟨n, rfl⟩ := qMQ_surj N Z a
  rw [rhoMQ_q, rhoMQ_q, rhoMQ_q]
  congr 1
  apply Subtype.ext
  simp [conjN_val, mul_assoc]

/-- The action of `G` on `N / Z`. -/
@[expose] def rhoHom : G →* AddMonoid.End (MQ N Z) where
  toFun g := rhoMQ N Z g
  map_one' := AddMonoidHom.ext (rhoMQ_one N Z)
  map_mul' g h := AddMonoidHom.ext (rhoMQ_mul N Z g h)

theorem mq_add_comm (x y : MQ N Z) : x + y = y + x := by
  obtain ⟨a, rfl⟩ := qMQ_surj N Z x
  obtain ⟨b, rfl⟩ := qMQ_surj N Z y
  rw [← qMQ_mul, ← qMQ_mul, qMQ_eq_iff]
  have : ((a * b)⁻¹ * (b * a) : N).1 = pcomm b a := by
    simp [pcomm, mul_assoc]
  rw [this]
  exact SolCtx.comm_le (N := N) (Z := Z) (pcomm_mem_commutator N b.2 a.2)

end Action

/-- `N/Z` is abelian. -/
noncomputable instance MQ.instAddCommGroup (N Z : Subgroup G) [SolCtx N Z] :
    AddCommGroup (MQ N Z) :=
  { (inferInstance : AddGroup (MQ N Z)) with add_comm := mq_add_comm N Z }

/-- The action of `G` on `N/Z`. -/
noncomputable instance MQ.instDistribMulAction (N Z : Subgroup G) [SolCtx N Z] :
    DistribMulAction G (MQ N Z) :=
  DistribMulAction.compHom (MQ N Z) (rhoHom N Z)

theorem MQ.smul_def (N Z : Subgroup G) [SolCtx N Z] (g : G) (x : MQ N Z) :
    g • x = rhoMQ N Z g x := rfl

theorem MQ.smul_q (N Z : Subgroup G) [SolCtx N Z] (g : G) (n : N) :
    g • qMQ N Z n = qMQ N Z (conjN N g n) := rfl

section Pairing

variable (N Z : Subgroup G) [SolCtx N Z]

/-- `[N,N]`, written additively (`Z` only serves to find the instance). -/
@[expose] def NC (N Z : Subgroup G) : Type u := Additive ↥⁅N, N⁆

noncomputable instance : AddGroup (NC N Z) := inferInstanceAs (AddGroup (Additive ↥⁅N, N⁆))

theorem nc_add_comm (x y : NC N Z) : x + y = y + x := by
  have h := Subgroup.mem_center_iff.mp
    (SolCtx.comm_center N Z (Additive.toMul y).2) (Additive.toMul x).1
  exact Additive.toMul.injective (Subtype.ext h)

noncomputable instance NC.instAddCommGroup : AddCommGroup (NC N Z) :=
  { (inferInstance : AddGroup (NC N Z)) with add_comm := nc_add_comm N Z }

end Pairing

section Pairing2

variable (N Z : Subgroup G) [SolCtx N Z]

/-- The commutator pairing on `N`, with values in `[N,N]` (additively). -/
@[expose] def commN (a b : N) : NC N Z :=
  Additive.ofMul ⟨pcomm a b, pcomm_mem_commutator N a.2 b.2⟩

theorem commN_val (a b : N) : ((Additive.toMul (commN N Z a b) : ↥⁅N, N⁆) : G) = pcomm a b := rfl

theorem commN_mul_left (a a' b : N) :
    commN N Z (a * a') b = commN N Z a b + commN N Z a' b := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact pcomm_mul_left_N N (SolCtx.comm_center N Z) a.2 a'.2 b.2

theorem commN_mul_right (a b b' : N) :
    commN N Z a (b * b') = commN N Z a b + commN N Z a b' := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact pcomm_mul_right_N N (SolCtx.comm_center N Z) a.2 b.2 b'.2

theorem commN_congr_left {a a' : N} (h : qMQ N Z a = qMQ N Z a') (b : N) :
    commN N Z a b = commN N Z a' b := by
  have hz := (qMQ_eq_iff N Z a a').mp h
  have : (a' : G) = a * (a⁻¹ * a' : N).1 := by simp
  apply Additive.toMul.injective
  apply Subtype.ext
  show pcomm (a : G) b = pcomm (a' : G) b
  rw [this]
  exact (pcomm_eq_left N (SolCtx.comm_center N Z) a.2 b.2 (SolCtx.center_le N hz)).symm

theorem commN_congr_right (a : N) {b b' : N} (h : qMQ N Z b = qMQ N Z b') :
    commN N Z a b = commN N Z a b' := by
  have hz := (qMQ_eq_iff N Z b b').mp h
  have : (b' : G) = b * (b⁻¹ * b' : N).1 := by simp
  apply Additive.toMul.injective
  apply Subtype.ext
  show pcomm (a : G) b = pcomm (a : G) b'
  rw [this]
  exact (pcomm_eq_right N (SolCtx.comm_center N Z) a.2 b.2 (SolCtx.center_le N hz)).symm

end Pairing2

section Omega

variable (N Z : Subgroup G) [SolCtx N Z]

/-- A set-theoretic section of `N → N/Z`. -/
@[expose] noncomputable def repMQ (x : MQ N Z) : N := Function.surjInv (qMQ_surj N Z) x

theorem qMQ_rep (x : MQ N Z) : qMQ N Z (repMQ N Z x) = x := Function.surjInv_eq (qMQ_surj N Z) x

/-- The commutator pairing `N/Z × N/Z → [N,N]`. -/
@[expose] noncomputable def omegaF (x y : MQ N Z) : NC N Z := commN N Z (repMQ N Z x) (repMQ N Z y)

theorem omegaF_q (a b : N) : omegaF N Z (qMQ N Z a) (qMQ N Z b) = commN N Z a b := by
  unfold omegaF
  rw [commN_congr_left N Z (qMQ_rep N Z (qMQ N Z a)), commN_congr_right N Z _ (qMQ_rep N Z (qMQ N Z b))]

theorem omegaF_add_left (x x' y : MQ N Z) :
    omegaF N Z (x + x') y = omegaF N Z x y + omegaF N Z x' y := by
  obtain ⟨a, rfl⟩ := qMQ_surj N Z x
  obtain ⟨a', rfl⟩ := qMQ_surj N Z x'
  obtain ⟨b, rfl⟩ := qMQ_surj N Z y
  rw [← qMQ_mul, omegaF_q, omegaF_q, omegaF_q, commN_mul_left]

theorem omegaF_add_right (x y y' : MQ N Z) :
    omegaF N Z x (y + y') = omegaF N Z x y + omegaF N Z x y' := by
  obtain ⟨a, rfl⟩ := qMQ_surj N Z x
  obtain ⟨b, rfl⟩ := qMQ_surj N Z y
  obtain ⟨b', rfl⟩ := qMQ_surj N Z y'
  rw [← qMQ_mul, omegaF_q, omegaF_q, omegaF_q, commN_mul_right]

/-- The commutator pairing as an additive bimap. -/
@[expose] noncomputable def omegaMQ : MQ N Z →+ MQ N Z →+ NC N Z :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => omegaF N Z x y) (omegaF_add_right N Z x))
    (fun x x' => AddMonoidHom.ext fun y => omegaF_add_left N Z x x' y)

theorem omegaMQ_q (a b : N) : omegaMQ N Z (qMQ N Z a) (qMQ N Z b) = commN N Z a b :=
  omegaF_q N Z a b

theorem omegaMQ_inv (g : G) (x y : MQ N Z) : omegaMQ N Z (g • x) (g • y) = omegaMQ N Z x y := by
  obtain ⟨a, rfl⟩ := qMQ_surj N Z x
  obtain ⟨b, rfl⟩ := qMQ_surj N Z y
  rw [MQ.smul_q, MQ.smul_q, omegaMQ_q, omegaMQ_q]
  apply Additive.toMul.injective
  apply Subtype.ext
  show pcomm (conjN N g a : G) (conjN N g b : G) = pcomm (a : G) b
  rw [conjN_val, conjN_val]
  have := pcomm_pconj (a : G) (b : G) g⁻¹
  simp only [pconj, inv_inv] at this
  rw [this]
  have hc := pconj_pcomm N (SolCtx.comm_center N Z) a.2 b.2 g⁻¹
  simpa [pconj] using hc

theorem omegaMQ_alt (x : MQ N Z) : omegaMQ N Z x x = 0 := by
  obtain ⟨a, rfl⟩ := qMQ_surj N Z x
  rw [omegaMQ_q]
  apply Additive.toMul.injective
  apply Subtype.ext
  show pcomm (a : G) a = 1
  simp [pcomm]

end Omega

section Simple

variable (N Z : Subgroup G) [SolCtx N Z]

theorem qMQ_one : qMQ N Z 1 = 0 := rfl

theorem qMQ_inv (a : N) : qMQ N Z a⁻¹ = - qMQ N Z a := rfl

theorem qMQ_eq_zero_iff (a : N) : qMQ N Z a = 0 ↔ a.1 ∈ Z := by
  rw [← qMQ_one N Z, qMQ_eq_iff]
  simp

/-- `N/Z` is a simple `G`-module (this is the maximality of `Z`). -/
theorem mq_gsimple : GSimple G (MQ N Z) := by
  intro S hS
  let Y : Subgroup G :=
    { carrier := {g | ∃ h : g ∈ N, qMQ N Z ⟨g, h⟩ ∈ S}
      one_mem' := ⟨N.one_mem, by
        have : qMQ N Z ⟨1, N.one_mem⟩ = 0 := rfl
        rw [this]; exact S.zero_mem⟩
      mul_mem' := by
        rintro g g' ⟨hg, hgS⟩ ⟨hg', hg'S⟩
        refine ⟨N.mul_mem hg hg', ?_⟩
        have : qMQ N Z ⟨g * g', N.mul_mem hg hg'⟩ = qMQ N Z ⟨g, hg⟩ + qMQ N Z ⟨g', hg'⟩ := rfl
        rw [this]; exact S.add_mem hgS hg'S
      inv_mem' := by
        rintro g ⟨hg, hgS⟩
        refine ⟨N.inv_mem hg, ?_⟩
        have : qMQ N Z ⟨g⁻¹, N.inv_mem hg⟩ = - qMQ N Z ⟨g, hg⟩ := rfl
        rw [this]; exact S.neg_mem hgS }
  have hYnorm : Y.Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨hnN, hnS⟩ := hn
    have hN' : g * n * g⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem n hnN g
    refine ⟨hN', ?_⟩
    have : qMQ N Z ⟨g * n * g⁻¹, hN'⟩ = g • qMQ N Z ⟨n, hnN⟩ := by
      rw [MQ.smul_q]
      congr 1
    rw [this]
    exact hS g _ hnS
  have hYN : Y ≤ N := fun g hg => hg.1
  by_cases hlt : Y < N
  · left
    have hYZ : Y ≤ Z := SolCtx.max Y hYnorm hlt
    apply (AddSubgroup.eq_bot_iff_forall S).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := qMQ_surj N Z x
    have : (a : G) ∈ Y := ⟨a.2, hx⟩
    exact (qMQ_eq_zero_iff N Z a).mpr (hYZ this)
  · right
    have hYeq : Y = N := by
      by_contra h
      exact hlt (lt_of_le_of_ne hYN h)
    exact eq_top_iff.mpr (fun x _ => by
      obtain ⟨a, rfl⟩ := qMQ_surj N Z x
      have : (a : G) ∈ Y := by rw [hYeq]; exact a.2
      obtain ⟨h, hS'⟩ := this
      exact hS')

theorem mq_nontrivial : Nontrivial (MQ N Z) := by
  obtain ⟨n, hnN, hnZ⟩ := SetLike.exists_of_lt (SolCtx.lt (N := N) (Z := Z))
  refine ⟨⟨qMQ N Z ⟨n, hnN⟩, 0, ?_⟩⟩
  intro h
  exact hnZ ((qMQ_eq_zero_iff N Z ⟨n, hnN⟩).mp h)

theorem mq_finite [Finite G] : Finite (MQ N Z) :=
  Finite.of_surjective (qMQ N Z) (qMQ_surj N Z)

end Simple

section Span

variable (N Z : Subgroup G) [SolCtx N Z]

theorem omega_span :
    AddSubgroup.closure (Set.range fun q : MQ N Z × MQ N Z => omegaMQ N Z q.1 q.2) = ⊤ := by
  set T := AddSubgroup.closure (Set.range fun q : MQ N Z × MQ N Z => omegaMQ N Z q.1 q.2) with hT
  let Tsub : Subgroup G :=
    { carrier := {g | ∃ hg : g ∈ ⁅N, N⁆, (Additive.ofMul (⟨g, hg⟩ : ↥⁅N, N⁆) : NC N Z) ∈ T}
      one_mem' := ⟨Subgroup.one_mem _, by
        have : (Additive.ofMul (⟨1, Subgroup.one_mem _⟩ : ↥⁅N, N⁆) : NC N Z) = 0 := rfl
        rw [this]; exact T.zero_mem⟩
      mul_mem' := by
        rintro g g' ⟨hg, hgT⟩ ⟨hg', hg'T⟩
        refine ⟨Subgroup.mul_mem _ hg hg', ?_⟩
        have : (Additive.ofMul (⟨g * g', Subgroup.mul_mem _ hg hg'⟩ : ↥⁅N, N⁆) : NC N Z) =
            Additive.ofMul ⟨g, hg⟩ + Additive.ofMul ⟨g', hg'⟩ := rfl
        rw [this]; exact T.add_mem hgT hg'T
      inv_mem' := by
        rintro g ⟨hg, hgT⟩
        refine ⟨Subgroup.inv_mem _ hg, ?_⟩
        have : (Additive.ofMul (⟨g⁻¹, Subgroup.inv_mem _ hg⟩ : ↥⁅N, N⁆) : NC N Z) =
            - Additive.ofMul ⟨g, hg⟩ := rfl
        rw [this]; exact T.neg_mem hgT }
  have hle : ⁅N, N⁆ ≤ Tsub := by
    rw [Subgroup.commutator_def]
    refine Subgroup.closure_le Tsub |>.mpr ?_
    rintro _ ⟨g₁, hg₁, g₂, hg₂, rfl⟩
    have hm : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ ⁅N, N⁆ := Subgroup.commutator_mem_commutator hg₁ hg₂
    refine ⟨hm, ?_⟩
    have hmem : omegaMQ N Z (qMQ N Z ⟨g₁⁻¹, N.inv_mem hg₁⟩) (qMQ N Z ⟨g₂⁻¹, N.inv_mem hg₂⟩) ∈ T :=
      AddSubgroup.subset_closure ⟨(_, _), rfl⟩
    rw [omegaMQ_q] at hmem
    have heq : (Additive.ofMul (⟨g₁ * g₂ * g₁⁻¹ * g₂⁻¹, hm⟩ : ↥⁅N, N⁆) : NC N Z) =
        commN N Z ⟨g₁⁻¹, N.inv_mem hg₁⟩ ⟨g₂⁻¹, N.inv_mem hg₂⟩ := by
      apply Additive.toMul.injective
      apply Subtype.ext
      show g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = pcomm (g₁⁻¹) (g₂⁻¹)
      simp only [pcomm]
      group
    rw [← heq] at hmem
    exact hmem
  rw [eq_top_iff]
  intro c _
  obtain ⟨hg, hT'⟩ := hle (Additive.toMul c).2
  exact hT'

end Span

section Package

variable (N Z : Subgroup G) [SolCtx N Z]

theorem omega_ne : ∃ a b : MQ N Z, omegaMQ N Z a b ≠ 0 := by
  by_contra h
  push Not at h
  apply SolCtx.ne_bot (N := N) (Z := Z)
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro g₁ h₁ g₂ h₂
  have h0 := h (qMQ N Z ⟨g₁, h₁⟩) (qMQ N Z ⟨g₂, h₂⟩)
  rw [omegaMQ_q] at h0
  have h1 : pcomm g₁ g₂ = 1 := by
    have := congrArg (fun c => ((Additive.toMul c : ↥⁅N, N⁆) : G)) h0
    exact this
  have hcomm : g₁ * g₂ = g₂ * g₁ := by
    simp only [pcomm] at h1
    calc g₁ * g₂ = g₂ * g₁ * (g₁⁻¹ * g₂⁻¹ * g₁ * g₂) := by group
      _ = g₂ * g₁ := by rw [h1, mul_one]
  rw [Subgroup.mem_bot, commutatorElement_def, hcomm]
  group

theorem exponent_NC {p : ℕ} (hp : ∀ x : MQ N Z, p • x = 0) (c : NC N Z) : p • c = 0 := by
  let S : AddSubgroup (NC N Z) :=
    { carrier := {c | p • c = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        have ha' : p • a = 0 := ha
        have hb' : p • b = 0 := hb
        show p • (a + b) = 0
        rw [smul_add, ha', hb', add_zero]
      neg_mem' := fun {a} ha => by
        have ha' : p • a = 0 := ha
        show p • (-a) = 0
        rw [smul_neg, ha', neg_zero] }
  have hle : AddSubgroup.closure (Set.range fun q : MQ N Z × MQ N Z => omegaMQ N Z q.1 q.2) ≤ S := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    show p • omegaMQ N Z a b = 0
    have h1 : omegaMQ N Z (p • a) = p • omegaMQ N Z a := map_nsmul (omegaMQ N Z) p a
    have h2 := DFunLike.congr_fun h1 b
    rw [hp a] at h2
    simp only [map_zero, AddMonoidHom.zero_apply] at h2
    simpa using h2.symm
  have : c ∈ S := hle (by rw [omega_span]; trivial)
  exact this


theorem exists_kline_group [Finite G] :
    ∃ p : ℕ, p.Prime ∧ (∀ x : MQ N Z, p • x = 0) ∧
      Nonempty (KLine' p G (MQ N Z) (NC N Z) (omegaMQ N Z)) := by
  haveI : Finite (MQ N Z) := mq_finite N Z
  haveI : Nontrivial (MQ N Z) := mq_nontrivial N Z
  obtain ⟨p, hp, hpM⟩ := exists_prime_exp (mq_gsimple N Z)
  haveI := Fact.mk hp
  exact ⟨p, hp, hpM, exists_kline' hpM (exponent_NC N Z hpM) (mq_gsimple N Z) (omegaMQ N Z)
    (omegaMQ_inv N Z) (omegaMQ_alt N Z) (omega_span N Z) (omega_ne N Z)⟩

end Package

end NikolovSegal.KeyThm.Prop71

module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Forms
public import Mathlib.Algebra.Algebra.ZMod

/-! # The field `k` of self-adjoint `G`-endomorphisms, and the `k`-line target -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u v w

section KField

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
  [Module (ZMod p) M] [DistribMulAction G M] [Finite M] [Nontrivial M]

/-- The self-adjoint `G`-endomorphisms of `M` with respect to `θ`. -/
@[expose] def selfAdj (hs : GSimple G M) (θ : LinearMap.BilinForm (ZMod p) M) :
    Subring (GEnd G M) where
  carrier := {f | ∀ a b, θ ((f : AddMonoid.End M) a) b = θ a ((f : AddMonoid.End M) b)}
  mul_mem' := by
    intro f g hf hg a b
    have : ((f * g : GEnd G M) : AddMonoid.End M) a = (f : AddMonoid.End M) ((g : AddMonoid.End M) a) :=
      rfl
    have h2 : ((f * g : GEnd G M) : AddMonoid.End M) b = (g : AddMonoid.End M) ((f : AddMonoid.End M) b) := by
      have := congrArg (fun x : GEnd G M => (x : AddMonoid.End M) b) (hs.mul_comm_GEnd f g)
      exact this
    rw [this, hf, hg, h2]
  one_mem' := fun a b => rfl
  add_mem' := by
    intro f g hf hg a b
    show θ ((f : AddMonoid.End M) a + (g : AddMonoid.End M) a) b =
      θ a ((f : AddMonoid.End M) b + (g : AddMonoid.End M) b)
    rw [map_add, LinearMap.add_apply, hf, hg, map_add]
  zero_mem' := fun a b => by
    show θ 0 b = θ a 0
    simp
  neg_mem' := by
    intro f hf a b
    show θ (-(f : AddMonoid.End M) a) b = θ a (-(f : AddMonoid.End M) b)
    rw [map_neg, LinearMap.neg_apply, hf, map_neg]

theorem GSimple.finite_GEnd (hs : GSimple G M) : Finite (GEnd G M) := by
  refine Finite.of_injective (fun f : GEnd G M => ((f : AddMonoid.End M) : M → M)) ?_
  intro f g h
  exact Subtype.ext (AddMonoidHom.ext fun a => congrFun h a)

set_option warn.classDefReducibility false in
/-- `selfAdj` is a (finite) field. -/
@[expose] noncomputable def kField (hs : GSimple G M) (θ : LinearMap.BilinForm (ZMod p) M) :
    Field (selfAdj hs θ) := by
  classical
  haveI := hs.isDomain
  haveI : Finite (selfAdj hs θ) := by
    haveI := hs.finite_GEnd
    infer_instance
  letI : Fintype (selfAdj hs θ) := Fintype.ofFinite _
  letI : CommRing (selfAdj hs θ) :=
    { (inferInstance : Ring (selfAdj hs θ)) with
      mul_comm := fun a b => Subtype.ext (hs.mul_comm_GEnd _ _) }
  haveI : IsDomain (selfAdj hs θ) := inferInstance
  exact Fintype.fieldOfDomain _

/-- The field `k` of self-adjoint `G`-endomorphisms (a type synonym, to keep instances apart). -/
@[expose] def KT (hs : GSimple G M) (θ : LinearMap.BilinForm (ZMod p) M) : Type v :=
  ↥(selfAdj hs θ)

@[expose] noncomputable instance KT.instField (hs : GSimple G M) (θ : LinearMap.BilinForm (ZMod p) M) :
    Field (KT hs θ) := kField hs θ

instance KT.instFinite (hs : GSimple G M) (θ : LinearMap.BilinForm (ZMod p) M) :
    Finite (KT hs θ) := by
  haveI := hs.finite_GEnd
  unfold KT
  infer_instance

/-- The action of `t ∈ k` on `M`. -/
@[expose] def KT.act {hs : GSimple G M} {θ : LinearMap.BilinForm (ZMod p) M} (t : KT hs θ) :
    M →+ M :=
  ((t : ↥(selfAdj hs θ)).1.1 : AddMonoid.End M)

theorem KT.act_zero {hs : GSimple G M} {θ : LinearMap.BilinForm (ZMod p) M} (a : M) :
    (0 : KT hs θ).act a = 0 := rfl
theorem KT.act_one {hs : GSimple G M} {θ : LinearMap.BilinForm (ZMod p) M} (a : M) :
    (1 : KT hs θ).act a = a := rfl
theorem KT.act_add {hs : GSimple G M} {θ : LinearMap.BilinForm (ZMod p) M} (s t : KT hs θ)
    (a : M) : (s + t).act a = s.act a + t.act a := rfl
theorem KT.act_mul {hs : GSimple G M} {θ : LinearMap.BilinForm (ZMod p) M} (s t : KT hs θ)
    (a : M) : (s * t).act a = s.act (t.act a) := rfl
theorem KT.act_comm {hs : GSimple G M} {θ : LinearMap.BilinForm (ZMod p) M} (s : KT hs θ)
    (g : G) (a : M) : s.act (g • a) = g • s.act a := mem_GEnd_iff.mp (s : ↥(selfAdj hs θ)).1.2 g a
theorem KT.act_sa {hs : GSimple G M} {θ : LinearMap.BilinForm (ZMod p) M} (s : KT hs θ)
    (a b : M) : θ (s.act a) b = θ a (s.act b) := (s : ↥(selfAdj hs θ)).2 a b

theorem KT.ext {hs : GSimple G M} {θ : LinearMap.BilinForm (ZMod p) M} {s t : KT hs θ}
    (h : ∀ a, s.act a = t.act a) : s = t :=
  Subtype.ext (Subtype.ext (AddMonoidHom.ext h))

theorem KT.act_natCast {hs : GSimple G M} {θ : LinearMap.BilinForm (ZMod p) M} (n : ℕ) (a : M) :
    (n : KT hs θ).act a = n • a := by
  induction n with
  | zero => simp [KT.act_zero]
  | succ n ih => rw [Nat.cast_succ, KT.act_add, ih, KT.act_one, succ_nsmul]

theorem KT.charP (hs : GSimple G M) (θ : LinearMap.BilinForm (ZMod p) M) :
    CharP (KT hs θ) p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr ?_
  refine KT.ext fun a => ?_
  rw [KT.act_natCast, KT.act_zero, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

end KField


/-- Output of the construction of the `k`-line. -/
structure KLine (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] (M : Type v) [AddCommGroup M]
    [Module (ZMod p) M] [DistribMulAction G M] (C : Type w) [AddCommGroup C] [Module (ZMod p) C]
    (ω : M →ₗ[ZMod p] M →ₗ[ZMod p] C) where
  k : Type v
  [field : Field k]
  [fintype : Fintype k]
  [charP : CharP k p]
  act : k → (M →+ M)
  act_zero : ∀ a, act 0 a = 0
  act_one : ∀ a, act 1 a = a
  act_add : ∀ s t a, act (s + t) a = act s a + act t a
  act_mul : ∀ s t a, act (s * t) a = act s (act t a)
  act_comm : ∀ s (g : G) a, act s (g • a) = g • act s a
  Θ : M →+ M →+ k
  γ : k →+ C
  Θ_left : ∀ s a b, Θ (act s a) b = s * Θ a b
  Θ_right : ∀ s a b, Θ a (act s b) = s * Θ a b
  γ_Θ : ∀ a b, γ (Θ a b) = ω a b
  γ_surj : Function.Surjective γ
  Θ_ne : ∃ a b, Θ a b ≠ 0

attribute [instance] KLine.field KLine.fintype KLine.charP



theorem exists_kline {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    [Module (ZMod p) M] [DistribMulAction G M] [Finite M] [Nontrivial M]
    {C : Type w} [AddCommGroup C] [Module (ZMod p) C]
    (hs : GSimple G M) (ω : M →ₗ[ZMod p] M →ₗ[ZMod p] C)
    (hinv : ∀ (g : G) (a b : M), ω (g • a) (g • b) = ω a b) (halt : ∀ a, ω a a = 0)
    (hspan : AddSubgroup.closure (Set.range fun q : M × M => ω q.1 q.2) = ⊤)
    (hne : ∃ a b, ω a b ≠ 0) : Nonempty (KLine p G M C ω) := by
  classical
  haveI : FiniteDimensional (ZMod p) M := Module.Finite.of_finite
  obtain ⟨a₀, b₀, h₀⟩ := hne
  obtain ⟨l₀, hl₀⟩ : ∃ φ : Module.Dual (ZMod p) C, φ (ω a₀ b₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact h₀ ((Module.forall_dual_apply_eq_zero_iff (ZMod p) _).mp h)
  let θ : LinearMap.BilinForm (ZMod p) M := ω.compr₂ l₀
  have hθ : ∀ a b, θ a b = l₀ (ω a b) := fun a b => rfl
  have hθinv : ∀ (g : G) (a b : M), θ (g • a) (g • b) = θ a b := by
    intro g a b; rw [hθ, hθ, hinv]
  have hθalt : ∀ a, θ a a = 0 := by
    intro a; rw [hθ, halt, map_zero]
  have hnd : θ.Nondegenerate := nondeg_of_simple hs θ hθinv hθalt ⟨a₀, b₀, by rw [hθ]; exact hl₀⟩
  haveI hcharP : CharP (KT hs θ) p := KT.charP hs θ
  letI algT : Algebra (ZMod p) (KT hs θ) := ZMod.algebra (KT hs θ) p
  haveI : FiniteDimensional (ZMod p) (KT hs θ) := Module.Finite.of_finite
  have hT := traceForm_nondegenerate (ZMod p) (KT hs θ)
  let DT := (Algebra.traceForm (ZMod p) (KT hs θ)).toDual hT
  let phiF : M → M → (KT hs θ →+ ZMod p) := fun a b =>
    { toFun := fun t => θ (t.act a) b
      map_zero' := by simp [KT.act_zero]
      map_add' := fun s t => by simp [KT.act_add, map_add] }
  let phi : M → M → Module.Dual (ZMod p) (KT hs θ) := fun a b => (phiF a b).toZModLinearMap p
  let Θf : M → M → KT hs θ := fun a b => DT.symm (phi a b)
  have hΘ : ∀ a b t, Algebra.trace (ZMod p) (KT hs θ) (Θf a b * t) = θ (t.act a) b := by
    intro a b t
    have h1 : DT (Θf a b) = phi a b := DT.apply_symm_apply (phi a b)
    have h2 := congrArg (fun φ => φ t) h1
    simpa [DT, LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply, phi, phiF] using h2
  -- `Θf a b` is characterised by its traces
  have hΘext : ∀ x y : KT hs θ, (∀ t, Algebra.trace (ZMod p) (KT hs θ) (x * t) =
      Algebra.trace (ZMod p) (KT hs θ) (y * t)) → x = y := by
    intro x y h
    have : (Algebra.traceForm (ZMod p) (KT hs θ)) (x - y) = 0 := by
      ext t
      simp [Algebra.traceForm_apply, sub_mul, h t]
    exact sub_eq_zero.mp (hT.1 _ (fun t => by simpa using LinearMap.congr_fun this t))
  have hΘadd₁ : ∀ a a' b, Θf (a + a') b = Θf a b + Θf a' b := by
    intro a a' b
    apply hΘext
    intro t
    rw [add_mul, map_add, hΘ, hΘ, hΘ]
    simp
  have hΘadd₂ : ∀ a b b', Θf a (b + b') = Θf a b + Θf a b' := by
    intro a b b'
    apply hΘext
    intro t
    rw [add_mul, map_add, hΘ, hΘ, hΘ]
    simp
  let Θ : M →+ M →+ KT hs θ :=
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => Θf a b) (hΘadd₂ a))
      (fun a a' => AddMonoidHom.ext fun b => hΘadd₁ a a' b)
  have hΘapp : ∀ a b, Θ a b = Θf a b := fun a b => rfl
  have hΘleft : ∀ (s : KT hs θ) a b, Θ (s.act a) b = s * Θ a b := by
    intro s a b
    rw [hΘapp, hΘapp]
    apply hΘext
    intro t
    rw [hΘ, show s * Θf a b * t = Θf a b * (t * s) by ring, hΘ, KT.act_mul]
  have hΘright : ∀ (s : KT hs θ) a b, Θ a (s.act b) = s * Θ a b := by
    intro s a b
    rw [hΘapp, hΘapp]
    apply hΘext
    intro t
    rw [hΘ, show s * Θf a b * t = Θf a b * (s * t) by ring, hΘ, KT.act_mul, ← KT.act_sa s (t.act a) b]
  have hΘne : Θ a₀ b₀ ≠ 0 := by
    intro h
    have h1 := hΘ a₀ b₀ 1
    rw [hΘapp] at h
    rw [h, zero_mul, map_zero, KT.act_one] at h1
    exact hl₀ (by rw [← hθ]; exact h1.symm)
  have hW : ∀ a b a' b', Θ a b = Θ a' b' → ω a b = ω a' b' := by
    intro a b a' b' h
    have hz : ω a b - ω a' b' = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff (ZMod p)]
      intro lam
      obtain ⟨t, htG, htB, htSA⟩ := exists_selfadj θ (ω.compr₂ lam) hnd hθinv hθalt
        (by intro g a b; simp [hinv]) (by intro a; simp [halt])
      let f : GEnd G M := ⟨t.toAddMonoidHom, mem_GEnd_iff.mpr htG⟩
      let τ : KT hs θ := (⟨f, htSA⟩ : ↥(selfAdj hs θ))
      have hτ : ∀ x, τ.act x = t x := fun x => rfl
      have e1 : lam (ω a b) = θ (τ.act a) b := by rw [hτ, htB]; rfl
      have e2 : lam (ω a' b') = θ (τ.act a') b' := by rw [hτ, htB]; rfl
      rw [map_sub, e1, e2, ← hΘ a b τ, ← hΘ a' b' τ, ← hΘapp, ← hΘapp, h, sub_self]
    exact sub_eq_zero.mp hz
  let γ : KT hs θ →+ C := AddMonoidHom.mk' (fun κ => ω ((κ / Θ a₀ b₀).act a₀) b₀) (by
    intro x y
    rw [add_div, KT.act_add, map_add, LinearMap.add_apply])
  have hγΘ : ∀ a b, γ (Θ a b) = ω a b := by
    intro a b
    exact hW _ _ _ _ (by rw [hΘleft, div_mul_cancel₀ _ hΘne])
  have hrange : γ.range = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨Θ a b, hγΘ a b⟩
  exact ⟨{ k := KT hs θ
           field := inferInstance
           fintype := Fintype.ofFinite _
           charP := hcharP
           act := fun s => s.act
           act_zero := fun a => KT.act_zero a
           act_one := fun a => KT.act_one a
           act_add := fun s t a => KT.act_add s t a
           act_mul := fun s t a => KT.act_mul s t a
           act_comm := fun s g a => KT.act_comm s g a
           Θ := Θ
           γ := γ
           Θ_left := hΘleft
           Θ_right := hΘright
           γ_Θ := hγΘ
           γ_surj := fun c => by
             have : c ∈ γ.range := by rw [hrange]; trivial
             exact this
           Θ_ne := ⟨a₀, b₀, hΘne⟩ }⟩

end NikolovSegal.KeyThm.Prop71

module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.FieldLine

/-! # `exists_kline` for modules given only as groups of exponent `p` -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u v w

/-- Output of the construction of the `k`-line, for an additive bilinear pairing. -/
structure KLine' (p : ℕ) (G : Type u) [Group G] (M : Type v) [AddCommGroup M]
    [DistribMulAction G M] (C : Type w) [AddCommGroup C] (ω : M →+ M →+ C) where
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

attribute [instance] KLine'.field KLine'.fintype KLine'.charP

theorem zmod_smul_eq {p : ℕ} [Fact p.Prime] {X : Type*} [AddCommGroup X] [Module (ZMod p) X]
    (c : ZMod p) (x : X) : c • x = c.val • x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  exact Nat.cast_smul_eq_nsmul (ZMod p) c.val x

theorem exists_kline' {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] [Finite M] [Nontrivial M] (hpM : ∀ x : M, p • x = 0)
    {C : Type w} [AddCommGroup C] (hpC : ∀ c : C, p • c = 0)
    (hs : GSimple G M) (ω : M →+ M →+ C)
    (hinv : ∀ (g : G) (a b : M), ω (g • a) (g • b) = ω a b) (halt : ∀ a, ω a a = 0)
    (hspan : AddSubgroup.closure (Set.range fun q : M × M => ω q.1 q.2) = ⊤)
    (hne : ∃ a b, ω a b ≠ 0) : Nonempty (KLine' p G M C ω) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : Module (ZMod p) M := AddCommMonoid.zmodModule hpM
  haveI : Module (ZMod p) C := AddCommMonoid.zmodModule hpC
  let ωl : M →ₗ[ZMod p] M →ₗ[ZMod p] C :=
    LinearMap.mk₂ (ZMod p) (fun (a : M) (b : M) => (ω a b : C))
      (fun a a' b => by simp)
      (fun c a b => by
        show ω (c • a) b = c • ω a b
        calc ω (c • a) b = ω (c.val • a) b := by rw [zmod_smul_eq c a]
          _ = c.val • ω a b := by rw [map_nsmul]; rfl
          _ = c • ω a b := (zmod_smul_eq c (ω a b)).symm)
      (fun a b b' => by simp)
      (fun c a b => by
        show ω a (c • b) = c • ω a b
        calc ω a (c • b) = ω a (c.val • b) := by rw [zmod_smul_eq c b]
          _ = c.val • ω a b := by rw [map_nsmul]
          _ = c • ω a b := (zmod_smul_eq c (ω a b)).symm)
  have hωl : ∀ a b, ωl a b = ω a b := fun a b => rfl
  haveI : Finite M := inferInstance
  obtain ⟨K⟩ := exists_kline hs ωl (fun g a b => by rw [hωl, hωl]; exact hinv g a b)
    (fun a => by rw [hωl]; exact halt a) hspan (by simpa [hωl] using hne)
  exact ⟨{ k := K.k
           field := K.field
           fintype := K.fintype
           charP := K.charP
           act := K.act
           act_zero := K.act_zero
           act_one := K.act_one
           act_add := K.act_add
           act_mul := K.act_mul
           act_comm := K.act_comm
           Θ := K.Θ
           γ := K.γ
           Θ_left := K.Θ_left
           Θ_right := K.Θ_right
           γ_Θ := fun a b => by rw [K.γ_Θ]; rfl
           γ_surj := K.γ_surj
           Θ_ne := K.Θ_ne }⟩

theorem exists_prime_exp {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] [Finite M] [Nontrivial M] (hs : GSimple G M) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : M, p • x = 0 := by
  have hcard : Nat.card M ≠ 1 := by
    intro h
    exact (not_subsingleton M) (Finite.card_le_one_iff_subsingleton.mp h.le)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hcard
  haveI := Fact.mk hp
  refine ⟨p, hp, ?_⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hpd
  let S : AddSubgroup M :=
    { carrier := {y | p • y = 0}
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
  have hS : ∀ (g : G) (a : M), a ∈ S → g • a ∈ S := by
    intro g a ha
    have ha' : p • a = 0 := ha
    show p • (g • a) = 0
    have := map_nsmul (DistribSMul.toAddMonoidHom M g) p a
    simp only [DistribSMul.toAddMonoidHom_apply] at this
    rw [← this, ha', smul_zero]
  rcases hs S hS with h | h
  · exfalso
    have hxS : x ∈ S := by
      show p • x = 0
      rw [← hx]; exact addOrderOf_nsmul_eq_zero x
    rw [h] at hxS
    have : x = 0 := by simpa using hxS
    rw [this, addOrderOf_zero] at hx
    exact hp.ne_one hx.symm
  · intro y
    have : y ∈ S := by rw [h]; trivial
    exact this

end NikolovSegal.KeyThm.Prop71

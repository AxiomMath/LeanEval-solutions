module

public import LeanEval.FiveTransitive.AbelCore
public import LeanEval.FiveTransitive.AbelCount
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.AbelPair

open MulAction Multiplicative

/-- Data: an abelian subgroup `ψ (V × Zc)` of `G` and elements `n c` acting on it by "shears". -/
structure Data (G : Type) [Group G] (V Zc : Type) [AddCommGroup V] [AddCommGroup Zc] where
  ψ : Multiplicative (V × Zc) →* G
  n : V → G
  B : V → V → Zc
  conj : ∀ c d u, n c * ψ (ofAdd (d, u)) * (n c)⁻¹ = ψ (ofAdd (d, u + B c d))

namespace Data

variable {G : Type} [Group G] {V Zc : Type} [AddCommGroup V] [AddCommGroup Zc] (D : Data G V Zc)
  {Ω : Type} [MulAction G Ω]

/-- The shear `(d, u) ↦ (d, u + B c d)`. -/
@[expose] def shear (c : V) : Multiplicative (V × Zc) ≃ Multiplicative (V × Zc) where
  toFun a := ofAdd ((toAdd a).1, (toAdd a).2 + D.B c (toAdd a).1)
  invFun a := ofAdd ((toAdd a).1, (toAdd a).2 - D.B c (toAdd a).1)
  left_inv a := by simp
  right_inv a := by simp

theorem conj_shear (c : V) (a : Multiplicative (V × Zc)) :
    D.n c * D.ψ a * (D.n c)⁻¹ = D.ψ (D.shear c a) :=
  D.conj c (toAdd a).1 (toAdd a).2

/-- The `G`-stabiliser pulled back to `V × Zc`. -/
@[expose] def S (y : Ω) : Subgroup (Multiplicative (V × Zc)) := (stabilizer G y).comap D.ψ

/-- The stabiliser (inside `V × Zc`) of the point `(n c)⁻¹ • y`. -/
@[expose] def T (c : V) (y : Ω) : Subgroup (Multiplicative (V × Zc)) :=
  (stabilizer G ((D.n c)⁻¹ • y)).comap D.ψ

theorem mem_T {c : V} {y : Ω} {a : Multiplicative (V × Zc)} :
    a ∈ D.T c y ↔ D.shear c a ∈ D.S y := by
  simp only [T, S, Subgroup.mem_comap, mem_stabilizer_iff]
  rw [← D.conj_shear]
  constructor
  · intro h
    rw [mul_smul, mul_smul, h, smul_inv_smul]
  · intro h
    rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at h
    exact h

theorem card_T (c : V) (y : Ω) : Nat.card (D.T c y) = Nat.card (D.S y) :=
  Nat.card_congr (Equiv.subtypeEquiv (D.shear c) (fun a => D.mem_T))

theorem ofAdd_mul_ofAdd' (x y : V × Zc) :
    (ofAdd x : Multiplicative (V × Zc)) * ofAdd y = ofAdd (x + y) := (ofAdd_add x y).symm

theorem ofAdd_inv' (x : V × Zc) : (ofAdd x : Multiplicative (V × Zc))⁻¹ = ofAdd (-x) :=
  (ofAdd_neg x).symm

/-- The `Zc`-part of the stabiliser. -/
@[expose] def Z0 (y : Ω) : AddSubgroup Zc where
  carrier := {u | (ofAdd ((0 : V), u) : Multiplicative (V × Zc)) ∈ D.S y}
  zero_mem' := by
    show (ofAdd ((0 : V), (0 : Zc)) : Multiplicative (V × Zc)) ∈ D.S y
    exact (D.S y).one_mem
  add_mem' := fun {a b} ha hb => by
    have := (D.S y).mul_mem ha hb
    rw [ofAdd_mul_ofAdd'] at this
    simpa [Prod.mk_add_mk] using this
  neg_mem' := fun {a} ha => by
    have := (D.S y).inv_mem ha
    rw [ofAdd_inv'] at this
    simpa [Prod.neg_mk] using this

theorem mem_Z0 {y : Ω} {u : Zc} :
    u ∈ D.Z0 y ↔ (ofAdd ((0 : V), u) : Multiplicative (V × Zc)) ∈ D.S y := Iff.rfl

/-- The `V`-part of the stabiliser. -/
@[expose] def W (y : Ω) : AddSubgroup V where
  carrier := {d | ∃ u, (ofAdd (d, u) : Multiplicative (V × Zc)) ∈ D.S y}
  zero_mem' := ⟨0, (D.S y).one_mem⟩
  add_mem' := fun {a b} ha hb => by
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    refine ⟨u + v, ?_⟩
    have := (D.S y).mul_mem hu hv
    rw [ofAdd_mul_ofAdd'] at this
    simpa [Prod.mk_add_mk] using this
  neg_mem' := fun {a} ha => by
    obtain ⟨u, hu⟩ := ha
    refine ⟨-u, ?_⟩
    have := (D.S y).inv_mem hu
    rw [ofAdd_inv'] at this
    simpa [Prod.neg_mk] using this

theorem mem_W {y : Ω} {d : V} :
    d ∈ D.W y ↔ ∃ u, (ofAdd (d, u) : Multiplicative (V × Zc)) ∈ D.S y := Iff.rfl

theorem card_S_le (y : Ω) [Finite V] [Finite Zc] :
    Nat.card (D.S y) ≤ Nat.card (D.W y) * Nat.card (D.Z0 y) := by
  classical
  let π : D.S y →* Multiplicative V :=
    { toFun := fun s => ofAdd (toAdd s.1).1
      map_one' := by simp
      map_mul' := fun a b => by simp }
  have h := Subgroup.card_ker_mul_card_range π
  have h1 : Nat.card π.range ≤ Nat.card (D.W y) := by
    refine Nat.card_le_card_of_injective (fun x => ⟨toAdd x.1, ?_⟩) ?_
    · obtain ⟨x, hx⟩ := x
      obtain ⟨s, rfl⟩ := hx
      exact ⟨(toAdd s.1).2, s.2⟩
    · intro x x' hxx
      exact Subtype.ext (congrArg Subtype.val hxx |> fun h => toAdd.injective (by simpa using h))
  have h0 : ∀ t : π.ker, (toAdd t.1.1).1 = 0 := fun t => by
    have := (MonoidHom.mem_ker.1 t.2)
    exact congrArg toAdd this
  have h2 : Nat.card π.ker ≤ Nat.card (D.Z0 y) := by
    refine Nat.card_le_card_of_injective (fun s => ⟨(toAdd s.1.1).2, ?_⟩) ?_
    · obtain ⟨⟨s, hs⟩, hk⟩ := s
      have h0' : (toAdd s).1 = 0 := h0 ⟨⟨s, hs⟩, hk⟩
      rw [mem_Z0]
      have : s = ofAdd ((0 : V), (toAdd s).2) := by
        apply toAdd.injective
        exact Prod.ext h0' rfl
      rw [← this]; exact hs
    · intro s s' hss
      have h2 : (toAdd s.1.1).2 = (toAdd s'.1.1).2 := congrArg Subtype.val hss
      apply Subtype.ext; apply Subtype.ext
      apply toAdd.injective
      exact Prod.ext (by rw [h0 s, h0 s']) h2
  calc Nat.card (D.S y) = Nat.card π.ker * Nat.card π.range := h.symm
    _ ≤ Nat.card (D.Z0 y) * Nat.card (D.W y) := Nat.mul_le_mul h2 h1
    _ = _ := mul_comm _ _

theorem eq_imp_agree (y : Ω) {c c' : V} (hT : D.T c y = D.T c' y) (f : Zc →+ ZMod 2)
    (hf : ∀ u ∈ D.Z0 y, f u = 0) {d : V} (hd : d ∈ D.W y) : f (D.B c d) = f (D.B c' d) := by
  obtain ⟨u, hu⟩ := hd
  have h1 : (ofAdd (d, u - D.B c d) : Multiplicative (V × Zc)) ∈ D.T c y := by
    rw [D.mem_T]
    have : D.shear c (ofAdd (d, u - D.B c d)) = ofAdd (d, u) := by simp [shear]
    rw [this]; exact hu
  rw [hT, D.mem_T] at h1
  have h2 : D.B c' d - D.B c d ∈ D.Z0 y := by
    have := (D.S y).mul_mem h1 ((D.S y).inv_mem hu)
    rw [ofAdd_inv', shear] at this
    simp only [Equiv.coe_fn_mk, toAdd_ofAdd, ofAdd_mul_ofAdd'] at this
    rw [mem_Z0]
    convert this using 2
    refine Prod.ext (by simp) ?_
    simp; abel
  have h3 := hf _ h2
  rw [map_sub] at h3
  exact (sub_eq_zero.1 h3).symm

end Data

theorem exists_functional {Zc : Type} [AddCommGroup Zc] [Module (ZMod 2) Zc] (Z0 : AddSubgroup Zc)
    (h : Z0 ≠ ⊤) : ∃ f : Zc →+ ZMod 2, f ≠ 0 ∧ ∀ c ∈ Z0, f c = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlt : AddSubgroup.toZModSubmodule 2 Z0 < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply h
    exact (AddSubgroup.toZModSubmodule 2).injective
      (htop.trans (AddSubgroup.toZModSubmodule 2).map_top.symm)
  obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  refine ⟨f.toAddMonoidHom, ?_, fun c hc => ?_⟩
  · intro h0
    apply hf0
    ext c
    exact DFunLike.congr_fun h0 c
  · exact hfk hc

namespace Data

variable {G : Type} [Group G] {V Zc : Type} [AddCommGroup V] [AddCommGroup Zc] (D : Data G V Zc)
  {Ω : Type} [MulAction G Ω]

/-- **Abelian pairing orbit bound.** -/
theorem orbit_bound [Module (ZMod 2) V] [Module (ZMod 2) Zc] [Finite V] [Finite Zc] [Nontrivial Zc]
    [Finite Ω]
    (hZ : ∀ u : Zc, u ≠ 0 → D.ψ (ofAdd ((0 : V), u)) ≠ 1)
    (hsurj : ∀ f : Zc →+ ZMod 2, f ≠ 0 → ∀ g : V →+ ZMod 2, ∃ c, ∀ d, f (D.B c d) = g d)
    (hfaith : ∀ g : G, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, 2 * Nat.card V ≤ (orbit G y).ncard := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- a point not fixed by a nontrivial element of `Zc`
  obtain ⟨u0, hu0⟩ := exists_ne (0 : Zc)
  have hne1 : D.ψ (ofAdd ((0 : V), u0)) ≠ 1 := hZ u0 hu0
  obtain ⟨y, hy⟩ : ∃ y : Ω, D.ψ (ofAdd ((0 : V), u0)) • y ≠ y := by
    by_contra hcon
    push Not at hcon
    exact hne1 (hfaith _ hcon)
  refine ⟨y, ?_⟩
  have hZ0 : D.Z0 y ≠ ⊤ := by
    intro htop
    have : u0 ∈ D.Z0 y := by rw [htop]; trivial
    exact hy (mem_stabilizer_iff.1 this)
  obtain ⟨f, hf0, hfk⟩ := exists_functional (D.Z0 y) hZ0
  -- the subspace `W`
  let Wsub : Submodule (ZMod 2) V := AddSubgroup.toZModSubmodule 2 (D.W y)
  have hcardR := AbelCore.card_le_restrictions Wsub
  let R := Set.range (Wsub.subtype.dualMap)
  have hex : ∀ r : R, ∃ g : Module.Dual (ZMod 2) V, Wsub.subtype.dualMap g = r.1 := fun r => r.2
  choose gg hgg using hex
  have hpick : ∀ r : R, ∃ c : V, ∀ d, f (D.B c d) = (gg r : V →+ ZMod 2) d := fun r =>
    hsurj f hf0 _
  choose cc hcc using hpick
  letI : MulAction (Multiplicative (V × Zc)) Ω := MulAction.compHom Ω D.ψ
  haveI : Finite (Multiplicative (V × Zc)) := inferInstanceAs (Finite (V × Zc))
  let p : R → Ω := fun r => (D.n (cc r))⁻¹ • y
  have hstab : ∀ r : R, stabilizer (Multiplicative (V × Zc)) (p r) = D.T (cc r) y := fun r => rfl
  have hinj : Function.Injective fun r : R => stabilizer (Multiplicative (V × Zc)) (p r) := by
    intro r r' h
    simp only [hstab] at h
    apply Subtype.ext
    refine LinearMap.ext fun w => ?_
    have hw : (w : V) ∈ D.W y := w.2
    have hag := D.eq_imp_agree y h f hfk hw
    have e1 : r.1 w = gg r (w : V) := by rw [← hgg r]; rfl
    have e2 : r'.1 w = gg r' (w : V) := by rw [← hgg r']; rfl
    exact e1.trans ((hcc r (w : V)).symm.trans (hag.trans ((hcc r' (w : V)).trans e2.symm)))
  haveI : Finite R := by
    haveI : Finite (Module.Dual (ZMod 2) Wsub) := Finite.of_injective
      (fun f : Module.Dual (ZMod 2) Wsub => (f : Wsub → ZMod 2)) DFunLike.coe_injective
    exact Subtype.finite
  have hs : ∀ r : R, Nat.card (stabilizer (Multiplicative (V × Zc)) (p r)) = Nat.card (D.S y) := by
    intro r
    rw [hstab]; exact D.card_T _ _
  have hcount := AbelCount.card_union_orbits (A := Multiplicative (V × Zc)) p hinj _ hs
  have hsub : (⋃ r : R, orbit (Multiplicative (V × Zc)) (p r)) ⊆ orbit G y := by
    intro z hz
    obtain ⟨r, a, rfl⟩ := Set.mem_iUnion.1 hz
    exact ⟨D.ψ a * (D.n (cc r))⁻¹, by simp [p, mul_smul]; rfl⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  -- arithmetic
  have hA : Nat.card (Multiplicative (V × Zc)) = Nat.card V * Nat.card Zc := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (V × Zc) ≃ V × Zc), Nat.card_prod]
  have hSle := D.card_S_le y
  have hSdvd : Nat.card (D.S y) ∣ Nat.card (Multiplicative (V × Zc)) := Subgroup.card_subgroup_dvd_card _
  have hSpos : 0 < Nat.card (D.S y) := Nat.card_pos
  obtain ⟨m, hm⟩ := hSdvd
  have hdiv : Nat.card (Multiplicative (V × Zc)) / Nat.card (D.S y) = m := by
    rw [hm]; exact Nat.mul_div_cancel_left m hSpos
  rw [hdiv] at hcount
  have hZ0dvd : Nat.card (D.Z0 y) ∣ Nat.card Zc := AddSubgroup.card_addSubgroup_dvd_card _
  have hZ0lt : Nat.card (D.Z0 y) < Nat.card Zc := by
    refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hZ0dvd) fun heq => hZ0 ?_
    exact AddSubgroup.eq_top_of_card_eq _ heq
  have hZ02 : 2 * Nat.card (D.Z0 y) ≤ Nat.card Zc := by
    obtain ⟨k, hk⟩ := hZ0dvd
    have hk2 : 2 ≤ k := by
      by_contra hk1
      push Not at hk1
      interval_cases k
      · simp at hk; exact absurd hk Nat.card_pos.ne'
      · omega
    rw [hk]; nlinarith
  have hZ0pos : 0 < Nat.card (D.Z0 y) := Nat.card_pos
  have hW : Nat.card (D.W y) ≤ Nat.card R := by
    have : Nat.card Wsub = Nat.card (D.W y) := rfl
    rw [← this]; exact hcardR
  have key : 2 * Nat.card V ≤ Nat.card R * m := by
    have h1 : Nat.card V * Nat.card Zc ≤ Nat.card (D.W y) * Nat.card (D.Z0 y) * m := by
      calc Nat.card V * Nat.card Zc = Nat.card (Multiplicative (V × Zc)) := hA.symm
        _ = Nat.card (D.S y) * m := hm
        _ ≤ Nat.card (D.W y) * Nat.card (D.Z0 y) * m := Nat.mul_le_mul_right _ hSle
    have h2 : 2 * Nat.card V * Nat.card (D.Z0 y) ≤ Nat.card V * Nat.card Zc := by
      calc 2 * Nat.card V * Nat.card (D.Z0 y) = Nat.card V * (2 * Nat.card (D.Z0 y)) := by ring
        _ ≤ Nat.card V * Nat.card Zc := Nat.mul_le_mul_left _ hZ02
    have h3 : 2 * Nat.card V * Nat.card (D.Z0 y) ≤ (Nat.card (D.W y) * m) * Nat.card (D.Z0 y) := by
      calc _ ≤ _ := h2
        _ ≤ _ := h1
        _ = _ := by ring
    have h4 := Nat.le_of_mul_le_mul_right h3 hZ0pos
    calc 2 * Nat.card V ≤ Nat.card (D.W y) * m := h4
      _ ≤ Nat.card R * m := Nat.mul_le_mul_right _ hW
  exact key.trans (hcount.trans hle)

end Data

end CFSG.Applications.LeanEval.FiveTransitive.AbelPair

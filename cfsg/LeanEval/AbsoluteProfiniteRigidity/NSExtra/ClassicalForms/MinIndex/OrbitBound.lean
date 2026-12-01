module

public import Mathlib

/-!
# A lower bound for faithful permutation degrees (Landazuri–Seitz, permutation form)

Node M0. Let a finite group `G` act faithfully on a finite set `Ω`, let `Z ≤ G` be a nontrivial
abelian subgroup of prime exponent `p`, and let `L ≤ N_G(Z)`. Then `L` permutes the characters
`λ : Z → ℤ/p` by `(g • λ)(z) = λ(g⁻¹ z g)`. If every nontrivial character has at least `n`
`L`-conjugates, then `|Ω| ≥ n + 1`.

Proof. Decompose `Ω` into `Z`-orbits `O` with stabilisers `Z_O` (well defined, `Z` abelian). Then
`|Ω| = ∑_O |Z : Z_O|`, and `|Z : Z_O|` is the number of characters `λ` with `Z_O ≤ ker λ`
(`Z/Z_O` is elementary abelian, so it has `|Z : Z_O|` characters to `ℤ/p`). Hence `|Ω|` is at least
the number of characters `λ` vanishing on some `Z_O`. This set `Λ` contains `0`, it is
`L`-stable (`L` permutes the `Z`-orbits since it normalises `Z`, and `Z_{gO} = g Z_O g⁻¹`), and it
contains a nonzero `λ` because `⋂_O Z_O` is the kernel of `Z` on `Ω`, trivial by faithfulness,
so some `Z_O ≠ Z`. Thus `|Λ| ≥ 1 + n`.

(For `G = PSL_n(q)`, `Z` the unipotent radical `𝔽_q^{n-1}` of a maximal parabolic, `L ≥ SL_{n-1}(q)`:
`n = q^{n-1} - 1`, so every faithful permutation degree is `≥ q^{n-1}`.)
-/

@[expose] public section

namespace RandomGeneration

/-- Characters `A → ℤ/p` of a finite abelian group of exponent `p` trivial on a subgroup `H` are
as many as the index of `H`. -/
theorem card_hom_zmod_vanishing {A : Type*} [Group A] [Finite A] (p : ℕ) [Fact p.Prime]
    (hc : ∀ a b : A, a * b = b * a) (hA : ∀ a : A, a ^ p = 1) (H : Subgroup A) :
    Nat.card {χ : A →* Multiplicative (ZMod p) // ∀ h ∈ H, χ h = 1} = H.index := by
  classical
  letI : CommGroup A := { ‹Group A› with mul_comm := hc }
  haveI : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (fun x => by
    rw [← ofMul_toMul x, ← ofMul_pow, hA]; rfl)
  let W : Submodule (ZMod p) (Additive A) :=
    AddSubgroup.toZModSubmodule p (Subgroup.toAddSubgroup H)
  let φ : (A →* Multiplicative (ZMod p)) ≃ (Additive A →ₗ[ZMod p] ZMod p) :=
    { toFun := fun χ =>
        let g : Additive A →+ ZMod p :=
          AddMonoidHom.mk' (fun a => (χ a.toMul).toAdd) (fun a b => map_mul χ _ _)
        { toFun := g, map_add' := g.map_add, map_smul' := fun c x => by
            have : c • x = (c.cast : ℤ) • x := by
              rw [← Int.cast_smul_eq_zsmul (ZMod p)]; simp
            rw [this, map_zsmul]
            exact (zsmul_eq_mul (g x) c.cast).trans
              (by rw [ZMod.intCast_zmod_cast]; rfl) }
      invFun := fun f =>
        { toFun := fun a => Multiplicative.ofAdd (f (Additive.ofMul a))
          map_one' := by simp
          map_mul' := fun a b => by simp }
      left_inv := fun χ => by ext; rfl
      right_inv := fun f => by ext; rfl }
  have h1 : Nat.card {χ : A →* Multiplicative (ZMod p) // ∀ h ∈ H, χ h = 1} =
      Nat.card W.dualAnnihilator := by
    refine Nat.card_congr ((Equiv.subtypeEquiv φ ?_))
    intro χ
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h w hw
      have e : φ χ w = (χ w.toMul).toAdd := rfl
      rw [e, h w.toMul hw]; rfl
    · intro h a ha
      have e : φ χ (Additive.ofMul a) = (χ a).toAdd := rfl
      have := h (Additive.ofMul a) ha
      rw [e] at this
      exact this
  have h2 : Nat.card (Additive A ⧸ W) = H.index := by
    have := Submodule.card_eq_card_quotient_mul_card W
    have h3 := H.index_mul_card (G := A)
    have h4 : Nat.card W = Nat.card H :=
      Nat.card_congr (show W ≃ H from ⟨fun x => ⟨x.1.toMul, x.2⟩,
        fun x => ⟨Additive.ofMul x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩)
    have hpos : 0 < Nat.card H := Nat.card_pos
    rw [h4] at this
    have h5 : Nat.card (Additive A) = Nat.card A := rfl
    rw [h5] at this
    nlinarith
  exact h1.trans ((Nat.card_congr (Subspace.quotEquivAnnihilator W).toEquiv).symm.trans h2)

/-- **Node M0** (Landazuri–Seitz argument, permutation form): if `Z` is a nontrivial abelian
subgroup of prime exponent `p` of a group acting faithfully on `Ω`, and every nonzero character
`χ : Z →* Multiplicative (ZMod p)` has at least `n` distinct conjugates `z ↦ χ (g z g⁻¹)` under
elements `g` of `L ≤ N_G(Z)`, then `n + 1 ≤ |Ω|`. -/
theorem le_card_of_character_orbits {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω] (p : ℕ) [Fact p.Prime] (Z L : Subgroup G) (hZ : Z ≠ ⊥)
    (hcomm : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x) (hexp : ∀ z ∈ Z, z ^ p = 1)
    (hL : L ≤ Subgroup.normalizer (Z : Set G)) (n : ℕ)
    (horbit : ∀ χ : Z →* Multiplicative (ZMod p), χ ≠ 1 →
      n ≤ Set.ncard {ψ : Z →* Multiplicative (ZMod p) | ∃ g ∈ L, ∀ (z : Z)
        (h : g * (z : G) * g⁻¹ ∈ Z), ψ z = χ ⟨_, h⟩}) :
    n + 1 ≤ Nat.card Ω := by
  classical
  haveI : Finite G := Finite.of_injective (MulAction.toPerm : G → Equiv.Perm Ω) (fun a b h =>
    eq_of_smul_eq_smul (fun ω => by simpa using congrArg (fun e : Equiv.Perm Ω => e ω) h))
  haveI : Finite Z := inferInstance
  have hc : ∀ a b : Z, a * b = b * a := fun a b => Subtype.ext (hcomm _ a.2 _ b.2)
  have hZp : ∀ a : Z, a ^ p = 1 := fun a => Subtype.ext (hexp _ a.2)
  haveI : Finite (Z →* Multiplicative (ZMod p)) :=
    Finite.of_injective (fun f => (f : Z → Multiplicative (ZMod p))) DFunLike.coe_injective
  haveI : Fintype Ω := Fintype.ofFinite Ω
  haveI : Fintype (Z →* Multiplicative (ZMod p)) := Fintype.ofFinite _
  -- the set Λ
  let Λ : Set (Z →* Multiplicative (ZMod p)) :=
    {χ | ∃ ω : Ω, ∀ h ∈ MulAction.stabilizer Z ω, χ h = 1}
  have hstab : ∀ (ω ω' : Ω), ω' ∈ MulAction.orbit Z ω →
      ∀ h : Z, h ∈ MulAction.stabilizer Z ω' ↔ h ∈ MulAction.stabilizer Z ω := by
    rintro ω _ ⟨z, rfl⟩ h
    simp only [MulAction.mem_stabilizer_iff]
    rw [← mul_smul, hc h z, mul_smul]
    exact ⟨fun e => smul_left_cancel z e, fun e => by rw [e]⟩
  -- (a)
  have hcardΛ : Nat.card Λ ≤ Nat.card Ω := by
    let T := MulAction.orbitRel.Quotient Z Ω
    haveI : Fintype T := Fintype.ofFinite T
    let S : T → Finset (Z →* Multiplicative (ZMod p)) := fun q =>
      Finset.univ.filter (fun χ => ∀ h ∈ MulAction.stabilizer Z q.out, χ h = 1)
    have hS : ∀ q : T, (S q).card = Nat.card (MulAction.orbit Z q.out) := by
      intro q
      have := MulAction.index_stabilizer Z q.out
      rw [Nat.card_coe_set_eq, ← this,
        ← card_hom_zmod_vanishing p hc hZp (MulAction.stabilizer Z q.out),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : Λ ⊆ ↑(Finset.univ.biUnion S) := by
      rintro χ ⟨ω, hω⟩
      simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
        Set.mem_iUnion, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Quotient.mk _ ω, fun h hh => hω h ?_⟩
      have : (Quotient.mk (MulAction.orbitRel Z Ω) ω).out ∈ MulAction.orbit Z ω := by
        have := Quotient.mk_out (s := MulAction.orbitRel Z Ω) ω
        exact (MulAction.orbitRel_apply).mp this
      exact (hstab ω _ this h).mp hh
    calc Nat.card Λ = Λ.ncard := (Nat.card_coe_set_eq Λ)
      _ ≤ (↑(Finset.univ.biUnion S) : Set _).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.univ.biUnion S).card := Set.ncard_coe_finset _
      _ ≤ ∑ q, (S q).card := Finset.card_biUnion_le
      _ = ∑ q : T, Nat.card (MulAction.orbit Z q.out) := Finset.sum_congr rfl (fun q _ => hS q)
      _ = Nat.card (Σ q : T, MulAction.orbit Z q.out) := (Nat.card_sigma).symm
      _ = Nat.card Ω := (Nat.card_congr (MulAction.selfEquivSigmaOrbits Z Ω)).symm
  -- (b)
  have hn1 : ∀ g ∈ L, ∀ z : Z, g * (z : G) * g⁻¹ ∈ Z := fun g hg z =>
    (Subgroup.mem_set_normalizer_iff.mp (hL hg) z.1).mp z.2
  have hn2 : ∀ g ∈ L, ∀ z : Z, g⁻¹ * (z : G) * g ∈ Z := fun g hg z =>
    (Subgroup.mem_set_normalizer_iff''.mp (hL hg) z.1).mp z.2
  have hconj : ∀ g ∈ L, ∀ χ ∈ Λ, ∀ ψ : Z →* Multiplicative (ZMod p),
      (∀ (z : Z) (h : g * (z : G) * g⁻¹ ∈ Z), ψ z = χ ⟨_, h⟩) → ψ ∈ Λ := by
    intro g hg χ ⟨ω, hω⟩ ψ hψ
    refine ⟨g⁻¹ • ω, fun h hh => ?_⟩
    rw [hψ h (hn1 g hg h)]
    apply hω
    rw [MulAction.mem_stabilizer_iff] at hh ⊢
    show (g * (h : G) * g⁻¹) • ω = ω
    rw [mul_smul, mul_smul]
    have : (h : G) • g⁻¹ • ω = g⁻¹ • ω := hh
    rw [this, ← mul_smul, mul_inv_cancel, one_smul]
  -- (c)
  have hnt : ∃ χ ∈ Λ, χ ≠ 1 := by
    obtain ⟨z, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZ
    obtain ⟨ω, hω⟩ : ∃ ω : Ω, (z : G) • ω ≠ ω := by
      by_contra hcon
      push Not at hcon
      apply hz1
      refine Subtype.ext (eq_of_smul_eq_smul (M := G) (α := Ω) (fun ω => ?_))
      rw [hcon ω]
      exact (one_smul G ω).symm
    have hne : MulAction.stabilizer Z ω ≠ ⊤ := fun h => by
      have hz : z ∈ MulAction.stabilizer Z ω := by rw [h]; exact Subgroup.mem_top z
      exact hω (MulAction.mem_stabilizer_iff.mp hz)
    have hidx : 1 < Nat.card
        {χ : Z →* Multiplicative (ZMod p) // ∀ h ∈ MulAction.stabilizer Z ω, χ h = 1} := by
      rw [card_hom_zmod_vanishing p hc hZp]
      have h0 : (MulAction.stabilizer Z ω).index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have h1 : (MulAction.stabilizer Z ω).index ≠ 1 := fun h => hne (Subgroup.index_eq_one.mp h)
      omega
    haveI := Finite.one_lt_card_iff_nontrivial.mp hidx
    obtain ⟨⟨χ, hχ⟩, hχ1⟩ := exists_ne (⟨1, fun _ _ => rfl⟩ : 
      {χ : Z →* Multiplicative (ZMod p) // ∀ h ∈ MulAction.stabilizer Z ω, χ h = 1})
    exact ⟨χ, ⟨ω, hχ⟩, fun h => hχ1 (Subtype.ext h)⟩
  obtain ⟨χ0, hχ0Λ, hχ0⟩ := hnt
  let U := {ψ : Z →* Multiplicative (ZMod p) | ∃ g ∈ L, ∀ (z : Z)
        (h : g * (z : G) * g⁻¹ ∈ Z), ψ z = χ0 ⟨_, h⟩}
  have hU : n ≤ U.ncard := horbit χ0 hχ0
  have h1Λ : (1 : Z →* Multiplicative (ZMod p)) ∈ Λ := by
    obtain ⟨ω, -⟩ := hχ0Λ
    exact ⟨ω, fun h _ => rfl⟩
  have hUΛ : U ⊆ Λ := by
    rintro ψ ⟨g, hg, hψ⟩
    exact hconj g hg χ0 hχ0Λ ψ hψ
  have h1U : (1 : Z →* Multiplicative (ZMod p)) ∉ U := by
    rintro ⟨g, hg, hψ⟩
    apply hχ0
    ext z'
    have e0 : g * (g⁻¹ * (z' : G) * g) * g⁻¹ = z' := by group
    have h := hψ ⟨g⁻¹ * (z' : G) * g, hn2 g hg z'⟩ (by rw [e0]; exact z'.2)
    have e : (⟨g * (g⁻¹ * (z' : G) * g) * g⁻¹, by rw [e0]; exact z'.2⟩ : Z) = z' :=
      Subtype.ext e0
    rw [e] at h
    exact h.symm
  have : (insert 1 U).ncard = U.ncard + 1 := Set.ncard_insert_of_notMem h1U (Set.toFinite _)
  have h2 : (insert 1 U).ncard ≤ Λ.ncard :=
    Set.ncard_le_ncard (Set.insert_subset h1Λ hUΛ) (Set.toFinite _)
  have := Nat.card_coe_set_eq Λ
  omega

end RandomGeneration

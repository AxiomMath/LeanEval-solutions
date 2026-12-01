module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Normalizer
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Transitive
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.IndexNormal

/-!
# O'Nan–Scott-lite: affine type (abelian minimal normal subgroup)
-/

@[expose] public section

namespace NikolovSegal.MS.ONS

open Equiv

/-- A non-trivial normal subgroup of a primitive group is transitive (Mathlib has this for
preprimitive actions); a transitive abelian group is regular. -/
theorem regular_of_minNormal_comm {n : ℕ} {M N : Subgroup (Perm (Fin n))}
    (hprim : MulAction.IsPreprimitive M (Fin n)) (hN : IsMinNormalIn N M)
    (hc : IsMulCommutative N) :
    MulAction.IsPretransitive N (Fin n) ∧
      ∀ α : Fin n, N ⊓ MulAction.stabilizer (Perm (Fin n)) α = ⊥ := by
  haveI : (N.subgroupOf M).Normal := hN.2.2.1
  have hne : MulAction.fixedPoints (N.subgroupOf M) (Fin n) ≠ Set.univ := by
    intro h
    obtain ⟨x, hx1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hN.2.1
    have hxN := x.2
    have hx1' : (x : Perm (Fin n)) ≠ 1 := fun h1 => hx1 (Subtype.ext h1)
    apply hx1'
    refine Equiv.ext fun a => ?_
    have ha : a ∈ MulAction.fixedPoints (N.subgroupOf M) (Fin n) := by rw [h]; trivial
    have := ha ⟨⟨(x : Perm (Fin n)), hN.1 hxN⟩, (Subgroup.mem_subgroupOf).2 hxN⟩
    simpa using this
  haveI hpt := (MulAction.IsPreprimitive.isQuasiPreprimitive (M := M)
      (α := Fin n)).isPretransitive_of_normal hne
  have htr : MulAction.IsPretransitive N (Fin n) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨g, hg⟩ := hpt.exists_smul_eq a b
    exact ⟨⟨(g : M), (Subgroup.mem_subgroupOf).1 g.2⟩, hg⟩
  refine ⟨htr, fun α => ?_⟩
  rw [eq_bot_iff]
  intro g ⟨hgN, hgα⟩
  rw [Subgroup.mem_bot]
  refine Equiv.ext fun b => ?_
  obtain ⟨h0, hh⟩ := htr.exists_smul_eq α b
  have hgα' : g α = α := hgα
  have hcomm : g * (h0 : Perm (Fin n)) = (h0 : Perm (Fin n)) * g :=
    setLike_mul_comm hgN h0.2
  have hh' : (h0 : Perm (Fin n)) α = b := hh
  have : g b = b := by
    rw [← hh']
    calc g ((h0 : Perm (Fin n)) α) = (g * (h0 : Perm (Fin n))) α := rfl
      _ = ((h0 : Perm (Fin n)) * g) α := by rw [hcomm]
      _ = (h0 : Perm (Fin n)) α := by simp [Perm.mul_apply, hgα']
  simpa using this

/-- A minimal normal abelian subgroup is elementary abelian: there is a prime `p` with
`x ^ p = 1` for all `x ∈ N` (the `p`-torsion for a prime `p ∣ |N|` is normal in `M`). -/
theorem exponent_prime_of_minNormal_comm {G : Type*} [Group G] [Finite G] {M N : Subgroup G}
    (hN : IsMinNormalIn N M) (hc : IsMulCommutative N) :
    ∃ p : ℕ, p.Prime ∧ ∀ x ∈ N, x ^ p = 1 := by
  haveI : (N.subgroupOf M).Normal := hN.2.2.1
  have hcard : Nat.card N ≠ 1 := by
    intro h
    exact hN.2.1 (Subgroup.card_eq_one.1 h)
  have hp := Nat.minFac_prime hcard
  set p := (Nat.card N).minFac with hpdef
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p (Nat.minFac_dvd _)
  let K : Subgroup G :=
    { carrier := {y | y ∈ N ∧ y ^ p = 1}
      mul_mem' := by
        rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
        refine ⟨N.mul_mem ha hb, ?_⟩
        rw [Commute.mul_pow (setLike_mul_comm ha hb : Commute a b), ha1,
            hb1, mul_one]
      one_mem' := ⟨N.one_mem, one_pow _⟩
      inv_mem' := by
        rintro a ⟨ha, ha1⟩
        exact ⟨N.inv_mem ha, by rw [inv_pow, ha1, inv_one]⟩ }
  have hKN : K ≤ N := fun y hy => hy.1
  have hKne : K ≠ ⊥ := by
    intro h
    have hxK : ((x : N) : G) ∈ K := ⟨x.2, by
      have := pow_orderOf_eq_one x
      rw [hx] at this
      exact congrArg Subtype.val this⟩
    rw [h, Subgroup.mem_bot] at hxK
    have : x = 1 := Subtype.ext hxK
    rw [this, orderOf_one] at hx
    exact hp.one_lt.ne hx
  have hKn : (K.subgroupOf M).Normal := by
    refine ⟨fun k hk g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hk ⊢
    refine ⟨?_, ?_⟩
    · exact (Subgroup.mem_subgroupOf).1 (hN.2.2.1.conj_mem k ((Subgroup.mem_subgroupOf).2 hk.1) g)
    · show ((g : G) * k * (g : G)⁻¹) ^ p = 1
      rw [conj_pow, hk.2]; simp
  have := hN.2.2.2 K hKN hKne hKn
  exact ⟨p, hp, fun y hy => by rw [← this] at hy; exact hy.2⟩

/-- Finite `ZMod p`-vector spaces of the same cardinality are linearly isomorphic. -/
theorem nonempty_linearEquiv_zmod_of_card_eq {p : ℕ} [Fact p.Prime] {V W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W] [Finite V]
    [Finite W] (h : Nat.card V = Nat.card W) : Nonempty (V ≃ₗ[ZMod p] W) := by
  have hV := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
  have hW := Module.natCard_eq_pow_finrank (K := ZMod p) (V := W)
  rw [Nat.card_zmod] at hV hW
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (Nat.pow_right_injective (Fact.out : p.Prime).two_le (hV.symm.trans (h.trans hW)))

/-- Two finite elementary abelian groups (prime exponent `p`) of the same order are isomorphic
(both are `ZMod p`-vector spaces of the same dimension). -/
theorem nonempty_mulEquiv_of_exponent_prime {A B : Type*} [CommGroup A] [CommGroup B] [Finite A]
    [Finite B] {p : ℕ} (hp : p.Prime) (hA : ∀ x : A, x ^ p = 1) (hB : ∀ x : B, x ^ p = 1)
    (hcard : Nat.card A = Nat.card B) : Nonempty (A ≃* B) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  letI : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (n := p) (fun x => by
    apply Additive.toMul.injective
    simpa using hA (Additive.toMul x))
  letI : Module (ZMod p) (Additive B) := AddCommGroup.zmodModule (n := p) (fun x => by
    apply Additive.toMul.injective
    simpa using hB (Additive.toMul x))
  obtain ⟨e'⟩ := nonempty_linearEquiv_zmod_of_card_eq (p := p) (V := Additive A) (W := Additive B)
      (by
    rw [Nat.card_congr Additive.toMul, Nat.card_congr Additive.toMul]; exact hcard)
  let e := e'.toAddEquiv
  exact ⟨{ toFun := fun a => Additive.toMul (e (Additive.ofMul a))
           invFun := fun b => Additive.toMul (e.symm (Additive.ofMul b))
           left_inv := fun a => by simp
           right_inv := fun b => by simp
           map_mul' := fun a b => by
             have := e.map_add (Additive.ofMul a) (Additive.ofMul b)
             exact congrArg Additive.toMul this }⟩

/-- A regular action has `|N| = n`. -/
theorem card_eq_of_regular {n : ℕ} {N : Subgroup (Perm (Fin n))}
    [hN : MulAction.IsPretransitive N (Fin n)]
    (hreg : ∀ α : Fin n, N ⊓ MulAction.stabilizer (Perm (Fin n)) α = ⊥) (α : Fin n) :
    Nat.card N = n := by
  have hb : Function.Bijective (fun x : N => (x : Perm (Fin n)) α) := by
    constructor
    · intro x y hxy
      have hm : ((x⁻¹ * y : N) : Perm (Fin n)) ∈ N ⊓ MulAction.stabilizer (Perm (Fin n)) α := by
        refine ⟨(x⁻¹ * y).2, ?_⟩
        show ((x : Perm (Fin n))⁻¹ * (y : Perm (Fin n))) α = α
        have hxy' : (x : Perm (Fin n)) α = (y : Perm (Fin n)) α := hxy
        simp [Perm.mul_apply, ← hxy']
      rw [hreg α, Subgroup.mem_bot] at hm
      have : x⁻¹ * y = 1 := Subtype.ext hm
      exact (inv_mul_eq_one.1 this)
    · intro b
      obtain ⟨x, hx⟩ := hN.exists_smul_eq α b
      exact ⟨x, hx⟩
  rw [Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Regular, elementary abelian subgroups of `Perm (Fin n)`. -/
def IsRegEA (n : ℕ) (N : Subgroup (Perm (Fin n))) : Prop :=
  MulAction.IsPretransitive N (Fin n) ∧
    (∀ α : Fin n, N ⊓ MulAction.stabilizer (Perm (Fin n)) α = ⊥) ∧ IsMulCommutative N ∧
    ∃ p : ℕ, p.Prime ∧ ∀ x ∈ N, x ^ p = 1

theorem isRegEA_of_minNormal {n : ℕ} {M N : Subgroup (Perm (Fin n))}
    (hprim : MulAction.IsPreprimitive M (Fin n)) (hN : IsMinNormalIn N M)
    (hc : IsMulCommutative N) : IsRegEA n N := by
  obtain ⟨h1, h2⟩ := regular_of_minNormal_comm hprim hN hc
  exact ⟨h1, h2, hc, exponent_prime_of_minNormal_comm hN hc⟩

/-- A prime `p` with `x ^ p = 1` on a nontrivial finite group divides the order. -/
theorem prime_eq_minFac_of_exponent {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (h : ∀ x : G, x ^ p = 1) (hc : Nat.card G ≠ 1) : p = (Nat.card G).minFac := by
  have hl := Nat.minFac_prime hc
  haveI : Fact (Nat.card G).minFac.Prime := ⟨hl⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) _ (Nat.minFac_dvd _)
  have := orderOf_dvd_of_pow_eq_one (h x)
  rw [hx] at this
  exact ((Nat.prime_dvd_prime_iff_eq hl hp).1 this).symm

theorem exists_conj_of_isRegEA {n : ℕ} (hn : 5 ≤ n) {N N₀ : Subgroup (Perm (Fin n))}
    (h : IsRegEA n N) (h₀ : IsRegEA n N₀) : ∃ g : Perm (Fin n), N.map (MulAut.conj g).toMonoidHom =
        N₀ := by
  obtain ⟨ht, hr, hc, p, hp, hpe⟩ := h
  obtain ⟨ht₀, hr₀, hc₀, q, hq, hqe⟩ := h₀
  haveI := ht
  haveI := ht₀
  haveI : NeZero n := ⟨by omega⟩
  have c1 := card_eq_of_regular hr 0
  have c2 := card_eq_of_regular hr₀ 0
  letI : CommGroup N := { (inferInstance : Group N) with
    mul_comm := fun a b => Subtype.ext (setLike_mul_comm a.2 b.2) }
  letI : CommGroup N₀ := { (inferInstance : Group N₀) with
    mul_comm := fun a b => Subtype.ext (setLike_mul_comm a.2 b.2) }
  have hpA : ∀ x : N, x ^ p = 1 := fun x => Subtype.ext (by simpa using hpe x x.2)
  have hqB : ∀ x : N₀, x ^ q = 1 := fun x => Subtype.ext (by simpa using hqe x x.2)
  have hn1 : Nat.card N ≠ 1 := by omega
  have hn2 : Nat.card N₀ ≠ 1 := by omega
  have hpq : p = q := by
    rw [prime_eq_minFac_of_exponent hp hpA hn1, prime_eq_minFac_of_exponent hq hqB hn2, c1, c2]
  subst hpq
  obtain ⟨ψ⟩ := nonempty_mulEquiv_of_exponent_prime hp hpA hqB (c1.trans c2.symm)
  refine exists_conj_of_mulEquiv ψ 0 0 (fun x => ?_)
  have key : ∀ (K : Subgroup (Perm (Fin n))) (y : K), y • (0 : Fin n) = 0 ↔
      (y : Perm (Fin n)) ∈ K ⊓ MulAction.stabilizer (Perm (Fin n)) (0 : Fin n) :=
    fun K y => ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩
  rw [key N, key N₀, hr 0, hr₀ 0, Subgroup.mem_bot, Subgroup.mem_bot]
  constructor
  · intro hx
    have : x = 1 := Subtype.ext hx
    rw [this, map_one]; rfl
  · intro hx
    have : ψ x = 1 := Subtype.ext hx
    rw [← map_one ψ] at this
    have := ψ.injective this
    rw [this]; rfl

/-- Conjugating `H ⊓ N_{Sym}(N)` by a permutation when `H` is normal. -/
theorem map_conj_inf_normalizer_perm {n : ℕ} {H : Subgroup (Perm (Fin n))} (hH : H.Normal)
    {N N₀ : Subgroup (Perm (Fin n))} (g : Perm (Fin n))
    (hg : N.map (MulAut.conj g).toMonoidHom = N₀) :
    (H ⊓ Subgroup.normalizer (N₀ : Set (Perm (Fin n)))).map (MulAut.conj g⁻¹).toMonoidHom =
      H ⊓ Subgroup.normalizer (N : Set (Perm (Fin n))) := by
  have hmem : ∀ h, h ∈ N₀ ↔ g⁻¹ * h * g ∈ N := by
    intro h
    rw [← hg, Subgroup.mem_map_equiv]
    simp
  ext x
  rw [Subgroup.mem_map_equiv]
  simp only [MulAut.conj_symm_apply, inv_inv, Subgroup.mem_inf, Subgroup.mem_normalizer_iff,
    SetLike.mem_coe]
  have hHx : g * x * g⁻¹ ∈ H ↔ x ∈ H := by
    constructor
    · intro h
      have := hH.conj_mem _ h g⁻¹
      have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
      rw [inv_inv, e] at this; exact this
    · intro h; exact hH.conj_mem _ h g
  rw [hHx]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hx k
    have := hx (g * k * g⁻¹)
    rw [hmem, hmem] at this
    have e : g⁻¹ * (g * x * g⁻¹ * (g * k * g⁻¹) * (g * x * g⁻¹)⁻¹) * g = x * k * x⁻¹ := by group
    rw [e] at this
    have e2 : g⁻¹ * (g * k * g⁻¹) * g = k := by group
    rwa [e2] at this
  · intro hx h
    rw [hmem, hmem]
    have e : g⁻¹ * (g * x * g⁻¹ * h * (g * x * g⁻¹)⁻¹) * g = x * (g⁻¹ * h * g) * x⁻¹ := by group
    rw [e]
    exact hx _

theorem normal_of_alt_le {n : ℕ} (hn : 5 ≤ n) {H : Subgroup (Perm (Fin n))}
    (hAH : alternatingGroup (Fin n) ≤ H) : H.Normal := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hd : H.index ∣ 2 := by
    rw [← alternatingGroup.index_eq_two (α := Fin n)]
    exact Subgroup.index_dvd_of_le hAH
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
  · rw [Subgroup.index_eq_one.1 h]; infer_instance
  · exact Subgroup.normal_of_index_eq_two h

/-- **L3.**  The affine family lies in a single conjugacy class (for fixed `n`, `H`):
the regular elementary abelian subgroups of order `n` are conjugate (`exists_conj_of_mulEquiv`
with trivial stabilisers), and `M = H ⊓ N_{Sym}(N)` (`eq_inf_normalizer`). -/
theorem hasClassReps_famAb {n : ℕ} (hn : 5 ≤ n) {H : Subgroup (Perm (Fin n))}
    (hAH : alternatingGroup (Fin n) ≤ H) :
    ∃ R : Set (Subgroup (Perm (Fin n))), Nat.card R ≤ 1 ∧ HasClassReps (FamAb n H) R := by
  classical
  haveI hHn := normal_of_alt_le hn hAH
  by_cases hex : ∃ N₀, IsRegEA n N₀
  · obtain ⟨N₀, hN₀⟩ := hex
    refine ⟨{H ⊓ Subgroup.normalizer (N₀ : Set (Perm (Fin n)))}, by simp, ?_⟩
    intro M hM
    obtain ⟨hMP, N, hN, hc⟩ := hM
    have hreg := isRegEA_of_minNormal hMP.2.1 hN hc
    obtain ⟨g, hg⟩ := exists_conj_of_isRegEA hn hreg hN₀
    have hMeq := eq_inf_normalizer hn hAH hMP hN.1 hN.2.1 hN.2.2.1
    exact ⟨_, rfl, g⁻¹, by rw [map_conj_inf_normalizer_perm hHn g hg, ← hMeq]⟩
  · refine ⟨∅, by simp, ?_⟩
    intro M hM
    obtain ⟨hMP, N, hN, hc⟩ := hM
    exact absurd ⟨N, isRegEA_of_minNormal hMP.2.1 hN hc⟩ hex


end NikolovSegal.MS.ONS

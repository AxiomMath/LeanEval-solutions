module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Ranks of elementary abelian subgroups of `GL_N(K)` in coprime characteristic

An elementary abelian `r`-subgroup `E ≤ GL_N(K)` with `r ≠ char K` has rank `≤ N`, i.e.
`|E| ≤ r ^ N`: `E` is diagonalisable over an extension of `K` containing the `r`-th roots of unity
(the elements are semisimple, `X^r - 1` is separable, commuting diagonalisable operators are
simultaneously diagonalisable), so `E` embeds into `(μ_r)^N`.  Alternative elementary proof by
induction on `N` via Maschke (`r ∤ char`): the eigenspaces of a non-scalar element are proper
`E`-invariant subspaces.
-/

@[expose] public section

namespace NikolovSegal.MS.LieC

section Aux

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

open scoped IsMulCommutative in
/-- Irreducible case: a commutative `E`-irreducible group of exponent `r` has at most `r`
elements. -/
theorem card_le_of_irreducible [FiniteDimensional K V] [Nontrivial V] {r : ℕ} (hr : r.Prime)
    (E : Subgroup (V →ₗ[K] V)ˣ) [Finite E] (hcomm : IsMulCommutative E)
    (hexp : ∀ x ∈ E, x ^ r = 1)
    (hirr : ∀ W : Submodule K V, (∀ g ∈ E, ∀ w ∈ W, (g : V →ₗ[K] V) w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Nat.card E ≤ r := by
  classical
  let s : Set (V →ₗ[K] V) := Set.range (fun g : E => ((g : (V →ₗ[K] V)ˣ) : V →ₗ[K] V))
  have hs' : ∀ a ∈ s, ∀ b ∈ s, Commute a b := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    have := hcomm.is_comm.comm g h
    exact congrArg (fun x : E => ((x : (V →ₗ[K] V)ˣ) : V →ₗ[K] V)) this
  have hs : s.Pairwise Commute := fun a ha b hb _ => hs' a ha b hb
  letI : CommRing (Algebra.adjoin K s) :=
    haveI := Algebra.isMulCommutative_adjoin K hs
    inferInstance
  have hcent : Algebra.adjoin K s ≤ Subalgebra.centralizer K s := by
    apply Algebra.adjoin_le
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨h, rfl⟩
    exact (hs' _ ⟨h, rfl⟩ _ ⟨g, rfl⟩).eq
  have hinj : ∀ a : Algebra.adjoin K s, a ≠ 0 → Function.Injective (a : V →ₗ[K] V) := by
    intro a ha
    have hinv := hirr (LinearMap.ker (a : V →ₗ[K] V)) (by
      intro g hg w hw
      have hc := ((Subalgebra.mem_centralizer_iff K).mp (hcent a.2)) _ ⟨⟨g, hg⟩, rfl⟩
      rw [LinearMap.mem_ker] at hw ⊢
      have := congrArg (fun f : V →ₗ[K] V => f w) hc
      simp only [Module.End.mul_apply] at this
      rw [← this, hw, map_zero])
    rcases hinv with h | h
    · exact LinearMap.ker_eq_bot.mp h
    · exfalso; apply ha
      ext1; apply LinearMap.ext; intro v
      have : v ∈ LinearMap.ker (a : V →ₗ[K] V) := h ▸ Submodule.mem_top
      simpa using this
  haveI : Nontrivial (Algebra.adjoin K s) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun a : Algebra.adjoin K s => (a : V →ₗ[K] V)) h
    simp only [OneMemClass.coe_one, ZeroMemClass.coe_zero] at this
    exact one_ne_zero this.symm⟩⟩
  haveI : IsDomain (Algebra.adjoin K s) := by
    haveI : NoZeroDivisors (Algebra.adjoin K s) := ⟨by
      intro a b hab
      by_contra hne
      push Not at hne
      have h1 := hinj a hne.1
      have : (b : V →ₗ[K] V) = 0 := by
        apply LinearMap.ext; intro v
        apply h1
        have := congrArg (fun f : Algebra.adjoin K s => (f : V →ₗ[K] V) v) hab
        simpa using this
      exact hne.2 (Subtype.ext this)⟩
    exact NoZeroDivisors.to_isDomain _
  let f : E →* Algebra.adjoin K s :=
    { toFun := fun g => ⟨((g : (V →ₗ[K] V)ˣ) : V →ₗ[K] V), Algebra.subset_adjoin ⟨g, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro g h hgh
    have := congrArg (fun a : Algebra.adjoin K s => (a : V →ₗ[K] V)) hgh
    exact Subtype.ext (Units.ext this)
  haveI : Fintype E := Fintype.ofFinite E
  have h1 := card_nthRoots_subgroup_units f hf hr.pos (1 : E)
  have h2 : Finset.card (Finset.univ.filter (fun g : E => g ^ r = 1)) = Fintype.card E := by
    rw [Finset.filter_true_of_mem]; · simp
    intro g _; exact Subtype.ext (hexp g.1 g.2)
  rw [Nat.card_eq_fintype_card, ← h2]
  exact h1.trans (Polynomial.card_nthRoots _ _)

/-- Restriction of an invariant subspace. -/
def resHom (E : Subgroup (V →ₗ[K] V)ˣ) (W : Submodule K V)
    (hW : ∀ g ∈ E, ∀ w ∈ W, (g : V →ₗ[K] V) w ∈ W) : E →* (W →ₗ[K] W)ˣ :=
  MonoidHom.toHomUnits (G := E) (M := W →ₗ[K] W)
    { toFun := fun g => ((g : (V →ₗ[K] V)ˣ) : V →ₗ[K] V).restrict (hW g g.2)
      map_one' := by ext; simp
      map_mul' := by intro x y; ext; simp }

theorem resHom_apply (E : Subgroup (V →ₗ[K] V)ˣ) (W : Submodule K V)
    (hW : ∀ g ∈ E, ∀ w ∈ W, (g : V →ₗ[K] V) w ∈ W) (g : E) (w : W) :
    (((resHom E W hW g : (W →ₗ[K] W)ˣ) : W →ₗ[K] W) w : V) =
        ((g : (V →ₗ[K] V)ˣ) : V →ₗ[K] V) (w : V) := rfl

/-- Rank bound for an abstract finite-dimensional space, by strong induction on the dimension
using Maschke's theorem. -/
theorem card_le_pow_aux {K : Type*} [Field K] {r : ℕ} (hr : r.Prime) (hrK : (r : K) ≠ 0) :
    ∀ n : ℕ, ∀ {V : Type u_1} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = n → ∀ (E : Subgroup (V →ₗ[K] V)ˣ) [Finite E], IsMulCommutative E →
      (∀ x ∈ E, x ^ r = 1) → Nat.card E ≤ r ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn E _ hcomm hexp
  haveI : Fact r.Prime := ⟨hr⟩
  by_cases hV : Nontrivial V
  swap
  · rw [not_nontrivial_iff_subsingleton] at hV
    have hn0 : n = 0 := by rw [← hn]; exact Module.finrank_zero_of_subsingleton
    subst hn0
    haveI : Subsingleton E := inferInstance
    simpa using Nat.card_le_one_iff_subsingleton.mpr this
  by_cases hirr : ∀ W : Submodule K V, (∀ g ∈ E, ∀ w ∈ W, (g : V →ₗ[K] V) w ∈ W) →
      W = ⊥ ∨ W = ⊤
  · have h1 := card_le_of_irreducible hr E hcomm hexp hirr
    have hpos : 0 < n := hn ▸ Module.finrank_pos
    exact h1.trans (Nat.le_self_pow hpos.ne' r)
  push Not at hirr
  obtain ⟨W, hW, hW0, hW1⟩ := hirr
  have hp : IsPGroup r E := fun g => ⟨1, by
    rw [pow_one]; exact Subtype.ext (hexp g.1 g.2)⟩
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  haveI : NeZero (Nat.card E : K) := ⟨by rw [hk]; push_cast; exact pow_ne_zero _ hrK⟩
  let ρ : Representation K E V := (Units.coeHom (V →ₗ[K] V)).comp E.subtype
  let W₀ : Subrepresentation ρ := ⟨W, fun g v hv => hW g g.2 v hv⟩
  obtain ⟨W₁, hc⟩ := ComplementedLattice.exists_isCompl W₀
  have hinf : W ⊓ W₁.toSubmodule = ⊥ := by
    have := congrArg Subrepresentation.toSubmodule hc.inf_eq_bot
    exact this
  have hsup : W ⊔ W₁.toSubmodule = ⊤ := by
    have := congrArg Subrepresentation.toSubmodule hc.sup_eq_top
    exact this
  have hcompl : IsCompl W W₁.toSubmodule := ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
  have hW' : ∀ g ∈ E, ∀ w ∈ W₁.toSubmodule, (g : V →ₗ[K] V) w ∈ W₁.toSubmodule :=
    fun g hg w hw => W₁.apply_mem_toSubmodule ⟨g, hg⟩ hw
  have hW1' : W₁.toSubmodule ≠ ⊤ := by
    intro h
    rw [h] at hinf
    simp at hinf
    exact hW0 hinf
  have hdim := Submodule.finrank_add_eq_of_isCompl hcompl
  have hlt1 := Submodule.finrank_lt hW1
  have hlt2 := Submodule.finrank_lt hW1'
  let f1 := resHom E W hW
  let f2 := resHom E W₁.toSubmodule hW'
  have key : ∀ (U : Submodule K V) (hU : ∀ g ∈ E, ∀ w ∈ U, (g : V →ₗ[K] V) w ∈ U),
      Module.finrank K U < n → Nat.card (resHom E U hU).range ≤ r ^ Module.finrank K U := by
    intro U hU hlt
    haveI : Finite (resHom E U hU).range :=
      Finite.of_surjective _ (resHom E U hU).rangeRestrict_surjective
    refine ih _ hlt rfl _ ⟨⟨?_⟩⟩ ?_
    · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
      apply Subtype.ext
      simp only [Subgroup.coe_mul, ← map_mul]
      rw [hcomm.is_comm.comm a b]
    · rintro _ ⟨a, rfl⟩
      rw [← map_pow, show a ^ r = 1 from Subtype.ext (hexp a a.2), map_one]
  have hinj : Function.Injective (fun g : E => (f1.rangeRestrict g, f2.rangeRestrict g)) := by
    intro g h hgh
    simp only [Prod.mk.injEq] at hgh
    have e1 : ∀ w ∈ W, ((g : (V →ₗ[K] V)ˣ) : V →ₗ[K] V) w = ((h : (V →ₗ[K] V)ˣ) : V →ₗ[K] V) w := by
      intro w hw
      have := congrArg (fun x => (((x : (W →ₗ[K] W)ˣ) : W →ₗ[K] W) ⟨w, hw⟩ : V))
        (congrArg Subtype.val hgh.1)
      exact this
    have e2 : ∀ w ∈ W₁.toSubmodule, ((g : (V →ₗ[K] V)ˣ) : V →ₗ[K] V) w =
        ((h : (V →ₗ[K] V)ˣ) : V →ₗ[K] V) w := by
      intro w hw
      have := congrArg (fun x => (((x : (W₁.toSubmodule →ₗ[K] W₁.toSubmodule)ˣ) :
        W₁.toSubmodule →ₗ[K] W₁.toSubmodule) ⟨w, hw⟩ : V)) (congrArg Subtype.val hgh.2)
      exact this
    apply Subtype.ext; apply Units.ext; apply LinearMap.ext; intro v
    have hv : v ∈ W ⊔ W₁.toSubmodule := hsup ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    show ((g : (V →ₗ[K] V)ˣ) : V →ₗ[K] V) (a + b) = ((h : (V →ₗ[K] V)ˣ) : V →ₗ[K] V) (a + b)
    rw [map_add, map_add, e1 a ha, e2 b hb]
  haveI : Finite (resHom E W hW).range :=
    Finite.of_surjective _ (resHom E W hW).rangeRestrict_surjective
  haveI : Finite (resHom E W₁.toSubmodule hW').range :=
    Finite.of_surjective _ (resHom E W₁.toSubmodule hW').rangeRestrict_surjective
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod] at hcard
  calc Nat.card E ≤ _ := hcard
    _ ≤ r ^ Module.finrank K W * r ^ Module.finrank K W₁.toSubmodule :=
      Nat.mul_le_mul (key W hW (hn ▸ hlt1)) (key _ hW' (hn ▸ hlt2))
    _ = r ^ n := by rw [← pow_add, hdim, hn]

end Aux

/-- **Rank bound.** -/
theorem card_le_pow_of_exponent {K : Type*} [Field K] {N r : ℕ} (hr : r.Prime)
    (hrK : (r : K) ≠ 0) (E : Subgroup (GL (Fin N) K)) [Finite E] (hcomm : IsMulCommutative E)
    (hexp : ∀ x ∈ E, x ^ r = 1) : Nat.card E ≤ r ^ N := by
  let φ : GL (Fin N) K →* (LinearMap.GeneralLinearGroup K (Fin N → K)) :=
    (Matrix.GeneralLinearGroup.toLin : GL (Fin N) K ≃* _).toMonoidHom
  have hφ : Function.Injective φ := (Matrix.GeneralLinearGroup.toLin).injective
  let e := E.equivMapOfInjective φ hφ
  haveI : Finite (E.map φ) := Finite.of_equiv E e
  have hc : IsMulCommutative (E.map φ) := ⟨⟨fun a b => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [← map_mul, ← map_mul, hcomm.is_comm.comm a b]⟩⟩
  have := card_le_pow_aux hr hrK N (V := Fin N → K) (by simp) (E.map φ) hc (by
    rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hexp x hx, map_one])
  rwa [Nat.card_congr e.toEquiv]

end NikolovSegal.MS.LieC

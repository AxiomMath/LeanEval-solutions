module

public import LeanEval.AbsoluteProfiniteRigidity.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Finite abelian quotients determine f.g. abelian groups (helper for node C2)

Main results: `addEquiv_of_card_hom_eq` (f.g. abelian groups with the same number of homomorphisms
into each finite abelian group are isomorphic), `card_hom_eq` (isomorphic profinite completions give
equal hom-counts) and `abelianization_equiv_aux`, which proves Lemma 2.4 (node C2) in
`Correspondence.lean`. Reference: Bridson–McReynolds–Reid–Spitler, Ann. of Math. 192 (2020).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

open Function

/-- The set of homomorphisms between finite abelian groups is finite. -/
instance finite_addMonoidHom (A C : Type) [AddCommGroup A] [AddCommGroup C] [Finite A] [Finite C] :
    Finite (A →+ C) :=
  Finite.of_injective (fun f : A →+ C => (f : A → C)) DFunLike.coe_injective

/-- Surjective homomorphisms onto a subgroup `S` of `D` correspond to homomorphisms with range `S`. -/
noncomputable def rangeEquiv (A D : Type) [AddCommGroup A] [AddCommGroup D] (S : AddSubgroup D) :
    {f : A →+ D // f.range = S} ≃ {g : A →+ S // Surjective g} where
  toFun f := ⟨f.1.codRestrict S (fun x => by have : f.1 x ∈ f.1.range := ⟨x, rfl⟩; rwa [f.2] at this), by
    intro y
    have : (y : D) ∈ f.1.range := f.2.symm ▸ y.2
    obtain ⟨x, hx⟩ := this
    exact ⟨x, Subtype.ext hx⟩⟩
  invFun g := ⟨S.subtype.comp g.1, by
    ext y
    simp only [AddMonoidHom.mem_range, AddMonoidHom.coe_comp, AddSubgroup.coe_subtype,
      Function.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact (g.1 x).2
    · intro hy; obtain ⟨x, hx⟩ := g.2 ⟨y, hy⟩; exact ⟨x, by rw [hx]⟩⟩
  left_inv f := Subtype.ext (AddMonoidHom.ext fun x => rfl)
  right_inv g := Subtype.ext (AddMonoidHom.ext fun x => Subtype.ext rfl)

/-- If `A` and `B` have the same number of homomorphisms into every finite abelian group, they have the same number of surjections onto every finite abelian group of a given order (Möbius inversion on subgroups). -/
theorem card_epi_eq (A B : Type) [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    (h : ∀ (C : Type) [AddCommGroup C] [Finite C], Nat.card (A →+ C) = Nat.card (B →+ C)) :
    ∀ (n : ℕ) (D : Type) [AddCommGroup D] [Finite D], Nat.card D = n →
      Nat.card {f : A →+ D // Surjective f} = Nat.card {g : B →+ D // Surjective g} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D _ _ hD
  classical
  haveI := Fintype.ofFinite (AddSubgroup D)
  have key : ∀ (X : Type) [AddCommGroup X] [Finite X],
      Nat.card (X →+ D) = ∑ S : AddSubgroup D, Nat.card {f : X →+ D // f.range = S} := by
    intro X _ _
    haveI := Fintype.ofFinite X
    haveI := Fintype.ofFinite D
    haveI := Fintype.ofFinite (X →+ D)
    rw [Nat.card_eq_fintype_card, Fintype.card, Finset.card_eq_sum_card_fiberwise
      (f := fun f : X →+ D => f.range) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hE : ∀ S : AddSubgroup D, S ≠ ⊤ →
      Nat.card {f : A →+ D // f.range = S} = Nat.card {f : B →+ D // f.range = S} := by
    intro S hS
    obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
      by_contra hc; push Not at hc; exact hS (AddSubgroup.eq_top_iff' _ |>.2 hc)
    have hlt : Nat.card S < n := hD ▸ Finite.card_subtype_lt (p := (· ∈ S)) hx
    rw [Nat.card_congr (rangeEquiv A D S), Nat.card_congr (rangeEquiv B D S)]
    exact ih _ hlt S rfl
  have h1 := key A
  have h2 := key B
  rw [h D] at h1
  rw [h1] at h2
  have h3 := Finset.add_sum_erase Finset.univ
    (fun S : AddSubgroup D => Nat.card {f : A →+ D // f.range = S}) (Finset.mem_univ ⊤)
  have h4 := Finset.add_sum_erase Finset.univ
    (fun S : AddSubgroup D => Nat.card {f : B →+ D // f.range = S}) (Finset.mem_univ ⊤)
  have h5 : ∑ S ∈ Finset.univ.erase ⊤, Nat.card {f : A →+ D // f.range = S} =
      ∑ S ∈ Finset.univ.erase ⊤, Nat.card {f : B →+ D // f.range = S} :=
    Finset.sum_congr rfl fun S hS => hE S (Finset.ne_of_mem_erase hS)
  have h6 : ∀ (X : Type) [AddCommGroup X], Nat.card {f : X →+ D // f.range = ⊤} =
      Nat.card {f : X →+ D // Surjective f} := fun X _ =>
    Nat.card_congr (Equiv.subtypeEquivRight fun f => AddMonoidHom.range_eq_top)
  rw [← h6 A, ← h6 B]
  omega

/-- Finite abelian groups with the same number of homomorphisms into every finite abelian group are isomorphic. -/
theorem addEquiv_of_card_hom (T T' : Type) [AddCommGroup T] [AddCommGroup T'] [Finite T]
    [Finite T']
    (h : ∀ (C : Type) [AddCommGroup C] [Finite C], Nat.card (T →+ C) = Nat.card (T' →+ C)) :
    Nonempty (T ≃+ T') := by
  have e1 := card_epi_eq T T' h _ T' rfl
  have e2 := card_epi_eq T' T (fun C _ _ => (h C).symm) _ T rfl
  have p1 : 0 < Nat.card {g : T' →+ T' // Surjective g} :=
    Nat.card_pos_iff.2 ⟨⟨⟨AddMonoidHom.id T', surjective_id⟩⟩, inferInstance⟩
  have p2 : 0 < Nat.card {g : T →+ T // Surjective g} :=
    Nat.card_pos_iff.2 ⟨⟨⟨AddMonoidHom.id T, surjective_id⟩⟩, inferInstance⟩
  have q1 : Nonempty {f : T →+ T' // Surjective f} := by
    exact (Nat.card_pos_iff.1 (by omega)).1
  have q2 : Nonempty {f : T' →+ T // Surjective f} := by
    exact (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨⟨f, hf⟩⟩ := q1
  obtain ⟨⟨g, hg⟩⟩ := q2
  have c1 := Nat.card_le_card_of_surjective _ hf
  have c2 := Nat.card_le_card_of_surjective _ hg
  exact ⟨AddEquiv.ofBijective f (hf.bijective_of_nat_card_le c2)⟩

/-- A finitely generated abelian group is isomorphic to `ℤ^r × T` with `T` finite. -/
theorem exists_free_prod_finite (A : Type) [AddCommGroup A] [AddGroup.FG A] :
    ∃ (r : ℕ) (T : Type) (_ : AddCommGroup T) (_ : Finite T),
      Nonempty (A ≃+ (Fin r →₀ ℤ) × T) := by
  obtain ⟨n, ι, x, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  haveI : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  letI := x
  haveI : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    Finite.of_equiv (∀ i, ZMod (p i ^ e i)) (DFinsupp.equivFunOnFintype).symm
  exact ⟨n, _, inferInstance, inferInstance, ⟨φ⟩⟩

/-- Homomorphisms out of a product `X × T` correspond to pairs of homomorphisms out of the factors. -/
noncomputable def prodHomEquiv (X T C : Type) [AddCommGroup X] [AddCommGroup T] [AddCommGroup C] :
    (X × T →+ C) ≃ (X →+ C) × (T →+ C) where
  toFun f := (f.comp (AddMonoidHom.inl X T), f.comp (AddMonoidHom.inr X T))
  invFun fg := fg.1.coprod fg.2
  left_inv f := by ext <;> simp
  right_inv fg := by ext <;> simp

/-- If `A ≃+ ℤ^r × T`, then `|Hom(A, C)| = |C|^r * |Hom(T, C)|`. -/
theorem card_hom_free_prod (A T C : Type) [AddCommGroup A] [AddCommGroup T] [AddCommGroup C]
    (r : ℕ) (e : A ≃+ (Fin r →₀ ℤ) × T) :
    Nat.card (A →+ C) = Nat.card C ^ r * Nat.card (T →+ C) := by
  let e1 : (A →+ C) ≃ ((Fin r →₀ ℤ) × T →+ C) :=
    { toFun := fun f => f.comp e.symm.toAddMonoidHom
      invFun := fun g => g.comp e.toAddMonoidHom
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  let e2 : ((Fin r →₀ ℤ) →+ C) ≃ (Fin r → C) :=
    (Finsupp.liftAddHom (α := Fin r) (M := ℤ) (N := C)).symm.toEquiv.trans
      (Equiv.piCongrRight fun _ => (zmultiplesHom C).symm)
  rw [Nat.card_congr (e1.trans (prodHomEquiv _ _ _)), Nat.card_prod, Nat.card_congr e2,
    Nat.card_fun, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin]

/-- Finitely generated abelian groups with the same number of homomorphisms into every finite abelian group are isomorphic. -/
theorem addEquiv_of_card_hom_eq (A B : Type) [AddCommGroup A] [AddCommGroup B] [AddGroup.FG A]
    [AddGroup.FG B]
    (h : ∀ (C : Type) [AddCommGroup C] [Finite C], Nat.card (A →+ C) = Nat.card (B →+ C)) :
    Nonempty (A ≃+ B) := by
  obtain ⟨r, T, _, _, ⟨eA⟩⟩ := exists_free_prod_finite A
  obtain ⟨s, T', _, _, ⟨eB⟩⟩ := exists_free_prod_finite B
  have hC : ∀ (C : Type) [AddCommGroup C] [Finite C], Nat.card C ^ r * Nat.card (T →+ C) =
      Nat.card C ^ s * Nat.card (T' →+ C) := fun C _ _ => by
    rw [← card_hom_free_prod A T C r eA, ← card_hom_free_prod B T' C s eB]; exact h C
  -- ranks agree
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (Nat.card T + Nat.card T' + 1)
  haveI : Fact p.Prime := ⟨hp⟩
  have triv : ∀ (U : Type) [AddCommGroup U] [Finite U], Nat.card U < p → Nat.card (U →+ ZMod p) = 1 := by
    intro U _ _ hU
    have hpos : 0 < Nat.card U := Nat.card_pos
    have hsub : Subsingleton (U →+ ZMod p) := by
      refine ⟨fun f g => ?_⟩
      have z : ∀ f : U →+ ZMod p, f = 0 := by
        intro f; ext x
        have h0 : (Nat.card U) • x = 0 := by
          haveI := Fintype.ofFinite U
          rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
        have h1 : (Nat.card U : ZMod p) * f x = 0 := by
          rw [← nsmul_eq_mul, ← map_nsmul, h0, map_zero]
        have hne : (Nat.card U : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact fun hd => absurd (Nat.le_of_dvd hpos hd) (by omega)
        simpa using (mul_eq_zero.1 h1).resolve_left hne
      rw [z f, z g]
    exact Nat.card_unique
  have hp1 := hC (ZMod p)
  rw [triv T (by omega), triv T' (by omega), Nat.card_zmod] at hp1
  have hrs : r = s := by
    simpa using Nat.pow_right_injective hp.two_le (by simpa using hp1)
  subst hrs
  have hT : ∀ (C : Type) [AddCommGroup C] [Finite C], Nat.card (T →+ C) = Nat.card (T' →+ C) := by
    intro C _ _
    have := hC C
    have hpos : 0 < Nat.card C ^ r := pow_pos Nat.card_pos _
    exact Nat.eq_of_mul_eq_mul_left hpos this
  obtain ⟨φ⟩ := addEquiv_of_card_hom T T' hT
  exact ⟨eA.trans ((AddEquiv.refl _).prodCongr φ |>.trans eB.symm)⟩

/-! ### Bridge from profinite completions to homomorphism counts -/

open AbsoluteProfiniteRigidity in
/-- The canonical map from a group `X` to its profinite completion. -/
noncomputable def ιC (X : Type) [Group X] : X →* profiniteCompletion X :=
  (ProfiniteGrp.ProfiniteCompletion.eta (.of X)).hom

open AbsoluteProfiniteRigidity in
/-- The image of `X` in its profinite completion is dense. -/
theorem denseRange_ιC (X : Type) [Group X] : DenseRange (ιC X) :=
  ProfiniteGrp.ProfiniteCompletion.denseRange (.of X)

open AbsoluteProfiniteRigidity in
/-- Every homomorphism from `X` to a finite discrete group extends to a continuous homomorphism on the profinite completion. -/
theorem exists_lift_ιC (X : Type) [Group X] (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (ψ : X →* Q) :
    ∃ ψ' : profiniteCompletion X →* Q, Continuous ψ' ∧ ∀ x, ψ' (ιC X x) = ψ x := by
  let P : ProfiniteGrp := ProfiniteGrp.of Q
  let f : GrpCat.of X ⟶ ↧↑P.toProfinite.toTop := GrpCat.ofHom ψ
  have h := ProfiniteGrp.ProfiniteCompletion.lift_eta f
  refine ⟨(ProfiniteGrp.ProfiniteCompletion.lift f).hom.toMonoidHom,
    (ProfiniteGrp.ProfiniteCompletion.lift f).hom.continuous, fun x => ?_⟩
  have := congrArg (fun k => k.hom x) h
  exact this

open AbsoluteProfiniteRigidity in
/-- Two continuous homomorphisms from the profinite completion to a discrete group agreeing on `X` are equal. -/
theorem ιC_ext (X : Type) [Group X] (Q : Type) [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f g : profiniteCompletion X →* Q) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f (ιC X x) = g (ιC X x)) : f = g := by
  ext y
  exact congrFun (Continuous.ext_on (denseRange_ιC X) hf hg (by rintro _ ⟨x, rfl⟩; exact h x)) y

open AbsoluteProfiniteRigidity in
/-- Homomorphisms `X → Q` (`Q` finite) correspond to continuous homomorphisms `X̂ → Q`. -/
noncomputable def homContEquiv (X Q : Type) [Group X] [Group Q] [Finite Q] [TopologicalSpace Q]
    [DiscreteTopology Q] :
    (X →* Q) ≃ {g : profiniteCompletion X →* Q // Continuous g} :=
  Equiv.ofBijective (fun ψ => ⟨(exists_lift_ιC X Q ψ).choose, (exists_lift_ιC X Q ψ).choose_spec.1⟩)
    ⟨fun a b hab => by
      have ha := (exists_lift_ιC X Q a).choose_spec.2
      have hb := (exists_lift_ιC X Q b).choose_spec.2
      have := congrArg Subtype.val hab
      ext x
      rw [← ha, ← hb]
      simp only at this
      rw [this],
     fun g => ⟨g.1.comp (ιC X), Subtype.ext (ιC_ext X Q _ _
        (exists_lift_ιC X Q (g.1.comp (ιC X))).choose_spec.1 g.2
        (fun x => by
          rw [(exists_lift_ιC X Q (g.1.comp (ιC X))).choose_spec.2]; rfl))⟩⟩

open AbsoluteProfiniteRigidity in
/-- Isomorphic profinite completions give the same number of homomorphisms into any finite group. -/
theorem card_hom_eq (G H : Type) [Group G] [Group H]
    (e : profiniteCompletion G ≃ₜ* profiniteCompletion H) (Q : Type) [Group Q] [Finite Q] :
    Nat.card (G →* Q) = Nat.card (H →* Q) := by
  letI : TopologicalSpace Q := ⊥
  haveI : DiscreteTopology Q := ⟨rfl⟩
  let t : {g : profiniteCompletion G →* Q // Continuous g} ≃
      {g : profiniteCompletion H →* Q // Continuous g} :=
    { toFun := fun g => ⟨g.1.comp e.symm.toMulEquiv.toMonoidHom, g.2.comp e.symm.continuous⟩
      invFun := fun g => ⟨g.1.comp e.toMulEquiv.toMonoidHom, g.2.comp e.continuous⟩
      left_inv := fun g => by ext x; simp only [MonoidHom.comp_apply]; exact congrArg g.1 (e.symm_apply_apply x)
      right_inv := fun g => by ext x; simp only [MonoidHom.comp_apply]; exact congrArg g.1 (e.apply_symm_apply x) }
  rw [Nat.card_congr (homContEquiv G Q), Nat.card_congr t, ← Nat.card_congr (homContEquiv H Q)]

/-- Additive homomorphisms out of `Additive X` correspond to homomorphisms into `Multiplicative C`. -/
def addHomEquiv (X C : Type) [CommGroup X] [AddCommGroup C] :
    (Additive X →+ C) ≃ (X →* Multiplicative C) where
  toFun f :=
    { toFun := fun x => Multiplicative.ofAdd (f (Additive.ofMul x))
      map_one' := by simp
      map_mul' := fun x y => map_add f (Additive.ofMul x) (Additive.ofMul y) }
  invFun g :=
    { toFun := fun x => Multiplicative.toAdd (g (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => map_mul g (Additive.toMul x) (Additive.toMul y) }
  left_inv f := by ext x; rfl
  right_inv g := by ext x; rfl

open AbsoluteProfiniteRigidity in
/-- Auxiliary form of C2: topologically isomorphic profinite completions of finitely generated groups give isomorphic abelianizations. -/
theorem abelianization_equiv_aux (G H : Type) [Group G] [Group H] [Group.FG G] [Group.FG H]
    (e : profiniteCompletion G ≃ₜ* profiniteCompletion H) :
    Nonempty (Abelianization G ≃* Abelianization H) := by
  haveI : Group.FG (Abelianization G) := Group.fg_of_surjective (f := Abelianization.of)
    (fun a => Quotient.inductionOn' a fun x => ⟨x, rfl⟩)
  haveI : Group.FG (Abelianization H) := Group.fg_of_surjective (f := Abelianization.of)
    (fun a => Quotient.inductionOn' a fun x => ⟨x, rfl⟩)
  haveI : AddGroup.FG (Additive (Abelianization G)) := inferInstance
  haveI : AddGroup.FG (Additive (Abelianization H)) := inferInstance
  have key : ∀ (C : Type) [AddCommGroup C] [Finite C],
      Nat.card (Additive (Abelianization G) →+ C) = Nat.card (Additive (Abelianization H) →+ C) := by
    intro C _ _
    rw [Nat.card_congr ((addHomEquiv _ C).trans Abelianization.lift.symm),
      Nat.card_congr ((addHomEquiv _ C).trans Abelianization.lift.symm)]
    exact card_hom_eq G H e (Multiplicative C)
  obtain ⟨φ⟩ := addEquiv_of_card_hom_eq _ _ key
  exact ⟨{ toFun := fun x => Additive.toMul (φ (Additive.ofMul x))
           invFun := fun y => Additive.toMul (φ.symm (Additive.ofMul y))
           left_inv := fun x => by simp
           right_inv := fun y => by simp
           map_mul' := fun x y => map_add φ (Additive.ofMul x) (Additive.ofMul y) }⟩

end AbsoluteProfiniteRigidity.Submission

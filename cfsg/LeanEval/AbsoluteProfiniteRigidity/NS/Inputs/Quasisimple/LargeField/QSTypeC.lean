module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Core
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Sp4
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Sp4EvenCore
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSTypeA
public import CFSG.LieType.Steinberg.CentralExt.SpCentrallyClosed
public import CFSG.Adapters.TauCetiLieModels

/-!
# Quasisimple groups of type `C` over large fields (`AutCover`)

A perfect `S` with `S/Z(S) ≃* PSp_{2n}(K)` is a quotient `Φ : Sp_{2n}(K) → S` (`Sp` is centrally
closed: `sp_exists_section_of_central`); automorphisms of `S` lift to `Sp_{2n}(K)` and `sp_core`
is pushed down along `Φ`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField

open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open scoped commutatorElement

universe u

/-- `proj : Sp → PSp` has kernel the scalars, which are central. -/
theorem sp_proj_ker_le_center (n : ℕ) (K : Type) [Field K] :
    (proj n K).ker ≤ Subgroup.center (StatedSp n K) := by
  intro g hg
  exact spScalars_le_center ((QuotientGroup.eq_one_iff g).mp hg)

theorem sp_lift_hom {n : ℕ} {K : Type} [Field K] [Finite K] (hn : 2 ≤ n) (hK : 5 ≤ Nat.card K)
    {S : Type u} [Group S] (Φ : StatedSp n K →* S) (hΦ : Function.Surjective Φ)
    (hker : Φ.ker ≤ Subgroup.center (StatedSp n K)) (ψ : StatedSp n K →* S) :
    ∃ ψ' : StatedSp n K →* StatedSp n K, ∀ h, Φ (ψ' h) = ψ h := by
  let E : Subgroup (StatedSp n K × StatedSp n K) :=
    MonoidHom.eqLocus (Φ.comp (MonoidHom.fst _ _)) (ψ.comp (MonoidHom.snd _ _))
  let π : E →* StatedSp n K := (MonoidHom.snd _ _).comp E.subtype
  have hπ : Function.Surjective π := by
    intro h
    obtain ⟨g, hg⟩ := hΦ (ψ h)
    exact ⟨⟨(g, h), hg⟩, rfl⟩
  have hcen : π.ker ≤ Subgroup.center E := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hx1 : x.1.2 = 1 := hx
    have hxc : x.1.1 ∈ Subgroup.center (StatedSp n K) := by
      apply hker
      have : Φ x.1.1 = ψ x.1.2 := x.2
      rw [hx1, map_one] at this
      exact this
    apply Subtype.ext
    apply Prod.ext
    · exact Subgroup.mem_center_iff.1 hxc y.1.1
    · simp [hx1]
  obtain ⟨σ, hσ⟩ := CFSG.LieType.Steinberg.CentralExt.SpClosed.sp_exists_section_of_central hn hK hπ hcen
  refine ⟨(MonoidHom.fst _ _).comp (E.subtype.comp σ), fun h => ?_⟩
  have h1 : Φ (σ h).1.1 = ψ (σ h).1.2 := (σ h).2
  have h2 : (σ h).1.2 = h := hσ h
  rw [h2] at h1
  exact h1

theorem sp_lift_aut {n : ℕ} (hn : 2 ≤ n) {K : Type} [Field K] [Finite K] (hK : 5 ≤ Nat.card K)
    {S : Type u} [Group S] (Φ : StatedSp n K →* S) (hΦ : Function.Surjective Φ)
    (hker : Φ.ker ≤ Subgroup.center (StatedSp n K)) (β : MulAut S) :
    ∃ β' : MulAut (StatedSp n K), ∀ x, Φ (β' x) = β (Φ x) := by
  have hperf : commutator (StatedSp n K) = ⊤ :=
    (CFSG.LieType.Universal.Symplectic.isQuasisimple n K (by omega)
      (Or.inl (Or.inr (by omega)))).1.commutator_eq_top
  obtain ⟨b1, hb1⟩ := sp_lift_hom (by omega) hK Φ hΦ hker ((β : S →* S).comp Φ)
  obtain ⟨b2, hb2⟩ := sp_lift_hom (by omega) hK Φ hΦ hker (((β⁻¹ : MulAut S) : S →* S).comp Φ)
  have hdev : ∀ (c d : StatedSp n K →* StatedSp n K),
      (∀ x, Φ (c x) = Φ (d x)) → ∀ x, (d x)⁻¹ * c x ∈ Subgroup.center (StatedSp n K) := by
    intro c d h x
    apply hker
    show Φ ((d x)⁻¹ * c x) = 1
    rw [map_mul, map_inv, h x, inv_mul_cancel]
  have e1 : b1.comp b2 = MonoidHom.id _ := by
    apply central_dev_eq hperf
    apply hdev
    intro x
    simp [hb1, hb2]
  have e2 : b2.comp b1 = MonoidHom.id _ := by
    apply central_dev_eq hperf
    apply hdev
    intro x
    simp [hb1, hb2]
  have l1 : ∀ x, b2 (b1 x) = x := fun x => congrArg (fun f : _ →* _ => f x) e2
  have l2 : ∀ x, b1 (b2 x) = x := fun x => congrArg (fun f : _ →* _ => f x) e1
  exact ⟨{ toFun := b1, invFun := b2, left_inv := l1, right_inv := l2, map_mul' := map_mul b1 },
    fun x => hb1 x⟩

/-- Pushing down a cover of `Sp_{2n}(K)`: `AutCover S M` for every perfect `S` with
`S/Z(S) ≃* PSp_{2n}(K)`, from `AutCover (Sp_{2n}(K)) M`. -/
theorem qs_typeC_of_sp {n : ℕ} (hn : 2 ≤ n) {K : Type} [Field K] [Finite K] (hK5 : 5 ≤ Nat.card K)
    {M : ℕ} (hSp : AutCover (StatedSp n K) M)
    {S : Type u} [Group S] (hperf : Group.IsPerfect S)
    (e : S ⧸ Subgroup.center S ≃* StatedProj (StatedSp n K)) : AutCover S M := by
  -- the surjection `Φ : Sp → S`
  obtain ⟨Φ, hΦ, hΦe⟩ : ∃ Φ : StatedSp n K →* S, Function.Surjective Φ ∧
      ∀ g, e (QuotientGroup.mk (Φ g)) = proj n K g := by
    let π : S →* StatedProj (StatedSp n K) :=
      e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center S))
    let q := proj n K
    let E : Subgroup (S × StatedSp n K) :=
      MonoidHom.eqLocus (π.comp (MonoidHom.fst _ _)) (q.comp (MonoidHom.snd _ _))
    let p : E →* StatedSp n K := (MonoidHom.snd _ _).comp E.subtype
    have hπs : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective _)
    have hqs : Function.Surjective q := QuotientGroup.mk'_surjective _
    have hπk : ∀ s, π s = 1 ↔ s ∈ Subgroup.center S := fun s => by
      change e (QuotientGroup.mk s) = 1 ↔ _
      rw [map_eq_one_iff _ e.injective, QuotientGroup.eq_one_iff]
    have hEmem : ∀ x : E, π x.1.1 = q x.1.2 := fun x => x.2
    have hp : Function.Surjective p := by
      intro g
      obtain ⟨s, hs⟩ := hπs (q g)
      exact ⟨⟨(s, g), hs⟩, rfl⟩
    have hker : p.ker ≤ Subgroup.center E := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro y
      have hx1 : x.1.2 = 1 := hx
      have hxc : x.1.1 ∈ Subgroup.center S := by
        rw [← hπk, hEmem x, hx1, map_one]
      apply Subtype.ext
      apply Prod.ext
      · exact (Subgroup.mem_center_iff.1 hxc y.1.1)
      · simp [hx1]
    obtain ⟨σ, hσ⟩ := CFSG.LieType.Steinberg.CentralExt.SpClosed.sp_exists_section_of_central
      (by omega) hK5 hp hker
    let Φ : StatedSp n K →* S := (MonoidHom.fst _ _).comp (E.subtype.comp σ)
    have hΦ' : ∀ g, π (Φ g) = q g := fun g => by
      have h := hEmem (σ g)
      have h2 : (σ g).1.2 = g := hσ g
      rw [h2] at h
      exact h
    have hcen : ∀ s, ∃ g, ∃ z ∈ Subgroup.center S, s = Φ g * z := by
      intro s
      obtain ⟨g, hg⟩ := hqs (π s)
      refine ⟨g, (Φ g)⁻¹ * s, ?_, by simp⟩
      rw [← hπk, map_mul, map_inv, hΦ', hg, inv_mul_cancel]
    refine ⟨Φ, ?_, hΦ'⟩
    have hcomm : commutator S ≤ Φ.range := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, y, rfl⟩
      obtain ⟨g, z, hz, rfl⟩ := hcen x
      obtain ⟨g', z', hz', rfl⟩ := hcen y
      have : ⁅Φ g * z, Φ g' * z'⁆ = ⁅Φ g, Φ g'⁆ :=
        DStar.TypeA.commutatorElement_mul_central hz hz'
      rw [this, ← map_commutatorElement]
      exact ⟨_, rfl⟩
    rw [hperf.commutator_eq_top, top_le_iff] at hcomm
    exact MonoidHom.range_eq_top.1 hcomm
  have hker : Φ.ker ≤ Subgroup.center (StatedSp n K) := by
    intro g hg
    have h1 : Φ g = 1 := hg
    have := hΦe g
    rw [h1, QuotientGroup.mk_one, map_one] at this
    exact sp_proj_ker_le_center n K this.symm
  intro β
  choose β' hβ' using fun i => sp_lift_aut hn hK5 Φ hΦ hker (β i)
  obtain ⟨ã, hã⟩ := hSp β'
  refine ⟨fun i => Φ (ã i), fun g => ?_⟩
  have hcov : A.CoverSet (Set.univ : Set (StatedSp n K)) Set.univ
      (fun i => β' i * MulAut.conj (ã i)) := fun g _ => by
    obtain ⟨x, hx⟩ := hã g
    exact ⟨x, fun _ => trivial, hx⟩
  have hm := hcov.map Φ (β' := fun i => β i * MulAut.conj (Φ (ã i))) (fun i x => by
    simp [MulAut.mul_apply, MulAut.conj_apply, hβ'])
  obtain ⟨g0, hg0⟩ := hΦ g
  obtain ⟨x, -, hx⟩ := hm g ⟨g0, trivial, hg0⟩
  exact ⟨fun i => x i, hx⟩


/-- Large-field `AutCover` for every perfect `S` with `S/Z(S) ≃* PSp_{2n}(K)`. -/
theorem qs_typeC_autCover : ∃ K₀ M : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ {S : Type u} [Group S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* StatedProj (StatedSp n K)) → AutCover S M := by
  obtain ⟨K₀, M, h⟩ := C.sp_autCover
  refine ⟨max K₀ 5, M, fun n hn K _ _ hK S _ hperf e => ?_⟩
  exact qs_typeC_of_sp (by omega) ((le_max_right _ _).trans hK.le)
    (h n hn K (lt_of_le_of_lt (le_max_left _ _) hK)) hperf e

/-- The same for `Sp_4(K)`, `K` of odd characteristic. -/
theorem qs_typeC2_autCover : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K], (2 : K) ≠ 0 →
    K₀ < Nat.card K → ∀ {S : Type u} [Group S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* StatedProj (StatedSp 2 K)) → AutCover S M := by
  obtain ⟨K₀, M, h⟩ := C.sp4_autCover
  refine ⟨max K₀ 5, M, fun K _ _ h2 hK S _ hperf e => ?_⟩
  exact qs_typeC_of_sp le_rfl ((le_max_right _ _).trans hK.le)
    (h K h2 (lt_of_le_of_lt (le_max_left _ _) hK)) hperf e

open TauCeti in
/-- Bridge `d.Group ≃* PSp_{2r}(K)` for catalogue types `C r q` and `B r q` with `q` even. -/
theorem bridgeC (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower)
    (hd : d.1 = .C r q ∨ (d.1 = .B r q ∧ (r = 2 ∨ q.p = 2))) (hr : 2 ≤ r) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = d.fieldOrder ∧
      Nonempty (d.Group ≃* StatedProj (StatedSp r K)) := by
  obtain ⟨d, hv⟩ := d
  simp only at hd
  rcases hd with rfl | ⟨rfl, hp⟩
  · have hm := CFSG.Models.lieModel_C r q hv (MulEquiv.refl _)
    rcases hm.2 with ⟨-, K, _, _, hK, ⟨φ⟩⟩ | ⟨h0, -⟩
    · refine ⟨K, inferInstance, inferInstance, ?_, ⟨φ⟩⟩
      rw [hK]
      simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_C, PrimePower.card_def]
    · omega
  · have hm := CFSG.Models.lieModel_B r q hv (MulEquiv.refl _)
    rcases hm with hm | hm
    · rcases hm.2 with ⟨-, K, _, _, hK, ⟨φ⟩⟩ | ⟨h0, -⟩
      · refine ⟨K, inferInstance, inferInstance, ?_, ⟨φ⟩⟩
        rw [hK]
        simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_B, PrimePower.card_def]
      · omega
    · exfalso
      have h1 := hm.1.2.2.1
      have h2 := hm.1.2.2.2
      omega

/-- `AutCover` is monotone in the number of factors. -/
theorem autCover_mono {S : Type u} [Group S] {M M' : ℕ} (h : AutCover S M) (hM : M ≤ M') :
    AutCover S M' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  intro β
  obtain ⟨a₁, ha₁⟩ := h (fun i => β (Fin.castAdd d i))
  refine ⟨Fin.append a₁ (fun _ => 1), fun g => ?_⟩
  have hcov : A.CoverSet (Set.univ : Set S) Set.univ
      (fun i => β (Fin.castAdd d i) * MulAut.conj (a₁ i)) := fun g _ => by
    obtain ⟨x, hx⟩ := ha₁ g
    exact ⟨x, fun _ => trivial, hx⟩
  have hp := hcov.pad (Set.mem_univ 1)
    (fun j : Fin d => β (Fin.natAdd M j) * MulAut.conj (1 : S))
  have hfun : (fun i : Fin (M + d) => β i * MulAut.conj (Fin.append a₁ (fun _ => (1 : S)) i)) =
      Fin.append (fun i => β (Fin.castAdd d i) * MulAut.conj (a₁ i))
        (fun j : Fin d => β (Fin.natAdd M j) * MulAut.conj (1 : S)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  obtain ⟨x, -, hx⟩ := hp g (Set.mem_univ g)
  rw [← hfun] at hx
  exact ⟨x, hx⟩

/-- The same for `Sp_4(2^f)`. -/
theorem qs_typeC2_even_autCover : ∃ K₀ M : ℕ, ∀ (K : Type) [Field K] [Finite K] [CharP K 2],
    K₀ < Nat.card K → ∀ {S : Type u} [Group S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* StatedProj (StatedSp 2 K)) → AutCover S M := by
  obtain ⟨K₀, M, h⟩ := C.sp4_autCover_even
  refine ⟨max K₀ 5, M, fun K _ _ _ hK S _ hperf e => ?_⟩
  exact qs_typeC_of_sp le_rfl ((le_max_right _ _).trans hK.le)
    (h K (lt_of_le_of_lt (le_max_left _ _) hK)) hperf e

open TauCeti in
/-- Catalogue form: `d.1 = .C r q`, or `.B r q` with `q` even, `r ≥ 3`. -/
theorem qs_typeC_catalog_autCover : ∃ K₀ M : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    (d.1 = .C r q ∨ (d.1 = .B r q ∧ q.p = 2)) → 3 ≤ r → K₀ < d.fieldOrder →
    ∀ {S : Type u} [Group S], Group.IsPerfect S → (S ⧸ Subgroup.center S ≃* d.Group) →
    AutCover S M := by
  obtain ⟨K₀, M, h⟩ := qs_typeC_autCover.{u}
  refine ⟨K₀, M, fun d r q hd hr hK S _ hperf e => ?_⟩
  obtain ⟨K, _, _, hKc, ⟨f⟩⟩ := bridgeC d r q (hd.imp id (fun h => ⟨h.1, Or.inr h.2⟩)) (by omega)
  exact h r hr K (by rw [hKc]; exact hK) hperf (e.trans f)

open TauCeti in
/-- `Sp_4`: `d.1 = .C 2 q` or `.B 2 q`, any `q`. -/
theorem qs_typeC2_catalog_autCover : ∃ K₀ M : ℕ, ∀ (d : ValidLieTypeIndex) (q : PrimePower),
    (d.1 = .C 2 q ∨ d.1 = .B 2 q) → K₀ < d.fieldOrder →
    ∀ {S : Type u} [Group S], Group.IsPerfect S → (S ⧸ Subgroup.center S ≃* d.Group) →
    AutCover S M := by
  obtain ⟨K₁, M₁, h₁⟩ := qs_typeC2_autCover.{u}
  obtain ⟨K₂, M₂, h₂⟩ := qs_typeC2_even_autCover.{u}
  refine ⟨max K₁ K₂, M₁ + M₂, fun d q hd hK S _ hperf e => ?_⟩
  obtain ⟨K, _, _, hKc, ⟨f⟩⟩ := bridgeC d 2 q
    (hd.imp id (fun h => ⟨h, Or.inl rfl⟩)) le_rfl
  have hfo : d.fieldOrder = q.p ^ q.exponent := by
    obtain ⟨d, hv⟩ := d
    simp only at hd ⊢
    rcases hd with rfl | rfl <;>
      simp [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_C, LieTypeIndex.fieldOrder_B,
        PrimePower.card_def]
  by_cases hp : q.p = 2
  · haveI : CharP K 2 := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic Nat.prime_two q.exponent_pos
      (by rw [hKc, hfo, hp])
    exact autCover_mono (h₂ K (by rw [hKc]; exact lt_of_le_of_lt (le_max_right _ _) hK) hperf
      (e.trans f)) (by omega)
  · have h2 : (2 : K) ≠ 0 := by
      intro h0
      haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h0
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      haveI := Fintype.ofFinite K
      obtain ⟨m, -, hm⟩ := FiniteField.card K 2
      have h1 : q.p ∣ 2 ^ (m : ℕ) := by
        rw [← hm, ← Nat.card_eq_fintype_card, hKc, hfo]
        exact dvd_pow_self _ q.exponent_pos.ne'
      have h3 : q.p ∣ 2 := q.prime_p.dvd_of_dvd_pow h1
      exact hp ((Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).mp h3)
    exact autCover_mono (h₁ K h2 (by rw [hKc]; exact lt_of_le_of_lt (le_max_left _ _) hK) hperf
      (e.trans f)) (by omega)

end NikolovSegal.Quasisimple.LargeField

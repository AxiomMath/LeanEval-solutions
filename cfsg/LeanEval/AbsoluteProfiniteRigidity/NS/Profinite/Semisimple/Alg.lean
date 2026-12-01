module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.AlmostSimple
public import LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.Basics
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Algebraic parts of the semisimple step (node R6)

Pure group theory (no topology): `Fintype`-indexed forms of R6a-3/4, the local data attached to an
almost simple quotient, and the "product of powers" lemma.
-/

public section

namespace NikolovSegal

universe u

variable {G : Type u} [Group G]

lemma map_prodFin_ss {M N : Type*} [Group M] [Group N] (f : M →* N) {n : ℕ} (x : Fin n → M) :
    f (prodFin x) = prodFin (fun k => f (x k)) := by
  unfold prodFin
  rw [map_list_prod, List.map_ofFn]; rfl

lemma prodFin_mem (K : Subgroup G) {n : ℕ} (x : Fin n → G) (hx : ∀ k, x k ∈ K) :
    prodFin x ∈ K := by
  apply K.list_prod_mem
  intro y hy
  rw [List.mem_ofFn] at hy
  obtain ⟨k, rfl⟩ := hy
  exact hx k

theorem ASQ.exists_mem_of_forall_fintype {ι : Type*} [Fintype ι] {T K : ι → Subgroup G}
    (h : ∀ i, ASQ (T i) (K i)) (hinj : Function.Injective T) (E : Subgroup G) [E.Normal]
    (hE : ∀ i, E ≤ K i ∧ E ⊔ T i = K i) (s : ι → G) (hs : ∀ i, s i ∈ K i) :
    ∃ x ∈ E, ∀ i, x⁻¹ * s i ∈ T i := by
  let e := Fintype.equivFin ι
  obtain ⟨x, hx, h2⟩ := ASQ.exists_mem_of_forall (T := fun j => T (e.symm j))
    (K := fun j => K (e.symm j)) (fun j => h _) (hinj.comp e.symm.injective) E
    (fun j => hE _) (fun j => s (e.symm j)) (fun j => hs _)
  exact ⟨x, hx, fun i => by simpa using h2 (e i)⟩

theorem ASQ.exists_eq_of_iInf_le_fintype {ι : Type*} [Fintype ι] {T K : ι → Subgroup G}
    (h : ∀ i, ASQ (T i) (K i)) {T₀ K₀ : Subgroup G} (h₀ : ASQ T₀ K₀) (ℓ : ℕ)
    (hℓ : ∀ i, derivedSeries G ℓ ≤ K i) (hle : (⨅ i, T i) ≤ T₀) : ∃ i, T i = T₀ := by
  let e := Fintype.equivFin ι
  have : ⨅ j, T (e.symm j) = ⨅ i, T i := Equiv.iInf_comp e.symm
  obtain ⟨j, hj⟩ := ASQ.exists_eq_of_iInf_le (T := fun j => T (e.symm j))
    (K := fun j => K (e.symm j)) (fun j => h _) h₀ ℓ (fun j => hℓ _) (this ▸ hle)
  exact ⟨_, hj⟩

/-- Local data attached to an almost simple quotient `G ⧸ T` (finite index). -/
theorem exists_K {ℓ q B h : ℕ}
    (hℓ : ∀ (A : Type u) [Group A] [Finite A] (S : Subgroup A), S.Normal → IsSimpleGroup S →
      ¬ IsMulCommutative S → Subgroup.centralizer (S : Set A) = ⊥ → derivedSeries A ℓ ≤ S)
    (hP : ∀ (S : Type u) [Group S] [Finite S], IsSimpleGroup S → ¬ IsMulCommutative S →
      B < Nat.card S → ∀ s : S, ∃ x : Fin h → S, s = prodFin fun k => x k ^ q)
    {T : Subgroup G} (hT : IsAlmostSimpleQuot T) (hfin : T.index ≠ 0) :
    ∃ K : Subgroup G, ASQ T K ∧ derivedSeries G ℓ ≤ K ∧
      (B.factorial < T.index → ∀ s ∈ K, ∃ y : Fin h → G, (∀ k, y k ∈ K) ∧
        (prodFin fun k => y k ^ q)⁻¹ * s ∈ T) := by
  obtain ⟨hN, S, hSn, hSs, hSnc, hSc, hasq⟩ := exists_asq_of_isAlmostSimpleQuot hT
  haveI := hN
  haveI : T.FiniteIndex := ⟨hfin⟩
  haveI : Finite (G ⧸ T) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨_, hasq, ?_, ?_⟩
  · intro x hx
    have h1 := map_derivedSeries_le_derivedSeries (f := QuotientGroup.mk' T) (n := ℓ)
    have h2 := hℓ (G ⧸ T) S hSn hSs hSnc hSc
    exact h2 (h1 (Subgroup.mem_map_of_mem _ hx))
  · intro hbig s hs
    have hcard : Nat.card (G ⧸ T) ≤ (Nat.card S).factorial := by
      classical
      haveI := Fintype.ofFinite S
      have hp : Nat.card (Equiv.Perm S) = (Nat.card S).factorial := by
        rw [Nat.card_eq_fintype_card (α := Equiv.Perm S), Fintype.card_perm, ← Nat.card_eq_fintype_card]
      rw [← hp]
      let φ : (G ⧸ T) →* Equiv.Perm S := (MulAut.toPerm S).comp MulAut.conjNormal
      refine Nat.card_le_card_of_injective φ ?_
      rw [injective_iff_map_eq_one]
      intro a ha
      have : a ∈ Subgroup.centralizer (S : Set (G ⧸ T)) := by
        rw [Subgroup.mem_centralizer_iff]
        intro s hs
        have h2 : a * s * a⁻¹ = s :=
          congrArg Subtype.val (show φ a ⟨s, hs⟩ = (1 : Equiv.Perm S) ⟨s, hs⟩ from by rw [ha])
        rw [mul_inv_eq_iff_eq_mul] at h2
        exact h2.symm
      rw [hSc] at this
      simpa using this
    have hlt : B < Nat.card S := by
      by_contra hc
      push Not at hc
      have := Nat.factorial_le hc
      exact absurd hbig (not_lt.2 (hcard.trans this))
    obtain ⟨x, hx⟩ := hP S hSs hSnc hlt ⟨(s : G ⧸ T), hs⟩
    have hlift : ∀ k, ∃ y : G, (y : G ⧸ T) = (x k : G ⧸ T) := fun k => QuotientGroup.mk_surjective _
    choose y hy using hlift
    refine ⟨y, fun k => ?_, ?_⟩
    · show (y k : G ⧸ T) ∈ S
      rw [hy]; exact (x k).2
    · rw [← QuotientGroup.eq_one_iff]
      have e1 : QuotientGroup.mk' T (prodFin fun k => y k ^ q) = QuotientGroup.mk' T s := by
        rw [map_prodFin_ss]
        have := congrArg S.subtype hx
        rw [map_prodFin_ss] at this
        simp only [QuotientGroup.mk'_apply, map_pow, hy]
        simpa using this.symm
      have : ((prodFin fun k => y k ^ q)⁻¹ * s : G) = (QuotientGroup.mk' T) ((prodFin fun k => y k ^ q)⁻¹ * s) := rfl
      simp only [QuotientGroup.mk'_apply] at e1
      simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e1]

/-- Product-of-powers lemma: if `g` lies in every `K i` and each `K i ⧸ T i` has the
power-width property, then `g ≡ ∏ x_k ^ q (mod T i)` for a single tuple `x` in `E`. -/
theorem exists_prod_pow {ι : Type*} [Fintype ι] {T K : ι → Subgroup G} {q h : ℕ}
    (hA : ∀ i, ASQ (T i) (K i)) (hinj : Function.Injective T) (E : Subgroup G) [E.Normal]
    (hE : ∀ i, E ≤ K i ∧ E ⊔ T i = K i)
    (hpow : ∀ i, ∀ s ∈ K i, ∃ y : Fin h → G, (∀ k, y k ∈ K i) ∧
      (prodFin fun k => y k ^ q)⁻¹ * s ∈ T i)
    {g : G} (hg : ∀ i, g ∈ K i) :
    ∃ x : Fin h → G, (∀ k, x k ∈ E) ∧ ∀ i, (prodFin fun k => x k ^ q)⁻¹ * g ∈ T i := by
  choose y hyK hy using fun i => hpow i g (hg i)
  have : ∀ k, ∃ x ∈ E, ∀ i, x⁻¹ * y i k ∈ T i := fun k =>
    ASQ.exists_mem_of_forall_fintype hA hinj E hE (fun i => y i k) (fun i => hyK i k)
  choose x hxE hx using this
  refine ⟨x, hxE, fun i => ?_⟩
  haveI := (hA i).normal_T
  have e : QuotientGroup.mk' (T i) (prodFin fun k => x k ^ q) =
      QuotientGroup.mk' (T i) (prodFin fun k => y i k ^ q) := by
    rw [map_prodFin_ss, map_prodFin_ss]
    congr 1; funext k
    have : ((x k : G) : G ⧸ T i) = (y i k : G ⧸ T i) := QuotientGroup.eq.2 (hx k i)
    simp only [map_pow, QuotientGroup.mk'_apply, this]
  have e' := QuotientGroup.eq.1 e
  have := (T i).mul_mem e' (hy i)
  simpa [mul_assoc] using this

/-- Step 2 of R6: for a big `T`, `(D ⊓ W) ⊔ T = K`. -/
theorem ASQ.inf_sup_eq {T K D W : Subgroup G} (h : ASQ T K) (ℓ : ℕ)
    (hℓ : derivedSeries G ℓ ≤ D) (hD : D ≤ K) [D.Normal] [W.Normal] (hWT : ¬ W ≤ T) :
    (D ⊓ W) ⊔ T = K := by
  haveI := h.normal_T
  have hDK : K ≤ D ⊔ T := by
    rcases h.minimal (D ⊔ T) inferInstance le_sup_right with h1 | h1
    · exact absurd (hℓ.trans (le_sup_left.trans h1.le)) (h.not_derivedSeries_le ℓ)
    · exact h1
  have hWK : K ≤ W ⊔ T := by
    rcases h.minimal (W ⊔ T) inferInstance le_sup_right with h1 | h1
    · exact absurd (le_sup_left.trans h1.le) hWT
    · exact h1
  have hEK : (D ⊓ W) ⊔ T ≤ K := sup_le (inf_le_left.trans hD) h.le
  rcases h.minimal ((D ⊓ W) ⊔ T) inferInstance le_sup_right with h1 | h1
  · exfalso
    refine h.false_of_comm hDK hWK (fun a ha b hb => ?_)
    exact (le_sup_left.trans h1.le) (comm_mem_inf ha hb)
  · exact le_antisymm hEK h1

/-- A non-abelian simple group has no trivial term of its derived series. -/
theorem derivedSeries_ne_bot_of_simple {Q : Type*} [Group Q] [IsSimpleGroup Q]
    (hna : ¬ IsMulCommutative Q) (n : ℕ) : derivedSeries Q n ≠ ⊥ := by
  intro hb
  apply hna
  refine ⟨⟨fun (a b : Q) => ?_⟩⟩
  cases n with
  | zero =>
    have : (a : Q) ∈ (⊥ : Subgroup Q) := by rw [← hb]; trivial
    have h2 : (b : Q) ∈ (⊥ : Subgroup Q) := by rw [← hb]; trivial
    rw [Subgroup.mem_bot] at this h2
    simp [this, h2]
  | succ n =>
    rw [IsSimpleGroup.derivedSeries_succ] at hb
    have : a * b * a⁻¹ * b⁻¹ ∈ commutator Q := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hb, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact this

/-- Step 1 of R6: `L ⊔ D = ⊤`. -/
theorem sup_eq_top_of_simple {L D : Subgroup G} [L.Normal] [D.Normal]
    (hs : IsSimpleGroup (G ⧸ L)) (hna : ¬ IsMulCommutative (G ⧸ L)) (ℓ : ℕ)
    (hℓ : derivedSeries G ℓ ≤ D) : L ⊔ D = ⊤ := by
  have hN : ((L ⊔ D).map (QuotientGroup.mk' L)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective L)
  haveI := hN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((L ⊔ D).map (QuotientGroup.mk' L)) with h1 | h1
  · exfalso
    have hle : L ⊔ D ≤ L := by
      have := (Subgroup.map_eq_bot_iff _).1 h1
      rwa [QuotientGroup.ker_mk'] at this
    have hd : derivedSeries G ℓ ≤ (QuotientGroup.mk' L).ker := by
      rw [QuotientGroup.ker_mk']; exact hℓ.trans (le_sup_right.trans hle)
    apply derivedSeries_ne_bot_of_simple hna ℓ
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective L)]
    exact (Subgroup.map_eq_bot_iff _).2 hd
  · rw [eq_top_iff]
    intro g _
    have : QuotientGroup.mk' L g ∈ (L ⊔ D).map (QuotientGroup.mk' L) := by rw [h1]; trivial
    obtain ⟨x, hx, hxg⟩ := this
    have : x⁻¹ * g ∈ L := QuotientGroup.eq.1 hxg
    simpa using (L ⊔ D).mul_mem hx (Subgroup.mem_sup_left this)

end NikolovSegal

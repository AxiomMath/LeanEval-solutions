module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Scheme
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.Normalizer
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.NoRegular
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EngineDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Cases

/-!
# Natural schemes: the class count (see `Scheme.lean`)
-/

@[expose] public section

namespace NikolovSegal.MS

open NikolovSegal.RelComm

universe u v

section Transport

variable {G H : Type*} [Group G] [Group H]

/-- Pulling a `SimpleProdIn` back along an injective homomorphism. -/
theorem ONS.SimpleProdIn.comap {φ : H →* G} (hφ : Function.Injective φ) {M N : Subgroup G}
    {m : ℕ} {T : Fin m → Subgroup G} (h : ONS.SimpleProdIn M N m T) (hN : N ≤ φ.range) :
    ONS.SimpleProdIn (M.comap φ) (N.comap φ) m (fun i => (T i).comap φ) := by
  have hT : ∀ i, T i ≤ φ.range := fun i => (h.le i).trans hN
  have hmap : ∀ i, ((T i).comap φ).map φ = T i := fun i => Subgroup.map_comap_eq_self (hT i)
  have hc : ∀ K : Subgroup G, K ≤ φ.range → Nat.card (K.comap φ) = Nat.card K := fun K hK => by
    rw [← Subgroup.card_map_of_injective hφ, Subgroup.map_comap_eq_self hK]
  refine ⟨fun i => Subgroup.comap_mono (h.le i), fun i => ?_, fun i hcm => ?_,
    fun i j hij a ha b hb => ?_, ?_, ?_, fun x hx i => ?_⟩
  · haveI := h.simple i
    exact ((Subgroup.equivMapOfInjective ((T i).comap φ) φ hφ).trans
      (MulEquiv.subgroupCongr (hmap i))).isSimpleGroup
  · apply h.nonab i
    refine ⟨⟨fun a b => ?_⟩⟩
    have mem : ∀ c : T i, ∃ c1 ∈ (T i).comap φ, φ c1 = c := fun c =>
      Subgroup.mem_map.mp (show (c : G) ∈ ((T i).comap φ).map φ by rw [hmap i]; exact c.2)
    obtain ⟨a1, ha1, ha⟩ := mem a
    obtain ⟨b1, hb1, hb⟩ := mem b
    apply Subtype.ext
    show (a : G) * b = b * a
    rw [← ha, ← hb, ← map_mul, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hcm.is_comm.comm ⟨a1, ha1⟩ ⟨b1, hb1⟩)
  · exact hφ (by simpa using h.comm i j hij (φ a) ha (φ b) hb)
  · apply Subgroup.map_injective hφ
    rw [Subgroup.map_iSup, Subgroup.map_comap_eq_self hN]
    simp only [hmap]
    exact h.sup
  · rw [hc N hN, h.card]
    exact Finset.prod_congr rfl fun i _ => (hc _ (hT i)).symm
  · obtain ⟨j, hj⟩ := h.conj (φ x) hx i
    refine ⟨j, Subgroup.map_injective hφ ?_⟩
    have : ((Subgroup.map (MulAut.conj x).toMonoidHom ((T i).comap φ))).map φ =
        (((T i).comap φ).map φ).map (MulAut.conj (φ x)).toMonoidHom := by
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1
      ext y
      simp
    rw [this, hmap i, hmap j]
    exact hj

/-- Normalisers of conjugates. -/
theorem mem_normalizer_map_conj_iff (K : Subgroup G) (g x : G) :
    x ∈ Subgroup.normalizer ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) ↔
      g⁻¹ * x * g ∈ Subgroup.normalizer (K : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  symm
  refine (MulAut.conj g).toEquiv.forall_congr (fun n => ?_)
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply, MulAut.conj_apply]
  have e1 : g⁻¹ * (g * n * g⁻¹) * g = n := by group
  rw [e1]
  refine iff_congr Iff.rfl ?_
  have : g⁻¹ * (x * (g * n * g⁻¹) * x⁻¹) * g = g⁻¹ * x * g * n * (g⁻¹ * x * g)⁻¹ := by group
  rw [this]

/-- A map into `G` whose range contains `N`: pullback of a minimal normal subgroup. -/
theorem isCharSimpleSub_comap {S : Type v} [Group S] {A : Type u} [Group A] [Finite A]
    {M L : Subgroup A} (φ : S →* A) (hφ : Function.Injective φ)
    (hLmin : ONS.IsMinNormalIn L M) (hLφ : L ≤ φ.range)
    (hcase : ¬ IsMulCommutative L ∨
      (IsMulCommutative L ∧ ∃ r : ℕ, r.Prime ∧ ∀ x ∈ L, x ^ r = 1)) :
    IsCharSimpleSub (L.comap φ) := by
  refine ⟨fun h => hLmin.2.1 ?_, ?_⟩
  · rw [← Subgroup.map_comap_eq_self hLφ, h, Subgroup.map_bot]
  by_cases hc : IsMulCommutative L
  · obtain ⟨-, r, hr, hx⟩ := hcase.resolve_left (not_not.mpr hc)
    refine Or.inl ⟨⟨⟨fun a b => ?_⟩⟩, r, hr, fun x hx' => ?_⟩
    · apply Subtype.ext
      apply hφ
      show φ ((a : S) * b) = φ ((b : S) * a)
      rw [map_mul, map_mul]
      exact congrArg Subtype.val (hc.is_comm.comm ⟨φ a, a.2⟩ ⟨φ b, b.2⟩)
    · apply hφ
      rw [map_pow, map_one]
      exact hx _ hx'
  · obtain ⟨m, T, hm, hsp⟩ := ONS.exists_simpleProdIn hLmin hc
    have hsp' : ONS.SimpleProdIn L L m T := { hsp with conj := fun x hx i => hsp.conj x (hLmin.1 hx) i }
    exact Or.inr ⟨m, fun i => (T i).comap φ, hm, ONS.SimpleProdIn.comap hφ hsp' hLφ⟩

end Transport

/-- **Scheme count.**  See the module docstring.  `hO` gives solubility of `A / S'`. -/
theorem classBoundConst_of_scheme (hO : NikolovSegal.OutDerivedBound.{u}) {S : Type v} [Group S]
    [Finite S] (hS : IsSimpleGroup S) (hnab : ¬ IsMulCommutative S) {B : ℕ}
    (h : HasScheme {L : Subgroup S | IsCharSimpleSub L ∧ L ≠ ⊤} B) :
    ClassBoundConst.{u} ((MulAut.conj (G := S)).range.index * B) S := by
  classical
  obtain ⟨X, hX1, hX2, R, hR, hX3⟩ := h
  intro A _ _ S' hS' ⟨e⟩
  obtain ⟨ℓ, hℓ⟩ := hO
  have hsol : ∃ l : ℕ, derivedSeries A l ≤ S' :=
    ⟨ℓ, hℓ A S' hS'.1 hS'.2.1 hS'.2.2.1 hS'.2.2.2⟩
  haveI : S'.Normal := hS'.1
  let φ : S →* A := S'.subtype.comp e.symm.toMonoidHom
  have hφ : Function.Injective φ := S'.subtype_injective.comp e.symm.injective
  have hφr : φ.range = S' := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e.symm y).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp [φ]⟩
  let I := (MulAut.conj (G := S)).range
  let T : MulAut S ⧸ I → MulAut S := fun q => q.out
  let fR : R × (MulAut S ⧸ I) → Subgroup A := fun p =>
    Subgroup.normalizer (((p.1.1.map (T p.2).toMonoidHom).map φ : Subgroup A) : Set A)
  refine ⟨Set.range fR, ?_, ?_⟩
  · calc Nat.card (Set.range fR) ≤ Nat.card (R × (MulAut S ⧸ I)) :=
          Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
      _ = Nat.card R * I.index := by rw [Nat.card_prod]; rfl
      _ ≤ B * I.index := Nat.mul_le_mul_right _ hR
      _ = I.index * B := mul_comm _ _
  intro M ⟨hMc, hMS⟩
  obtain ⟨L, hLmin, hLS, hcase⟩ :=
    LieC.exists_minNormal_of_mem_fam hS' hsol (t := M.index) ⟨hMc, hMS, rfl⟩
  have hLφ : L ≤ φ.range := hφr ▸ hLS
  have hLM : L ≤ M := hLmin.1
  have hchar := isCharSimpleSub_comap φ hφ hLmin hLφ hcase
  have hLtop : L.comap φ ≠ ⊤ := by
    intro htop
    have : L = S' := by
      rw [← Subgroup.map_comap_eq_self hLφ, htop, ← MonoidHom.range_eq_map, hφr]
    rw [this] at hLM
    rw [sup_eq_left.mpr hLM] at hMS
    exact hMc.1 hMS
  have hLD : L.comap φ ∈ {L : Subgroup S | IsCharSimpleSub L ∧ L ≠ ⊤} := ⟨hchar, hLtop⟩
  obtain ⟨hLY, hYtop⟩ := hX1 _ hLD
  set Y := X (L.comap φ) with hYdef
  -- the conjugation action of `A` on `S`
  let α : A → MulAut S := fun m => (e.symm.trans (MulAut.conjNormal m)).trans e
  have hα : ∀ m y, φ (α m y) = m * φ y * m⁻¹ := fun m y => by
    simp [α, φ, MulAut.conjNormal_apply]
  have hLn : ∀ m ∈ M, ∀ x ∈ L, m * x * m⁻¹ ∈ L := fun m hm x hx =>
    hLmin.2.2.1.conj_mem ⟨x, hLM hx⟩ hx ⟨m, hm⟩
  have hαL : ∀ m ∈ M, (L.comap φ).map (α m).toMonoidHom = L.comap φ := by
    intro m hm
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨y, hy, rfl⟩
      show φ ((α m) y) ∈ L
      rw [hα]
      exact hLn m hm _ hy
    · rw [Subgroup.card_map_of_injective (α m).injective]
  have hY : ∀ m ∈ M, Y.map (α m).toMonoidHom = Y := fun m hm => hX2 (α m) _ hLD (hαL m hm)
  set X' : Subgroup A := Y.map φ with hX'
  have hX'le : X' ≤ S' := hφr ▸ Subgroup.map_le_range φ Y
  have hLX' : L ≤ X' := by
    rw [← Subgroup.map_comap_eq_self hLφ]
    exact Subgroup.map_mono hLY
  have hX'bot : X' ≠ ⊥ := fun h0 => hLmin.2.1 (le_bot_iff.mp (h0 ▸ hLX'))
  have hX'S : X' ≠ S' := by
    intro h0
    apply hYtop
    rw [eq_top_iff]
    intro y _
    have : φ y ∈ X' := by rw [h0]; exact (e.symm y).2
    obtain ⟨z, hz, hzy⟩ := this
    exact hφ hzy ▸ hz
  have hMX' : M ≤ Subgroup.normalizer (X' : Set A) := by
    have key : ∀ m ∈ M, ∀ x ∈ X', m * x * m⁻¹ ∈ X' := by
      intro m hm x hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [← hα]
      refine ⟨α m y, ?_, rfl⟩
      rw [← hY m hm]
      exact Subgroup.mem_map_of_mem _ hy
    intro m hm
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨key m hm x, fun hx => ?_⟩
    have := key m⁻¹ (M.inv_mem hm) _ hx
    simpa [mul_assoc] using this
  have hMeq := LieC.eq_normalizer_of_le hS' hMc hX'le hX'bot hX'S hMX'
  obtain ⟨r, hr, α0, hα0⟩ := hX3 _ hLD
  have hq : (QuotientGroup.mk (T (QuotientGroup.mk α0)) : MulAut S ⧸ I) = QuotientGroup.mk α0 :=
    QuotientGroup.out_eq' _
  obtain ⟨s, hs⟩ := (QuotientGroup.eq.mp hq)
  set c := T (QuotientGroup.mk α0) with hc
  have hα0c : ∀ x, α0 x = (MulAut.conj (c s)) (c x) := by
    intro x
    have : α0 = c * MulAut.conj s := by
      rw [hs]; group
    rw [this]
    simp [MulAut.conj_apply]
  refine ⟨_, ⟨(⟨r, hr⟩, QuotientGroup.mk α0), rfl⟩, φ (c s), ?_⟩
  have hX'eq : X' = (((r.map c.toMonoidHom).map φ)).map (MulAut.conj (φ (c s))).toMonoidHom := by
    have hYr : Y = r.map α0.toMonoidHom := hα0.symm
    rw [hX', hYr, Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext y
    simp [hα0c]
  rw [hMeq, hX'eq]
  ext x
  rw [mem_normalizer_map_conj_iff, Subgroup.mem_map_equiv]
  rfl

end NikolovSegal.MS

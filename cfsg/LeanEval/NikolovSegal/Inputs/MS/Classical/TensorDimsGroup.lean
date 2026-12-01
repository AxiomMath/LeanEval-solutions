module

public import LeanEval.NikolovSegal.Inputs.MS.Classical.PSL
public import LeanEval.NikolovSegal.Inputs.MS.Classical.RepIndep
public import LeanEval.NikolovSegal.Inputs.MS.Classical.AbsIrredIso
public import LeanEval.NikolovSegal.Inputs.MS.Classical.TensorDims

/-!
# Tensor decomposition of a product of simple groups inside `PSL_n(K)`: group-theoretic part

For `L = T₁ × ⋯ × T_m ≤ PSL_n(K)` with absolutely irreducible lift, the commutator subgroups
`P_i = ⁅Q_i, Q_i⁆` of the preimages `Q_i` of `T_i` commute in `SL_n(K)`; combining with
`TensorDims.exists_matrix_dims` gives dimensions `d i` with `∏ d i ≤ n` and embeddings
`T i ↪ PGL_{d i}(K)`.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.TensorDimsGroup

open scoped commutatorElement

section Generic

/-- Two homomorphisms from `P` with the same kernel, the first surjective, give an injective
homomorphism from the target of the first. -/
theorem exists_injective_of_ker_eq {P T Q : Type*} [Group P] [Group T] [Group Q] (π : P →* T)
    (hπ : Function.Surjective π) (ρ : P →* Q) (h : π.ker = ρ.ker) :
    ∃ f : T →* Q, Function.Injective f := by
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let g : P ⧸ π.ker →* Q := QuotientGroup.lift π.ker ρ h.le
  refine ⟨g.comp e.symm.toMonoidHom, ?_⟩
  rw [injective_iff_map_eq_one]
  intro t ht
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e.symm t)
  have h1 : ρ x = 1 := by
    have : g (e.symm t) = 1 := ht
    rwa [← hx] at this
  have hx' : x ∈ π.ker := by rw [h]; exact h1
  have : (QuotientGroup.mk x : P ⧸ π.ker) = 1 := (QuotientGroup.eq_one_iff x).2 hx'
  rw [hx] at this
  exact (e.symm.map_eq_one_iff).1 this

/-- `⁅T, T⁆ = T` for a simple non-abelian subgroup `T`. -/
theorem commutator_self_eq {G : Type*} [Group G] (T : Subgroup G) [IsSimpleGroup T]
    (hT : ¬ ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) : ⁅T, T⁆ = T := by
  have h1 : (⁅(⊤ : Subgroup T), ⊤⁆ : Subgroup T).map T.subtype = ⁅T, T⁆ := by
    rw [Subgroup.map_commutator]; simp only [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have h2 : commutator T = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator T) with h | h
    · exfalso
      refine hT fun a ha b hb => ?_
      have : ⁅(⟨a, ha⟩ : T), ⟨b, hb⟩⁆ ∈ commutator T := Subgroup.commutator_mem_commutator trivial trivial
      rw [h] at this
      have h3 := congrArg Subtype.val ((Subgroup.mem_bot).1 this)
      rw [commutatorElement_def] at h3
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one] at h3
      exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h3)
    · exact h
  rw [← h1]
  change (commutator T).map T.subtype = T
  rw [h2]; simp only [← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem commutator_central_mul_left {G : Type*} [Group G] (a b : G) {z : G}
    (hz : z ∈ Subgroup.center G) : ⁅z * a, b⁆ = ⁅a, b⁆ := by
  have hc : Commute z (a * b * a⁻¹) := (Subgroup.mem_center_iff.1 hz _).symm
  have : ⁅z * a, b⁆ = (z * (a * b * a⁻¹) * z⁻¹) * b⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [this, hc.mul_inv_cancel]
  simp [commutatorElement_def]

theorem commutator_central_mul_right {G : Type*} [Group G] (a b : G) {w : G}
    (hw : w ∈ Subgroup.center G) : ⁅a, w * b⁆ = ⁅a, b⁆ := by
  have hc : Commute w (a * b * a⁻¹ * b⁻¹) := (Subgroup.mem_center_iff.1 hw _).symm
  have hc' : Commute a w := (Subgroup.mem_center_iff.1 hw _)
  have : ⁅a, w * b⁆ = (a * w * a⁻¹) * (a * b * a⁻¹ * b⁻¹) * w⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [this, hc'.mul_inv_cancel, hc.mul_inv_cancel]
  simp [commutatorElement_def]

theorem commutator_commute_of_central {G : Type*} [Group G] (a b c : G)
    (h1 : ⁅c, a⁆ ∈ Subgroup.center G) (h2 : ⁅c, b⁆ ∈ Subgroup.center G) :
    c * ⁅a, b⁆ = ⁅a, b⁆ * c := by
  have hA : c * a * c⁻¹ = ⁅c, a⁆ * a := by simp only [commutatorElement_def]; group
  have hB : c * b * c⁻¹ = ⁅c, b⁆ * b := by simp only [commutatorElement_def]; group
  have : c * ⁅a, b⁆ * c⁻¹ = ⁅a, b⁆ := by
    have e : c * ⁅a, b⁆ * c⁻¹ = ⁅c * a * c⁻¹, c * b * c⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    rw [e, hA, hB, commutator_central_mul_left _ _ h1, commutator_central_mul_right _ _ h2]
  calc c * ⁅a, b⁆ = (c * ⁅a, b⁆ * c⁻¹) * c := by group
    _ = ⁅a, b⁆ * c := by rw [this]

end Generic

section SL

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag Matrix NikolovSegal.MS.ONS

variable {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The preimage in `SL_n(K)` of a subgroup of `PSL_n(K)`. -/
def Qsub (T : Subgroup (projectiveSL n K)) : Subgroup (SpecialLinearGroup (Fin n) K) :=
  T.comap (proj n K)

/-- The commutator subgroup of `Qsub T`. -/
def Psub (T : Subgroup (projectiveSL n K)) : Subgroup (SpecialLinearGroup (Fin n) K) :=
  ⁅Qsub T, Qsub T⁆

theorem conj_mem_T {G : Type*} [Group G] {L : Subgroup G} {m : ℕ} {T : Fin m → Subgroup G}
    (hT : SimpleProdIn L L m T) {x : G} (hx : x ∈ L) (i : Fin m) {t : G} (ht : t ∈ T i) :
    x * t * x⁻¹ ∈ T i := by
  have hle : L ≤ Subgroup.normalizer (T i) := by
    rw [← hT.sup]
    refine iSup_le fun j => ?_
    intro y hy
    rw [Subgroup.mem_normalizer_iff]
    intro u
    by_cases hji : j = i
    · subst hji
      constructor
      · intro hu; exact mul_mem (mul_mem hy hu) (inv_mem hy)
      · intro hu
        have := mul_mem (mul_mem (inv_mem hy) hu) hy
        simpa [mul_assoc] using this
    · constructor
      · intro hu
        have hc := hT.comm j i hji y hy u hu
        have : y * u * y⁻¹ = u := by rw [hc]; group
        rwa [this]
      · intro hv
        have hc := hT.comm j i hji y hy _ hv
        have h2 : y * (y * u * y⁻¹) = y * u := by rw [hc]; group
        have := mul_left_cancel h2
        rwa [this] at hv
  exact ((Subgroup.mem_normalizer_iff.1 (hle hx)) t).1 ht

theorem Q_central {L : Subgroup (projectiveSL n K)} {m : ℕ} {T : Fin m → Subgroup (projectiveSL n K)}
    (hT : SimpleProdIn L L m T) {i j : Fin m} (hij : i ≠ j)
    {a : SpecialLinearGroup (Fin n) K} (ha : a ∈ Qsub (T i))
    {c : SpecialLinearGroup (Fin n) K} (hc : c ∈ Qsub (T j)) :
    ⁅c, a⁆ ∈ Subgroup.center (SpecialLinearGroup (Fin n) K) := by
  apply scalars_le_center
  rw [← ker_proj, MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm]
  exact (hT.comm i j hij _ ha _ hc).symm

theorem P_commute {L : Subgroup (projectiveSL n K)} {m : ℕ} {T : Fin m → Subgroup (projectiveSL n K)}
    (hT : SimpleProdIn L L m T) {i j : Fin m} (hij : i ≠ j)
    {p : SpecialLinearGroup (Fin n) K} (hp : p ∈ Psub (T i))
    {c : SpecialLinearGroup (Fin n) K} (hc : c ∈ Qsub (T j)) : c * p = p * c := by
  have : Psub (T i) ≤ Subgroup.centralizer {c} := by
    refine Subgroup.commutator_le.2 fun a ha b hb => ?_
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (commutator_commute_of_central a b c (Q_central hT hij ha hc) (Q_central hT hij hb hc)).symm
  have := (Subgroup.mem_centralizer_singleton_iff).1 (this hp)
  exact this.symm

theorem Psub_surj {L : Subgroup (projectiveSL n K)} {m : ℕ} {T : Fin m → Subgroup (projectiveSL n K)}
    (hT : SimpleProdIn L L m T) (i : Fin m) {t : projectiveSL n K} (ht : t ∈ T i) :
    ∃ p ∈ Psub (T i), proj n K p = t := by
  haveI := hT.simple i
  have hnc : ¬ ∀ a ∈ T i, ∀ b ∈ T i, a * b = b * a := fun h =>
    hT.nonab i ⟨⟨fun a b => Subtype.ext (h a a.2 b b.2)⟩⟩
  have h1 : (Psub (T i)).map (proj n K) = T i := by
    unfold Psub
    rw [Subgroup.map_commutator]
    have : (Qsub (T i)).map (proj n K) = T i :=
      Subgroup.map_comap_eq_self_of_surjective (proj_surjective n K) _
    rw [this]
    exact commutator_self_eq (T i) hnc
  have : t ∈ (Psub (T i)).map (proj n K) := by rw [h1]; exact ht
  obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.1 this
  exact ⟨p, hp, rfl⟩

theorem Psub_conj {L : Subgroup (projectiveSL n K)} {m : ℕ} {T : Fin m → Subgroup (projectiveSL n K)}
    (hT : SimpleProdIn L L m T) (i : Fin m) {x : SpecialLinearGroup (Fin n) K}
    (hx : proj n K x ∈ L) {p : SpecialLinearGroup (Fin n) K} (hp : p ∈ Psub (T i)) :
    x * p * x⁻¹ ∈ Psub (T i) := by
  have hQ : (Qsub (T i)).map (MulAut.conj x).toMonoidHom ≤ Qsub (T i) := by
    rintro _ ⟨q, hq, rfl⟩
    show proj n K (x * q * x⁻¹) ∈ T i
    rw [map_mul, map_mul, map_inv]
    exact conj_mem_T hT hx i hq
  have : (Psub (T i)).map (MulAut.conj x).toMonoidHom ≤ Psub (T i) := by
    unfold Psub
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono hQ hQ
  exact this ⟨p, hp, rfl⟩

theorem smul_one_mem_scalars {q : SpecialLinearGroup (Fin n) K} (hn : 0 < n) {c : K}
    (h : (q : Matrix (Fin n) (Fin n) K) = c • 1) : q ∈ scalars n K := by
  have hdet := q.2
  rw [h, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at hdet
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hdet
    exact zero_ne_one hdet
  exact ⟨Units.mk0 c hc0, by ext; simpa using hdet, by rw [h]; simp [Matrix.smul_one_eq_diagonal]⟩

theorem exists_embedding {d : ℕ} (hn : 0 < n)
    {E : Type*} [Ring E] [Algebra K E] (Φ : Matrix (Fin n) (Fin n) K →ₐ[K] E)
    (hΦ : Function.Injective Φ)
    (P : Subgroup (SpecialLinearGroup (Fin n) K)) (T : Subgroup (projectiveSL n K))
    (hPT : ∀ p ∈ P, proj n K p ∈ T) (hsurj : ∀ t ∈ T, ∃ p ∈ P, proj n K p = t)
    (A : Subalgebra K E) (hA : ∀ p ∈ P, Φ (p : Matrix (Fin n) (Fin n) K) ∈ A)
    (φ : A ≃ₐ[K] Matrix (Fin d) (Fin d) K) :
    ∃ f : T →* IsoCount.PGLq d K, Function.Injective f := by
  let ρ0 : P →* A :=
    { toFun := fun p => ⟨Φ (p.1 : Matrix (Fin n) (Fin n) K), hA p.1 p.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  let ρ1 : P →* Matrix (Fin d) (Fin d) K := φ.toAlgHom.toMonoidHom.comp ρ0
  let ρ : P →* IsoCount.PGLq d K := (QuotientGroup.mk' _).comp ρ1.toHomUnits
  let π : P →* T := ((proj n K).comp P.subtype).codRestrict T (fun p => hPT p p.2)
  have hπ : Function.Surjective π := by
    intro t
    obtain ⟨p, hp, hpt⟩ := hsurj t.1 t.2
    exact ⟨⟨p, hp⟩, Subtype.ext hpt⟩
  have hscal : ∀ (r : ℕ) (c : K), (Matrix.scalar (Fin r) c : Matrix (Fin r) (Fin r) K) =
      algebraMap K (Matrix (Fin r) (Fin r) K) c := by
    intro r c
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hcenter : ∀ p : P, ρ p = 1 ↔ ∃ c : K, ρ1 p = Matrix.scalar (Fin d) c := by
    intro p
    show QuotientGroup.mk (ρ1.toHomUnits p) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff, Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    simp only [Set.mem_range, MonoidHom.coe_toHomUnits]
    constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩
  have hker : π.ker = ρ.ker := by
    ext p
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hcenter]
    have h1 : π p = 1 ↔ proj n K p.1 = 1 := by rw [Subtype.ext_iff]; rfl
    rw [h1, proj_eq_one_iff]
    constructor
    · rintro ⟨c, -, hc⟩
      refine ⟨(c : K), ?_⟩
      have h0 : ρ0 p = algebraMap K A c := Subtype.ext (by
        show Φ (p.1 : Matrix (Fin n) (Fin n) K) = algebraMap K E c
        rw [hc, hscal, AlgHom.commutes])
      show φ (ρ0 p) = _
      rw [h0, AlgEquiv.commutes, hscal]
    · rintro ⟨c, hc⟩
      have h0 : ρ0 p = algebraMap K A c := by
        apply φ.injective
        show φ (ρ0 p) = _
        have : φ (ρ0 p) = ρ1 p := rfl
        rw [this, hc, hscal, AlgEquiv.commutes]
      have h2 : Φ (p.1 : Matrix (Fin n) (Fin n) K) = Φ (c • 1) := by
        have := congrArg Subtype.val h0
        rw [map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
        exact this
      exact smul_one_mem_scalars hn (hΦ h2)
  exact exists_injective_of_ker_eq π hπ ρ hker

theorem two_le_of_embedding {T : Type*} [Group T] (hT : ¬ ∀ a b : T, a * b = b * a) {d : ℕ}
    (hd : 0 < d) (f : T →* IsoCount.PGLq d K) (hf : Function.Injective f) : 2 ≤ d := by
  by_contra hlt
  have hd1 : d = 1 := by omega
  subst hd1
  refine hT fun a b => hf ?_
  rw [map_mul, map_mul]
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (f a)
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (f b)
  rw [← hx, ← hy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-- The centraliser in `SL_n(K)` of a matrix `M`. -/
def centSub (M : Matrix (Fin n) (Fin n) K) : Subgroup (SpecialLinearGroup (Fin n) K) where
  carrier := {g | M * g.1 = g.1 * M}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    show M * (a.1 * b.1) = (a.1 * b.1) * M
    rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_setOf_eq] at *
    have h1 : (g⁻¹ : SpecialLinearGroup (Fin n) K).1 * g.1 = 1 := by
      exact congrArg (fun x : SpecialLinearGroup (Fin n) K => x.1) (inv_mul_cancel g)
    have h2 : g.1 * (g⁻¹ : SpecialLinearGroup (Fin n) K).1 = 1 := by
      exact congrArg (fun x : SpecialLinearGroup (Fin n) K => x.1) (mul_inv_cancel g)
    calc M * (g⁻¹ : SpecialLinearGroup (Fin n) K).1
        = ((g⁻¹ : SpecialLinearGroup (Fin n) K).1 * g.1) * M *
          (g⁻¹ : SpecialLinearGroup (Fin n) K).1 := by rw [h1, one_mul]
      _ = (g⁻¹ : SpecialLinearGroup (Fin n) K).1 * (g.1 * M) *
          (g⁻¹ : SpecialLinearGroup (Fin n) K).1 := by simp only [mul_assoc]
      _ = (g⁻¹ : SpecialLinearGroup (Fin n) K).1 * (M * g.1) *
          (g⁻¹ : SpecialLinearGroup (Fin n) K).1 := by rw [hg]
      _ = (g⁻¹ : SpecialLinearGroup (Fin n) K).1 * M *
          (g.1 * (g⁻¹ : SpecialLinearGroup (Fin n) K).1) := by simp only [mul_assoc]
      _ = (g⁻¹ : SpecialLinearGroup (Fin n) K).1 * M := by rw [h2, mul_one]

theorem Psub_le_Qsub (T : Subgroup (projectiveSL n K)) : Psub T ≤ Qsub T := by
  refine Subgroup.commutator_le.2 fun a ha b hb => ?_
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

/-- **Tensor dimensions.**  If `L = T₁ × ⋯ × T_m ≤ PSL_n(K)` has absolutely irreducible lift, then
there are `d i ≥ 2` with `∏ d i ≤ n` and embeddings `T i ↪ PGL_{d i}(K)`. -/
theorem exists_tensor_dims_of (hn : 3 ≤ n)
    {L : Subgroup (projectiveSL n K)} (hss : IsSemisimpleRep (lift L))
    (hsc : IsScalarCommutant (lift L)) {m : ℕ} {T : Fin m → Subgroup (projectiveSL n K)}
    (hT : SimpleProdIn L L m T) :
    ∃ d : Fin m → ℕ, (∀ i, 2 ≤ d i) ∧ ∏ i, d i ≤ n ∧
      ∀ i, ∃ f : T i →* IsoCount.PGLq (d i) K, Function.Injective f := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  let ΦE : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := Matrix.toLinAlgEquiv'
  let Φ : Matrix (Fin n) (Fin n) K →ₐ[K] Module.End K (Fin n → K) := ΦE.toAlgHom
  have hΦinj : Function.Injective Φ := ΦE.injective
  have hΦv : ∀ (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K), Φ M v = M *ᵥ v := fun M v => by
    simp [Φ, ΦE]
  let ugl : SpecialLinearGroup (Fin n) K →* (Module.End K (Fin n → K))ˣ :=
    (Units.map Φ.toMonoidHom).comp SpecialLinearGroup.toGL
  have hugl : ∀ x, ((ugl x : (Module.End K (Fin n → K))ˣ) : Module.End K (Fin n → K)) = Φ x.1 :=
    fun x => rfl
  have huglinv : ∀ x, (((ugl x)⁻¹ : (Module.End K (Fin n → K))ˣ) : Module.End K (Fin n → K)) =
      Φ (x⁻¹).1 := fun x => by rw [← map_inv]; rfl
  let Γ : Subgroup (Module.End K (Fin n → K))ˣ := (lift L).map ugl
  let S : Fin m → Set (Module.End K (Fin n → K)) :=
    fun i => {s | ∃ p ∈ Psub (T i), s = Φ p.1}
  have hirr : ∀ W : Submodule K (Fin n → K),
      (∀ g ∈ Γ, ∀ v ∈ W, (g : Module.End K (Fin n → K)) v ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    refine RepIndep.irr_of_semisimple_scalar {M | ∃ x ∈ lift L, (x : Matrix (Fin n) (Fin n) K) = M}
      ?_ ?_ W ?_
    · intro W1 hW1
      obtain ⟨W', hW', hc⟩ := hss W1 (fun h hh v hv => hW1 _ ⟨h, hh, rfl⟩ v hv)
      exact ⟨W', fun M ⟨x, hx, hxM⟩ v hv => hxM ▸ hW' x hx v hv, hc⟩
    · intro X hX
      exact hsc X (fun h hh => hX _ ⟨h, hh, rfl⟩)
    · rintro M ⟨x, hx, rfl⟩ v hv
      have := hW (ugl x) ⟨x, hx, rfl⟩ v hv
      rwa [hugl, hΦv] at this
  have hconj : ∀ g ∈ Γ, ∀ i, ∀ s ∈ S i,
      (g : Module.End K (Fin n → K)) * s * ((g⁻¹ : (Module.End K (Fin n → K))ˣ) :
        Module.End K (Fin n → K)) ∈ Algebra.adjoin K (S i) := by
    rintro _ ⟨x, hx, rfl⟩ i _ ⟨p, hp, rfl⟩
    apply Algebra.subset_adjoin
    refine ⟨x * p * x⁻¹, Psub_conj hT i hx hp, ?_⟩
    rw [hugl, huglinv, ← map_mul, ← map_mul]
    rfl
  have hcomm : ∀ i j, i ≠ j → ∀ s ∈ S i, ∀ t ∈ S j, s * t = t * s := by
    rintro i j hij _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    have := P_commute hT hij hp (Psub_le_Qsub _ hq)
    exact (congrArg (fun x : SpecialLinearGroup (Fin n) K => x.1) this).symm
  have hsc' : ∀ X : Module.End K (Fin n → K), (∀ i, ∀ s ∈ S i, X * s = s * X) →
      ∃ c : K, X = algebraMap K _ c := by
    intro X hX
    set M : Matrix (Fin n) (Fin n) K := ΦE.symm X with hM
    have hXM : X = ΦE M := by simp [hM]
    have hP : ∀ i, ∀ p ∈ Psub (T i), M * p.1 = p.1 * M := by
      intro i p hp
      apply ΦE.injective
      have := hX i (Φ p.1) ⟨p, hp, rfl⟩
      rw [hXM] at this
      rw [map_mul, map_mul]
      exact this
    have hT_le : ∀ i, T i ≤ (centSub M).map (proj n K) := by
      intro i t ht
      obtain ⟨p, hp, rfl⟩ := Psub_surj hT i ht
      exact ⟨p, hP i p hp, rfl⟩
    have hL_le : L ≤ (centSub M).map (proj n K) := by
      rw [← hT.sup]; exact iSup_le hT_le
    have hall : ∀ g ∈ lift L, M * (g : Matrix (Fin n) (Fin n) K) = g * M := by
      intro g hg
      obtain ⟨c, hc, hcg⟩ := hL_le hg
      have hz : c⁻¹ * g ∈ scalars n K := by
        rw [← proj_eq_one_iff, map_mul, map_inv, hcg, inv_mul_cancel]
      obtain ⟨r, -, hr⟩ := hz
      have hg' : g = c * (c⁻¹ * g) := by group
      have hsm : M * Matrix.scalar (Fin n) (r : K) = Matrix.scalar (Fin n) (r : K) * M := by
        ext i j; simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      have hc' : M * c.1 = c.1 * M := hc
      conv_lhs => rw [hg']
      conv_rhs => rw [hg']
      show M * (c.1 * (c⁻¹ * g).1) = (c.1 * (c⁻¹ * g).1) * M
      rw [hr, ← mul_assoc, hc', mul_assoc, hsm, ← mul_assoc]
    obtain ⟨c, hc⟩ := hsc M hall
    refine ⟨c, ?_⟩
    rw [hXM, hc, map_smul, map_one, Algebra.algebraMap_eq_smul_one]
  obtain ⟨d, φ, hd, hprod⟩ := TensorDims.exists_matrix_dims Γ hirr S hconj hcomm hsc'
  have hfin : Module.finrank K (Fin n → K) = n := Module.finrank_fin_fun K
  have hemb : ∀ i, ∃ f : T i →* IsoCount.PGLq (d i) K, Function.Injective f := fun i =>
    exists_embedding hn0 Φ hΦinj (Psub (T i)) (T i)
      (fun p hp => Psub_le_Qsub _ hp) (fun t ht => Psub_surj hT i ht) (Algebra.adjoin K (S i))
      (fun p hp => Algebra.subset_adjoin ⟨p, hp, rfl⟩) (φ i)
  refine ⟨d, fun i => ?_, hfin ▸ hprod, hemb⟩
  obtain ⟨f, hf⟩ := hemb i
  exact two_le_of_embedding (fun h => hT.nonab i ⟨⟨fun a b => h a b⟩⟩) (hd i) f hf

end SL

end NikolovSegal.MS.PSL.TensorDimsGroup

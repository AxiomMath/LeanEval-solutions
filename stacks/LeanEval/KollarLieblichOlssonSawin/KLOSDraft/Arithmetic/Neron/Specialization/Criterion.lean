module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.KummerDefs

set_option maxSynthPendingDepth 3

/-!
# The specialization criterion from a Kummer ring (nodes CR1–CR5)

Let `KR` be a Kummer ring for `(J, ℓ)` (`Geometry.lean`), `φ : A ↠ k` a rational point of `Spec A`
and suppose the fibre `B ⊗_A k = B/(ker φ)B` is a **field** `L`.  Then every section of `J(A)`
vanishing at `φ` is torsion, provided `J(A)` is finitely generated.

Proof (Serre, *Lectures on the Mordell–Weil theorem* §11.1).  Let `Δ = {z ∈ J(A) | z(φ) = 0}`.
*Claim (CR4)*: every `z ∈ Δ` is an `ℓ`-th power of an element of `Δ`.  Pick `w₀ ∈ J(B)` with `w₀^ℓ = z`
(`div`).  Its image `v` in `J(L)` satisfies `v^ℓ = 1`, so by `tors_surj` there is `τ ∈ J[ℓ](B)` with
the same image; `w := w₀ τ⁻¹` has `w^ℓ = z` and trivial image in `J(L)`.  Since `B/(ker φ)B = L` is
a field, `(ker φ)B` is the unique maximal ideal over `ker φ`, hence stable under `G`; so each `g ∈ G`
acts on `L` compatibly with `B → L` (CR2), and `g·w` again has trivial image in `J(L)` and
`(g·w)^ℓ = g·z = z`.  Thus `g·w · w⁻¹ ∈ J[ℓ](B)` has trivial image, so `g·w = w` by `tors_inj`.  By
`descent`, `w` comes from `w' ∈ J(A)`, `w'^ℓ = z` (`ofSection_injective`), and `w'` vanishes at `φ`
because `J(k) → J(L)` is injective (CR1).  Finally (CR3) an `ℓ`-divisible subgroup of a finitely
generated abelian group is torsion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec

variable {A : Type u} [CommRing A] (J : Over (Spec (CommRingCat.of A))) [GrpObj J]

/-- `Spec L → Spec K` is an epimorphism of schemes for a field homomorphism `K → L`. -/
instance epi_specMap_field {K L : Type u} [Field K] [Field L] (ι : K →+* L) :
    Epi (Spec.map (CommRingCat.ofHom ι)) := by
  have hff : (CommRingCat.ofHom ι).hom.FaithfullyFlat := by
    letI := ι.toAlgebra
    show ι.FaithfullyFlat
    rw [show ι = algebraMap K L from rfl, RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance
  obtain ⟨h1, h2⟩ := (flat_and_surjective_SpecMap_iff _).mpr hff
  exact Flat.epi_of_flat_of_surjective _

/-- (CR1) `J(K) → J(L)` is injective for a homomorphism of fields `K → L` (`Spec L → Spec K` is an
epimorphism of schemes). -/
theorem PtsAt.map_injective_of_field {K L : Type u} [Field K] [Field L] (ι : K →+* L)
    (ψ : A →+* K) : Function.Injective (PtsAt.map J ι (rfl : ι.comp ψ = ι.comp ψ)) := by
  intro s t hst
  have h1 : Spec.map (CommRingCat.ofHom ι) ≫ s.left = Spec.map (CommRingCat.ofHom ι) ≫ t.left := by
    have := congrArg CategoryTheory.Over.Hom.left hst
    simpa [PtsAt.map, ptsHom] using this
  exact Over.OverMorphism.ext ((cancel_epi _).mp h1)


/-- (CR2) If the fibre of a `G`-ring `B` over `φ : A ↠ k` is a field `L`, then `G` acts on `L` and
`B → L` is equivariant. -/
theorem exists_fibre_field_action {k : Type u} [Field k] (φ : A →+* k)
    (hφ : Function.Surjective φ) {B : Type u} [CommRing B] [Algebra A B] (G : Type*) [Group G]
    [MulSemiringAction G B] (hsm : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a)
    (hF : FibreIsField (B := B) φ) :
    ∃ (L : Type u) (_ : Field L) (q : B →+* L) (ι : k →+* L) (σ : G → (L →+* L)),
      q.comp (algebraMap A B) = ι.comp φ ∧
        ∀ (g : G) (b : B), σ g (q b) = q (g • b) := by
  set P : Ideal B := Ideal.map (algebraMap A B) (RingHom.ker φ) with hP
  haveI : P.IsMaximal := hF
  letI : Field (B ⧸ P) := Ideal.Quotient.field P
  have hle : RingHom.ker φ ≤ Ideal.comap (algebraMap A B) P := Ideal.le_comap_map
  -- the map `k ≅ A/ker φ → B/P`
  let ι : k →+* B ⧸ P :=
    (Ideal.quotientMap P (algebraMap A B) hle).comp
      (RingHom.quotientKerEquivOfSurjective hφ).symm.toRingHom
  have hstable : ∀ g : G, ∀ x ∈ P, (Ideal.Quotient.mk P) (g • x) = 0 := by
    intro g x hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [hsm]
      exact Ideal.mem_map_of_mem _ ha
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact P.add_mem hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, smul_mul' g c x] 
      exact P.mul_mem_left _ hx
  refine ⟨B ⧸ P, inferInstance, Ideal.Quotient.mk P, ι,
    fun g => Ideal.Quotient.lift P ((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom G B g))
      (fun x hx => hstable g x hx), ?_, ?_⟩
  · ext a
    simp [ι]
  · intro g b
    exact Ideal.Quotient.lift_mk _ _ _


/-- (CR3) An `ℓ`-divisible subgroup of a finitely generated abelian group is torsion. -/
theorem isOfFinOrder_of_divisible {G : Type*} [CommGroup G] [Group.FG G] (ℓ : ℕ) (hℓ : 1 < ℓ)
    (Δ : Subgroup G) (hΔ : ∀ z ∈ Δ, ∃ w ∈ Δ, w ^ ℓ = z) : ∀ z ∈ Δ, IsOfFinOrder z := by
  intro z hz
  choose! f hfΔ hf using hΔ
  let w : ℕ → G := fun n => f^[n] z
  have hwΔ : ∀ n, w n ∈ Δ := by
    intro n; induction n with
    | zero => exact hz
    | succ n ih => 
      show f^[n+1] z ∈ Δ
      rw [Function.iterate_succ_apply']; exact hfΔ _ ih
  have hwS : ∀ n, w (n + 1) ^ ℓ = w n := by
    intro n
    show (f^[n+1] z) ^ ℓ = f^[n] z
    rw [Function.iterate_succ_apply']; exact hf _ (hwΔ n)
  haveI : AddGroup.FG (Additive G) := inferInstance
  haveI : Module.Finite ℤ (Additive G) := Module.Finite.iff_addGroup_fg.mpr this
  haveI : IsNoetherian ℤ (Additive G) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
  let S : ℕ →o Submodule ℤ (Additive G) :=
    ⟨fun n => Submodule.span ℤ {Additive.ofMul (w n)}, by
      refine monotone_nat_of_le_succ fun n => ?_
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨ℓ, by simpa [← hwS n] using rfl⟩⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian (R := ℤ) (M := Additive G)).mpr
    inferInstance S
  have h1 : Additive.ofMul (w (N + 1)) ∈ Submodule.span ℤ {Additive.ofMul (w N)} := by
    have := hN (N + 1) (Nat.le_succ N)
    show _ ∈ S N
    rw [this]; exact Submodule.mem_span_singleton_self _
  rw [Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : w (N + 1) = w N ^ c := by
    have := congrArg Additive.toMul hc
    simpa using this.symm
  have h3 : w (N + 1) ^ ((ℓ : ℤ) * c - 1) = 1 := by
    have e : w (N + 1) = w (N + 1) ^ ((ℓ : ℤ) * c) := by
      calc w (N + 1) = w N ^ c := h2
        _ = (w (N + 1) ^ ℓ) ^ c := by rw [hwS N]
        _ = w (N + 1) ^ ((ℓ : ℤ) * c) := by rw [← zpow_natCast, ← zpow_mul]
    rw [zpow_sub, zpow_one]
    rw [← div_eq_mul_inv]; exact div_eq_one.mpr e.symm
  have h4 : (ℓ : ℤ) * c - 1 ≠ 0 := by
    intro h0
    have h5 : (ℓ : ℤ) * c = 1 := by linarith
    have := Int.eq_one_of_mul_eq_one_right (by positivity) h5
    omega
  have hx : IsOfFinOrder (w (N + 1)) := isOfFinOrder_iff_zpow_eq_one.mpr ⟨_, h4, h3⟩
  have hy : IsOfFinOrder (w N) := by rw [← hwS N]; exact hx.pow
  have hz' : ∀ n, z = w n ^ (ℓ ^ n) := by
    intro n; induction n with
    | zero => simp [w]
    | succ n ih => rw [ih, ← hwS n, ← pow_mul, pow_succ, mul_comm]
  rw [hz' N]
  exact hy.pow


/-- (CR4) Roots of vanishing sections can be chosen vanishing (see the module docstring). -/
theorem KummerRing.exists_root_vanishing [IsCommMonObj J] {ℓ : ℕ} (KR : KummerRing ℓ J)
    {k : Type u} [Field k]
    (φ : A →+* k) (hφ : Function.Surjective φ) (hF : FibreIsField (B := KR.B) φ)
    (z : Sections J) (hz : VanishesAt J φ z) :
    ∃ w : Sections J, VanishesAt J φ w ∧ w ^ ℓ = z := by
  obtain ⟨L, hL, q, ι, σ, hq, hσ⟩ :=
    exists_fibre_field_action φ hφ KR.G KR.smul_algebraMap hF
  -- `z` vanishes in `J(L)`
  have hzL : PtsAt.ofSection J (q.comp (algebraMap A KR.B)) z = 1 := by
    rw [hq]
    have := congrArg (PtsAt.map J ι (rfl : ι.comp φ = ι.comp φ)) hz
    rwa [PtsAt.map_ofSection, map_one] at this
  obtain ⟨w₀, hw₀⟩ := KR.div z
  set v : PtsAt J (q.comp (algebraMap A KR.B)) := PtsAt.map J q rfl w₀ with hv
  have hvℓ : v ^ ℓ = 1 := by
    rw [hv, ← map_pow, hw₀, PtsAt.map_ofSection, hzL]
  obtain ⟨τ, hτℓ, hτ⟩ := KR.tors_surj L q v hvℓ
  set w : PtsAt J (algebraMap A KR.B) := w₀ * τ⁻¹ with hw
  have hwℓ : w ^ ℓ = PtsAt.ofSection J _ z := by
    rw [hw, mul_pow, inv_pow, hτℓ, inv_one, mul_one, hw₀]
  have hwq : PtsAt.map J q rfl w = 1 := by
    rw [hw, map_mul, map_inv, hτ, ← hv, mul_inv_cancel]
  have hσa : ∀ g : KR.G, (σ g).comp (q.comp (algebraMap A KR.B)) = q.comp (algebraMap A KR.B) :=
    fun g => RingHom.ext fun a => by
      simp only [RingHom.comp_apply]
      rw [hσ g, KR.smul_algebraMap]
  have hinv : ∀ g : KR.G, PtsAt.map J (MulSemiringAction.toRingHom KR.G KR.B g)
      (RingHom.ext (KR.smul_algebraMap g)) w = w := by
    intro g
    set gw := PtsAt.map J (MulSemiringAction.toRingHom KR.G KR.B g)
      (RingHom.ext (KR.smul_algebraMap g)) w with hgw
    have hgq : PtsAt.map J q rfl gw = 1 := by
      calc PtsAt.map J q rfl gw
          = PtsAt.map J (q.comp (MulSemiringAction.toRingHom KR.G KR.B g))
              (by ext a; simp [KR.smul_algebraMap]) w :=
            PtsAt.map_map J _ q (RingHom.ext (KR.smul_algebraMap g)) rfl w
        _ = PtsAt.map J ((σ g).comp q) (by rw [RingHom.comp_assoc]; exact hσa g) w :=
            PtsAt.map_congr J (RingHom.ext fun b => (hσ g b).symm) _ _ _
        _ = PtsAt.map J (σ g) (hσa g) (PtsAt.map J q rfl w) :=
            (PtsAt.map_map J q (σ g) rfl (hσa g) w).symm
        _ = 1 := by
            rw [hwq, map_one]
    have hgℓ : gw ^ ℓ = w ^ ℓ := by
      rw [hgw, ← map_pow, hwℓ, PtsAt.map_ofSection]
    have hu : (gw * w⁻¹) ^ ℓ = 1 := by
      rw [mul_pow, inv_pow, hgℓ, mul_inv_cancel]
    have hu1 : PtsAt.map J q rfl (gw * w⁻¹) = 1 := by
      rw [map_mul, map_inv, hgq, hwq]; simp
    have := KR.tors_inj L q _ hu hu1
    exact mul_inv_eq_one.mp this
  obtain ⟨s, hs⟩ := KR.descent w hinv
  refine ⟨s, ?_, ?_⟩
  · -- `s` vanishes at `φ`
    have h1 : PtsAt.ofSection J (q.comp (algebraMap A KR.B)) s = 1 := by
      rw [← PtsAt.map_ofSection J q rfl s, hs, hwq]
    rw [hq] at h1
    show PtsAt.ofSection J φ s = 1
    refine PtsAt.map_injective_of_field J ι φ ?_
    rw [map_one]
    rwa [← PtsAt.map_ofSection J ι (rfl : ι.comp φ = ι.comp φ) s] at h1
  · apply KR.ofSection_injective
    rw [map_pow, hs, hwℓ]


/-- (CR5) **The specialization criterion.** -/
theorem KummerRing.isOfFinOrder_of_vanishes [IsCommMonObj J] {ℓ : ℕ} (hℓ : 1 < ℓ)
    (KR : KummerRing ℓ J) (hJ : Group.FG (Sections J)) {k : Type u} [Field k] (φ : A →+* k)
    (hφ : Function.Surjective φ) (hF : FibreIsField (B := KR.B) φ) (s : Sections J)
    (hs : VanishesAt J φ s) : IsOfFinOrder s := by

  have key := isOfFinOrder_of_divisible (G := Sections J) ℓ hℓ (PtsAt.ofSection J φ).ker
    (fun z hz => by
      obtain ⟨w, hw, hwz⟩ := KR.exists_root_vanishing J φ hφ hF z hz
      exact ⟨w, hw, hwz⟩)
  exact key s hs

end KLOS.Neron.Spec

end

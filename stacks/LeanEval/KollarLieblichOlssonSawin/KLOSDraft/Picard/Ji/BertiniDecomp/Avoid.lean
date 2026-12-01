module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini

set_option maxSynthPendingDepth 3

/-!
# "Avoided by a general line": definition and linear algebra

`AvoidedByGeneralLine S` (moved here from `BertiniDecomp.lean`, same name): a general line of `W`
(the span of a general pair `(s, t)`) misses `S`.  Closed under subsets and finite unions;
a subspace admitting two vectors independent modulo it is avoided; and the "bad" part of a
proper subspace `V`, where a general condition fails, is avoided.
-/

@[expose] public noncomputable section

open KLOS.Bertini KLOS.Bertini.Tuple MvPolynomial

namespace KLOS.Ji

section Avoid

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- A general line of `W` (the span of a general pair `(s, t)`) misses `S`: `S` is contained in a
closed subset of `W` of codimension `≥ 2` (for `k` infinite; the converse implication is the usual
incidence count). -/
def AvoidedByGeneralLine (S : Set W) : Prop :=
  IsGeneral (k := k) (V := W × W) (fun st => ∀ a b : k, (a, b) ≠ (0, 0) → a • st.1 + b • st.2 ∉ S)

theorem AvoidedByGeneralLine.mono {S T : Set W} (h : AvoidedByGeneralLine (k := k) T) (hST : S ⊆ T) :
    AvoidedByGeneralLine (k := k) S :=
  IsGeneral.mono h fun _ hs a b hab hmem => hs a b hab (hST hmem)

theorem AvoidedByGeneralLine.union {S T : Set W} (hS : AvoidedByGeneralLine (k := k) S)
    (hT : AvoidedByGeneralLine (k := k) T) : AvoidedByGeneralLine (k := k) (S ∪ T) :=
  (IsGeneral.and hS hT).mono fun _ ⟨h1, h2⟩ a b hab hmem =>
    hmem.elim (h1 a b hab) (h2 a b hab)

theorem avoidedByGeneralLine_empty : AvoidedByGeneralLine (k := k) (∅ : Set W) :=
  isGeneral_true _ fun _ _ _ _ h => h

/-- Finite unions of avoided sets are avoided. -/
theorem AvoidedByGeneralLine.biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {S : ι → Set W}
    (h : ∀ i ∈ s, AvoidedByGeneralLine (k := k) (S i)) :
    AvoidedByGeneralLine (k := k) (⋃ i ∈ s, S i) := by
  classical
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  clear hs
  induction t using Finset.induction_on with
  | empty => simpa using avoidedByGeneralLine_empty (k := k) (W := W)
  | insert a t _ ih =>
    rw [Finset.coe_insert, Set.biUnion_insert]
    exact (h a (by simp)).union (ih fun i hi => h i (by simp at hi ⊢; exact Or.inr hi))

end Avoid

section Poly

variable {k : Type*} [Field k]

theorem isPolyFn_linear {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ℓ : V →ₗ[k] k) : IsPolyFn (k := k) (V := V) ℓ := by
  classical
  refine ⟨∑ j, C (ℓ ((Module.finBasis k V) j)) * X j, fun s => ?_⟩
  calc ℓ s = ℓ (∑ j, (Module.finBasis k V).repr s j • (Module.finBasis k V) j) := by
        rw [(Module.finBasis k V).sum_repr]
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, coords, map_mul, eval_C, eval_X, Finset.sum_apply, mul_comm]

theorem isPolyFn_sub {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {φ ψ : V → k} (hφ : IsPolyFn φ) (hψ : IsPolyFn ψ) : IsPolyFn (fun s => φ s - ψ s) := by
  obtain ⟨F, hF⟩ := hφ
  obtain ⟨G, hG⟩ := hψ
  exact ⟨F - G, fun s => by simp [hF, hG]⟩

theorem isPolyFn_eval_comp {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {m : ℕ} (F : MvPolynomial (Fin m) k) {ψ : Fin m → V → k} (hψ : ∀ i, IsPolyFn (ψ i)) :
    IsPolyFn (fun v => eval (fun i => ψ i v) F) := by
  choose P hP using hψ
  refine ⟨bind₁ P F, fun v => ?_⟩
  have := eval₂Hom_bind₁ (RingHom.id k) (coords v) P F
  show eval (fun i => ψ i v) F = eval (coords v) (bind₁ P F)
  rw [show eval (coords v) = eval₂Hom (RingHom.id k) (coords v) from rfl, this]
  have h : (fun i => ψ i v) = fun i => eval₂Hom (RingHom.id k) (coords v) (P i) :=
    funext fun i => hP i v
  exact congrArg (fun g => eval g F) h

end Poly


section Lemmas

variable {k : Type*} [Field k] [Infinite k] {W : Type*} [AddCommGroup W] [Module k W]
  [FiniteDimensional k W]

/-- If `w₁, w₂` are linearly independent modulo a subspace `U`, then `U` (and any subset) is avoided
by a general line: the `2 × 2` determinant of the images in `k²` under a map killing `U` is a
nonzero polynomial function. -/
theorem avoided_of_indep (S : Set W) (U : Submodule k W) (hS : S ⊆ U) (w₁ w₂ : W)
    (h : ∀ a b : k, (a, b) ≠ (0, 0) → a • w₁ + b • w₂ ∉ U) :
    AvoidedByGeneralLine (k := k) S := by
  let e : (k × k) →ₗ[k] (W ⧸ U) :=
    (LinearMap.fst k k k).smulRight (U.mkQ w₁) + (LinearMap.snd k k k).smulRight (U.mkQ w₂)
  have he : ∀ p : k × k, e p = U.mkQ (p.1 • w₁ + p.2 • w₂) := fun p => by
    simp [e]
  have hinj : LinearMap.ker e = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    rw [he, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp
    by_contra hne
    exact h p.1 p.2 (by simpa [Prod.ext_iff] using hne) hp
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective e hinj
  let q : W →ₗ[k] k × k := r ∘ₗ U.mkQ
  have hq1 : q w₁ = (1, 0) := by
    have := congrArg (fun g => g (1, 0)) hr
    simpa [he, q] using this
  have hq2 : q w₂ = (0, 1) := by
    have := congrArg (fun g => g (0, 1)) hr
    simpa [he, q] using this
  have hqU : ∀ u ∈ U, q u = 0 := fun u hu => by
    simp [q, (Submodule.Quotient.mk_eq_zero U).2 hu]
  let D : W × W → k := fun st => (q st.1).1 * (q st.2).2 - (q st.1).2 * (q st.2).1
  have l1 : IsPolyFn (k := k) (V := W × W) fun st => (q st.1).1 :=
    isPolyFn_linear ((LinearMap.fst k k k ∘ₗ q) ∘ₗ LinearMap.fst k W W)
  have l2 : IsPolyFn (k := k) (V := W × W) fun st => (q st.2).2 :=
    isPolyFn_linear ((LinearMap.snd k k k ∘ₗ q) ∘ₗ LinearMap.snd k W W)
  have l3 : IsPolyFn (k := k) (V := W × W) fun st => (q st.1).2 :=
    isPolyFn_linear ((LinearMap.snd k k k ∘ₗ q) ∘ₗ LinearMap.fst k W W)
  have l4 : IsPolyFn (k := k) (V := W × W) fun st => (q st.2).1 :=
    isPolyFn_linear ((LinearMap.fst k k k ∘ₗ q) ∘ₗ LinearMap.snd k W W)
  have hD : IsPolyFn (k := k) (V := W × W) D := isPolyFn_sub (l1.mul l2) (l3.mul l4)
  have hD0 : ∃ st, D st ≠ 0 := ⟨(w₁, w₂), by simp [D, hq1, hq2]⟩
  refine (hD.isGeneral_ne_zero hD0).mono fun st hst a b hab hmem => ?_
  have h0 := hqU _ (hS hmem)
  simp only [map_add, map_smul, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h0
  obtain ⟨h1, h2⟩ := h0
  apply hab
  have ha : a * D st = 0 := by
    simp only [D]; linear_combination (q st.2).2 * h1 - (q st.2).1 * h2
  have hb : b * D st = 0 := by
    simp only [D]; linear_combination (q st.1).1 * h2 - (q st.1).2 * h1
  exact Prod.ext ((mul_eq_zero.1 ha).resolve_right hst) ((mul_eq_zero.1 hb).resolve_right hst)

/-- If a general element of a proper subspace `V` satisfies a scaling-invariant condition `P`, then
the set of elements of `V` failing `P` is avoided by a general line of `W`. -/
theorem avoided_bad_of_general (V : Submodule k W) (hV : V ≠ ⊤) (P : V → Prop)
    (hP : IsGeneral (k := k) P) (hscale : ∀ c : k, c ≠ 0 → ∀ v, P v → P (c • v)) :
    AvoidedByGeneralLine (k := k) {w | ∃ h : w ∈ V, ¬ P ⟨w, h⟩} := by
  by_cases hind : ∃ w₁ w₂ : W, ∀ a b : k, (a, b) ≠ (0, 0) → a • w₁ + b • w₂ ∉ V
  · obtain ⟨w₁, w₂, h⟩ := hind
    exact avoided_of_indep _ V (by rintro w ⟨h, -⟩; exact h) w₁ w₂ h
  push Not at hind
  obtain ⟨lam, hlam0, hVlam⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.2 hV)
  obtain ⟨w', hw'⟩ : ∃ w, lam w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hlam0 (LinearMap.ext hcon)
  set w₀ : W := (lam w')⁻¹ • w' with hw₀def
  have hw₀ : lam w₀ = 1 := by simp [hw₀def, inv_mul_cancel₀ hw']
  have hlamV : ∀ v ∈ V, lam v = 0 := fun v hv => LinearMap.mem_ker.1 (hVlam hv)
  have hVeq : ∀ w, lam w = 0 → w ∈ V := by
    intro w hw
    obtain ⟨a, b, hab, hmem⟩ := hind w w₀
    have h0 := hlamV _ hmem
    simp only [map_add, map_smul, hw, hw₀, smul_eq_mul, mul_zero, mul_one, zero_add] at h0
    subst h0
    have ha : a ≠ 0 := by
      rintro rfl
      exact hab rfl
    have := V.smul_mem a⁻¹ (by simpa using hmem)
    simpa [smul_smul, inv_mul_cancel₀ ha] using this
  let ρ : W →ₗ[k] V := LinearMap.codRestrict V (LinearMap.id - (lam).smulRight w₀) (fun w => by
    apply hVeq
    simp [hw₀])
  have hρ : ∀ v : V, ρ v = v := fun v => by
    apply Subtype.ext
    simp [ρ, hlamV v v.2]
  let bV := Module.finBasis k V
  obtain ⟨F, hF0, hF⟩ := hP
  let A : Fin (Module.finrank k V) → W →ₗ[k] k := fun i => bV.coord i ∘ₗ ρ
  let ψ : Fin (Module.finrank k V) → W × W → k := fun i st =>
    lam st.2 * A i st.1 - lam st.1 * A i st.2
  have hψ : ∀ i, IsPolyFn (k := k) (V := W × W) (ψ i) := fun i =>
    isPolyFn_sub
      ((isPolyFn_linear (lam ∘ₗ LinearMap.snd k W W)).mul (isPolyFn_linear (A i ∘ₗ LinearMap.fst k W W)))
      ((isPolyFn_linear (lam ∘ₗ LinearMap.fst k W W)).mul (isPolyFn_linear (A i ∘ₗ LinearMap.snd k W W)))
  have hG : IsPolyFn (k := k) (V := W × W) (fun st => eval (fun i => ψ i st) F) :=
    isPolyFn_eval_comp F hψ
  have hFex : ∃ v : V, eval (coords v) F ≠ 0 :=
    (show IsGeneral (k := k) (V := V) (fun v => eval (coords v) F ≠ 0) from
      ⟨F, hF0, fun _ h => h⟩).exists
  obtain ⟨v, hv⟩ := hFex
  have hG0 : ∃ st : W × W, eval (fun i => ψ i st) F ≠ 0 := by
    refine ⟨(w₀, w₀ - (v : W)), ?_⟩
    have : (fun i => ψ i (w₀, w₀ - (v : W))) = coords v := by
      funext i
      have h1 : lam (v : W) = 0 := hlamV v v.2
      simp only [ψ, map_sub, hw₀, h1, sub_zero, one_mul]
      have : A i (v : W) = bV.coord i v := by simp [A, hρ]
      simp [coords, this, bV]
    rw [this]; exact hv
  have h1 : IsPolyFn (k := k) (V := W × W) (fun st => lam st.1) :=
    isPolyFn_linear (lam ∘ₗ LinearMap.fst k W W)
  have h2 : IsPolyFn (k := k) (V := W × W) (fun st => lam st.2) :=
    isPolyFn_linear (lam ∘ₗ LinearMap.snd k W W)
  refine (((hG.isGeneral_ne_zero hG0).and (h1.isGeneral_ne_zero ⟨(w₀, w₀), by simp [hw₀]⟩)).and
    (h2.isGeneral_ne_zero ⟨(w₀, w₀), by simp [hw₀]⟩)).mono ?_
  rintro ⟨s, t⟩ ⟨⟨hGst, hs⟩, ht⟩ a b hab ⟨hw, hnP⟩
  simp only at hGst hs ht
  have hl : a * lam s + b * lam t = 0 := by
    have := hlamV _ hw
    simpa using this
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b ≠ 0 := fun hb => hab (by simp [hb])
    simp only [zero_mul, zero_add] at hl
    exact (mul_ne_zero hb ht) hl
  set u : W := lam t • s - lam s • t with hu
  have hlu : lam u = 0 := by simp [hu]; ring
  have huV : u ∈ V := hVeq u hlu
  have hcoords : coords (⟨u, huV⟩ : V) = fun i => ψ i (s, t) := by
    funext i
    have : ρ u = ⟨u, huV⟩ := by
      have := hρ ⟨u, huV⟩
      exact this
    have hAi : A i u = lam t * A i s - lam s * A i t := by simp [hu]
    simp only [ψ]
    rw [← hAi]
    simp [A, this, coords, bV]
  have hPu : P ⟨u, huV⟩ := hF _ (by rw [hcoords]; exact hGst)
  have hrel : (a * (lam t)⁻¹) • u = a • ((lam t)⁻¹ • u) := by rw [smul_smul]
  have hwu : (⟨a • s + b • t, hw⟩ : V) = (a * (lam t)⁻¹) • ⟨u, huV⟩ := by
    apply Subtype.ext
    have e : b * lam t = -(a * lam s) := by linear_combination hl
    simp only [hu, SetLike.val_smul, smul_sub, smul_smul]
    have c1 : a * (lam t)⁻¹ * lam t = a := by field_simp
    have c2 : a * (lam t)⁻¹ * lam s = -b := by
      field_simp
      linear_combination hl
    rw [c1, c2, neg_smul, sub_neg_eq_add]
  exact hnP (hwu ▸ hscale _ (mul_ne_zero ha (inv_ne_zero ht)) _ hPu)

end Lemmas

end KLOS.Ji

end

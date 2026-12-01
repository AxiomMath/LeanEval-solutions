module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineFubiniDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.ConeComponent

set_option maxSynthPendingDepth 3

/-!
# Converse of `LineAvoid.isGeneral_line_avoid`

If a constructible cone `S ⊆ T` is avoided by a general line, then `dim cl S ≤ N - 2`
(`closureDim_add_two_le_of_avoided`).

Proof (no incidence correspondence needed): otherwise some irreducible component `C = V(p)` of
`cl S` has `dim ≥ N - 1`; it is a cone through `0` (`ConeComponent`).  Constructibility gives
`H ∉ p` with `C ∖ V(H) ⊆ S`, so the bad set `C ∖ S ⊆ C ∩ V(H)` has dimension `≤ N - 2` and is a cone,
hence is avoided by a general line.  For any `2`-plane `P`, Krull's height theorem gives a nonzero
point of `C ∩ P`, which then lies in `S`: a general line meets `S`.
-/

@[expose] public noncomputable section

open KLOS.Bertini KLOS.Bertini.Tuple MvPolynomial
open scoped nonZeroDivisors

namespace KLOS.Ji

variable {k : Type*} [Field k] {T : Type*} [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- **Generic point dichotomy** for constructible sets: for a prime ideal `p`, either `S ⊇ V(p) ∖ V(H)`
or `S ∩ V(p) ∖ V(H) = ∅` for some `H ∉ p`. -/
theorem IsZConstr.generic_dichotomy {S : Set T} (hS : IsZConstr (k := k) S)
    (p : Ideal (MvPolynomial (Fin (Module.finrank k T)) k)) [hp : p.IsPrime] :
    (∃ H, H ∉ p ∧ ∀ t : T, (∀ f ∈ p, eval (coords (k := k) t) f = 0) →
        eval (coords (k := k) t) H ≠ 0 → t ∈ S) ∨
    (∃ H, H ∉ p ∧ ∀ t : T, (∀ f ∈ p, eval (coords (k := k) t) f = 0) →
        eval (coords (k := k) t) H ≠ 0 → t ∉ S) := by
  induction hS with
  | zero P =>
    by_cases hP : P ∈ p
    · left
      exact ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h), fun t ht _ => ht P hP⟩
    · right
      exact ⟨P, hP, fun t _ h hmem => h hmem⟩
  | compl _ ih =>
    rcases ih with ⟨H, hH, h⟩ | ⟨H, hH, h⟩
    · right; exact ⟨H, hH, fun t h1 h2 hn => hn (h t h1 h2)⟩
    · left; exact ⟨H, hH, fun t h1 h2 => h t h1 h2⟩
  | inter _ _ ih1 ih2 =>
    rcases ih1 with ⟨H, hH, h⟩ | ⟨H, hH, h⟩
    · rcases ih2 with ⟨H', hH', h'⟩ | ⟨H', hH', h'⟩
      · left
        refine ⟨H * H', fun hm => (hp.mem_or_mem hm).elim hH hH', fun t h1 h2 => ?_⟩
        rw [map_mul] at h2
        exact ⟨h t h1 (left_ne_zero_of_mul h2), h' t h1 (right_ne_zero_of_mul h2)⟩
      · right
        refine ⟨H', hH', fun t h1 h2 hn => h' t h1 h2 hn.2⟩
    · right
      exact ⟨H, hH, fun t h1 h2 hn => h t h1 h2 hn.1⟩

/-- A general pair of vectors of a space of dimension `≥ 2` is linearly independent. -/
theorem isGeneral_pair_linearIndependent [Infinite k] (h2 : 2 ≤ Module.finrank k T) :
    IsGeneral (k := k) (V := T × T) (fun st => LinearIndependent k ![st.1, st.2]) := by
  classical
  set N := Module.finrank k T with hN
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let b := Module.finBasis k T
  let u1 : T × T →ₗ[k] k := (b.coord i0).comp (LinearMap.fst k T T)
  let u2 : T × T →ₗ[k] k := (b.coord i1).comp (LinearMap.snd k T T)
  let u3 : T × T →ₗ[k] k := (b.coord i1).comp (LinearMap.fst k T T)
  let u4 : T × T →ₗ[k] k := (b.coord i0).comp (LinearMap.snd k T T)
  have hpoly : IsPolyFn (k := k) (fun st : T × T => u1 st * u2 st - u3 st * u4 st) := by
    obtain ⟨F1, hF1⟩ := isPolyFn_linear (k := k) u1
    obtain ⟨F2, hF2⟩ := isPolyFn_linear (k := k) u2
    obtain ⟨F3, hF3⟩ := isPolyFn_linear (k := k) u3
    obtain ⟨F4, hF4⟩ := isPolyFn_linear (k := k) u4
    exact ⟨F1 * F2 - F3 * F4, fun st => by simp [hF1, hF2, hF3, hF4]⟩
  have hex : ∃ st : T × T, u1 st * u2 st - u3 st * u4 st ≠ 0 := by
    refine ⟨(b i0, b i1), ?_⟩
    simp [u1, u2, u3, u4, b, Module.Basis.coord_apply, Finsupp.single_apply, hne, hne.symm]
  refine (hpoly.isGeneral_ne_zero hex).mono fun st hst => ?_
  rw [LinearIndependent.pair_iff]
  intro a c hac
  have e0 := congrArg (fun v => b.coord i0 v) hac
  have e1 := congrArg (fun v => b.coord i1 v) hac
  simp only [map_add, map_smul, smul_eq_mul, map_zero] at e0 e1
  have hu : u1 st * u2 st - u3 st * u4 st =
      b.coord i0 st.1 * b.coord i1 st.2 - b.coord i1 st.1 * b.coord i0 st.2 := rfl
  rw [hu] at hst
  constructor
  · have : a * (b.coord i0 st.1 * b.coord i1 st.2 - b.coord i1 st.1 * b.coord i0 st.2) = 0 := by
      linear_combination (b.coord i1 st.2) * e0 - (b.coord i0 st.2) * e1
    exact (mul_eq_zero.1 this).resolve_right hst
  · have : c * (b.coord i0 st.1 * b.coord i1 st.2 - b.coord i1 st.1 * b.coord i0 st.2) = 0 := by
      linear_combination (b.coord i0 st.1) * e1 - (b.coord i1 st.1) * e0
    exact (mul_eq_zero.1 this).resolve_right hst

/-- Over an infinite field a nonzero polynomial has a point of `T` where it does not vanish. -/
theorem exists_point_eval_ne_zero [Infinite k] (H : MvPolynomial (Fin (Module.finrank k T)) k)
    (hH : H ≠ 0) : ∃ t : T, eval (coords (k := k) t) H ≠ 0 := by
  by_contra h
  push Not at h
  apply hH
  refine MvPolynomial.funext fun y => ?_
  have := h ((Module.finBasis k T).equivFun.symm y)
  have hc : coords (k := k) ((Module.finBasis k T).equivFun.symm y) = y := by
    have h1 := (Module.finBasis k T).equivFun.apply_symm_apply y
    rw [Module.Basis.equivFun_apply] at h1
    exact funext fun i => congrFun h1 i
  rw [hc] at this
  simpa using this


theorem coords_smul (c : k) (t : T) : coords (k := k) (c • t) = c • coords (k := k) t := by
  ext i; simp [coords]

theorem coords_zero : coords (k := k) (0 : T) = 0 := by
  ext i; simp [coords]

theorem exists_coords_eq (y : Fin (Module.finrank k T) → k) : ∃ t : T, coords (k := k) t = y := by
  refine ⟨(Module.finBasis k T).equivFun.symm y, ?_⟩
  have h1 := (Module.finBasis k T).equivFun.apply_symm_apply y
  rw [Module.Basis.equivFun_apply] at h1
  exact funext fun i => congrFun h1 i

theorem wb_add_one_le_of_lt (a : WithBot ℕ∞) (N : ℕ) (h : a < (N : WithBot ℕ∞)) :
    a + 1 ≤ (N : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : (⊤ : ℕ∞) < (N : ℕ∞) := by exact_mod_cast h
      exact absurd h' (not_lt.2 le_top)
    | coe n =>
      have h1 : n < N := by exact_mod_cast h
      have : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ (N : WithBot ℕ∞) := by exact_mod_cast h1
      simpa using this

theorem wb_le_of_add_one_le (a : WithBot ℕ∞) (m : ℕ) (h : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ a + 1) :
    (m : WithBot ℕ∞) ≤ a := by
  induction a using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact_mod_cast le_top
    | coe n =>
      have : m + 1 ≤ n + 1 := by exact_mod_cast h
      exact_mod_cast (by omega : m ≤ n)

/-- An irreducible component of the closure of a constructible cone `S` of dimension
`≥ N - 1`: a prime `p` with `V(p)` a cone, `dim V(p) ≥ N - 1` and `V(p) ∖ V(H) ⊆ S`. -/
theorem exists_component [IsAlgClosed k] (S : Set T) (hS : IsZConstr (k := k) S)
    (hcone : ∀ t ∈ S, ∀ c : k, c ≠ 0 → c • t ∈ S)
    (hlt : ¬ closureDim (k := k) S + 2 ≤ (Module.finrank k T : WithBot ℕ∞)) :
    ∃ p : Ideal (MvPolynomial (Fin (Module.finrank k T)) k), p.IsPrime ∧
      (∀ c : k, c ≠ 0 → ∀ f, f ∈ p → Cone.scale c f ∈ p) ∧
      (Module.finrank k T : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ p) + 1 ∧
      ∃ H, H ∉ p ∧ ∀ t : T, (∀ f ∈ p, eval (coords (k := k) t) f = 0) →
        eval (coords (k := k) t) H ≠ 0 → t ∈ S := by
  classical
  set N := Module.finrank k T with hN
  set J := MvPolynomial.vanishingIdeal k (coords (k := k) '' S) with hJdef
  have hJtop : J ≠ ⊤ := by
    intro h
    apply hlt
    have : Subsingleton (MvPolynomial (Fin N) k ⧸ J) := Ideal.Quotient.subsingleton_iff.2 h
    unfold closureDim
    rw [← hJdef, ringKrullDim_eq_bot_of_subsingleton]
    simp
  have hJs : ∀ c : k, c ≠ 0 → ∀ f, f ∈ J → Cone.scale c f ∈ J := by
    intro c hc f hf
    rw [mem_vanishingIdeal_iff]
    rintro _ ⟨t, ht, rfl⟩
    have := (mem_vanishingIdeal_iff.1 hf) (coords (c • t)) ⟨c • t, hcone t ht c hc, rfl⟩
    have e : ∀ (x : Fin N → k) (g : MvPolynomial (Fin N) k), aeval x g = eval x g := fun _ _ => rfl
    simp only [e] at this ⊢
    rw [Cone.eval_scale, ← coords_smul]
    exact this
  obtain ⟨p, hp, hdim⟩ := Cone.exists_minimalPrime_dim_ge J hJtop
  haveI : p.IsPrime := hp.1.1
  have hpd : N ≤ ringKrullDim (MvPolynomial (Fin N) k ⧸ p) + 1 := by
    have h1 : (N : WithBot ℕ∞) ≤ closureDim (k := k) S + 1 := by
      by_contra h
      have := wb_add_one_le_of_lt (closureDim (k := k) S + 1) N (not_le.1 h)
      apply hlt
      rwa [add_assoc, one_add_one_eq_two] at this
    exact h1.trans (by unfold closureDim; rw [← hJdef]; gcongr)
  have hps : ∀ c : k, c ≠ 0 → ∀ f, f ∈ p → Cone.scale c f ∈ p := by
    intro c hc f hf
    have := Cone.comap_scale_eq hJs hp hc
    rw [← this] at hf
    exact hf
  refine ⟨p, inferInstance, hps, hpd, ?_⟩
  rcases IsZConstr.generic_dichotomy hS p with h | ⟨H, hH, h⟩
  · exact h
  · exfalso
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin N) k) J
    let M' : Finset (Ideal (MvPolynomial (Fin N) k)) := hfin.toFinset.erase p
    have hnle : ¬ (∏ q ∈ M', q) ≤ p := by
      rw [Ideal.IsPrime.prod_le inferInstance]
      rintro ⟨q, hq, hqp⟩
      have hq' := Finset.mem_erase.1 hq
      have hqmin : q ∈ J.minimalPrimes := hfin.mem_toFinset.1 hq'.2
      exact hq'.1 (le_antisymm hqp (hp.2 hqmin.1 hqp))
    obtain ⟨g, hgP, hgp⟩ := Set.not_subset.1 hnle
    have hHg : H * g ∈ J := by
      rw [mem_vanishingIdeal_iff]
      rintro _ ⟨t, ht, rfl⟩
      have hm : (vanishingIdeal k ({coords (k := k) t} : Set (Fin N → k))).IsMaximal :=
        isMaximal_iff_eq_vanishingIdeal_singleton.2 ⟨_, rfl⟩
      have hJm : J ≤ vanishingIdeal k ({coords (k := k) t} : Set (Fin N → k)) :=
        vanishingIdeal_anti_mono (Set.singleton_subset_iff.2 ⟨t, ht, rfl⟩)
      obtain ⟨q, hq, hqm⟩ := Ideal.exists_minimalPrimes_le hJm
      have e : ∀ (x : Fin N → k) (g : MvPolynomial (Fin N) k), aeval x g = eval x g :=
        fun _ _ => rfl
      rw [e, map_mul]
      by_cases hqp : q = p
      · subst hqp
        have hz : ∀ f ∈ q, eval (coords (k := k) t) f = 0 := fun f hf => by
          have := (mem_vanishingIdeal_singleton_iff _ _).1 (hqm hf)
          rwa [e] at this
        by_cases hH0 : eval (coords (k := k) t) H = 0
        · rw [hH0, zero_mul]
        · exact absurd ht (h t hz hH0)
      · have hqM' : q ∈ M' := Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩
        have hgq : g ∈ q := by
          have : (∏ q ∈ M', q) ≤ q := Ideal.prod_le_inf.trans (Finset.inf_le hqM')
          exact this hgP
        have := (mem_vanishingIdeal_singleton_iff _ _).1 (hqm hgq)
        rw [e] at this
        rw [this, mul_zero]
    have := hp.1.2 hHg
    rcases (inferInstance : p.IsPrime).mem_or_mem this with h1 | h1
    · exact hH h1
    · exact hgp h1

/-- The bad set `V(p) ∖ S` has dimension `< dim V(p)`. -/
theorem closureDim_bad_add_one_le (S : Set T)
    (p : Ideal (MvPolynomial (Fin (Module.finrank k T)) k)) [p.IsPrime]
    (H : MvPolynomial (Fin (Module.finrank k T)) k) (hH : H ∉ p)
    (hHS : ∀ t : T, (∀ f ∈ p, eval (coords (k := k) t) f = 0) →
      eval (coords (k := k) t) H ≠ 0 → t ∈ S) :
    closureDim (k := k) {t : T | (∀ f ∈ p, eval (coords (k := k) t) f = 0) ∧ t ∉ S} + 1 ≤
      ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ p) := by
  set Bad := {t : T | (∀ f ∈ p, eval (coords (k := k) t) f = 0) ∧ t ∉ S} with hBad
  set I := MvPolynomial.vanishingIdeal k (coords (k := k) '' Bad) with hI
  have e : ∀ (x : Fin (Module.finrank k T) → k) (g : MvPolynomial (Fin (Module.finrank k T)) k),
      aeval x g = eval x g := fun _ _ => rfl
  have hpI : p ≤ I := by
    intro f hf
    rw [hI, mem_vanishingIdeal_iff]
    rintro _ ⟨t, ht, rfl⟩
    rw [e]; exact ht.1 f hf
  have hHI : H ∈ I := by
    rw [hI, mem_vanishingIdeal_iff]
    rintro _ ⟨t, ht, rfl⟩
    rw [e]
    by_contra hne
    exact ht.2 (hHS t ht.1 hne)
  haveI : IsDomain (MvPolynomial (Fin (Module.finrank k T)) k ⧸ p) := Ideal.Quotient.isDomain p
  have hr : Ideal.Quotient.mk p H ∈ (MvPolynomial (Fin (Module.finrank k T)) k ⧸ p)⁰ :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hH (Ideal.Quotient.eq_zero_iff_mem.1 h))
  have := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hpI)
    (Ideal.Quotient.factor_surjective hpI) hr (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hHI)
  exact this

section Main

variable [IsAlgClosed k]

omit [FiniteDimensional k T] in
private theorem aeval_eq_eval' {n : ℕ} (x : Fin n → k) (g : MvPolynomial (Fin n) k) :
    aeval x g = eval x g := rfl

/-- **Converse of `avoided_of_dim_le`** (Ji Cor 2.15, dimension count).  Let `k` be algebraically
closed and `S ⊆ T` a constructible cone.  If a general line of `T` misses `S` then the Zariski
closure of `S` has dimension `≤ dim T - 2`. -/
theorem closureDim_add_two_le_of_avoided (S : Set T) (hS : IsZConstr (k := k) S)
    (hcone : ∀ t ∈ S, ∀ c : k, c ≠ 0 → c • t ∈ S) (hav : AvoidedByGeneralLine (k := k) S) :
    closureDim (k := k) S + 2 ≤ (Module.finrank k T : WithBot ℕ∞) := by
  classical
  by_contra hlt
  obtain ⟨p, hpp, hps, hpd, H, hH, hHS⟩ := exists_component S hS hcone hlt
  haveI := hpp
  by_cases hN2 : 2 ≤ (Module.finrank k T)
  · have hBadDim := closureDim_bad_add_one_le S p H hH hHS
    have hle : ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ p) ≤ (Module.finrank k T) := by
      refine (ringKrullDim_quotient_le p).trans ?_
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
      simp
    by_cases hA : ((Module.finrank k T) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ p)
    · -- `p = 0`
      have hp0 : p = ⊥ := by
        by_contra hpbot
        obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpbot
        have hle1 : Ideal.span {f} ≤ p := (Ideal.span_singleton_le_iff_mem _).2 hf
        have h1 : ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ p) ≤
            ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ Ideal.span {f}) :=
          ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle1)
            (Ideal.Quotient.factor_surjective hle1)
        have h2 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
          (R := MvPolynomial (Fin (Module.finrank k T)) k) (r := f) (mem_nonZeroDivisors_of_ne_zero hf0)
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing] at h2
        simp only [ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card,
          ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h2
        have h3 : ((Module.finrank k T) : WithBot ℕ∞) + 1 ≤ (Module.finrank k T) :=
          (add_le_add_left (hA.trans h1) 1).trans h2
        have : (Module.finrank k T) + 1 ≤ (Module.finrank k T) := by exact_mod_cast h3
        omega
      have hH0 : H ≠ 0 := fun h => hH (h ▸ Ideal.zero_mem p)
      have hpoly : IsPolyFn (k := k) (fun st : T × T => eval (coords (k := k) st.1) H) := by
        simpa using (isPolyFn_eval (k := k) (V := T) H).comp_affine (LinearMap.fst k T T) 0
      obtain ⟨s0, hs0⟩ := exists_point_eval_ne_zero H hH0
      obtain ⟨st, hφ, hst⟩ := hav.exists_polyFn_ne_zero hpoly ⟨(s0, 0), hs0⟩
      have hmem : st.1 ∈ S := hHS st.1 (by intro f hf; rw [hp0] at hf; simp at hf; simp [hf]) hφ
      exact hst 1 0 (by simp) (by simpa using hmem)
    · have h1 := wb_add_one_le_of_lt _ (Module.finrank k T) (lt_of_not_ge hA)
      have hdim2 : closureDim (k := k) {t : T | (∀ f ∈ p, eval (coords (k := k) t) f = 0) ∧ t ∉ S} + 2
          ≤ ((Module.finrank k T) : WithBot ℕ∞) := by
        have := (add_le_add_left hBadDim 1)
        calc _ = closureDim (k := k) {t : T | (∀ f ∈ p, eval (coords (k := k) t) f = 0) ∧ t ∉ S}
              + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
          _ ≤ _ := by gcongr
          _ ≤ _ := h1
      have hBadCone : ∀ t ∈ {t : T | (∀ f ∈ p, eval (coords (k := k) t) f = 0) ∧ t ∉ S},
          ∀ c : k, c ≠ 0 → c • t ∈ {t : T | (∀ f ∈ p, eval (coords (k := k) t) f = 0) ∧ t ∉ S} := by
        rintro t ⟨ht1, ht2⟩ c hc
        refine ⟨fun f hf => ?_, fun hmem => ht2 ?_⟩
        · rw [coords_smul, ← Cone.eval_scale]; exact ht1 _ (hps c hc f hf)
        · have := hcone _ hmem c⁻¹ (inv_ne_zero hc)
          rwa [inv_smul_smul₀ hc] at this
      have hBadAv := LineAvoid.isGeneral_line_avoid _ hBadCone hdim2
      have hgen := hav.and (hBadAv.and (isGeneral_pair_linearIndependent hN2))
      obtain ⟨st, hst, hb, hind⟩ := hgen.exists
      let v : Fin 2 → T := ![st.1, st.2]
      have hind' : LinearIndependent k v := hind
      let P : Submodule k T := Submodule.span k (Set.range v)
      have hPrank : Module.finrank k P = 2 := by
        have := finrank_span_eq_card hind'
        simpa using this
      have hq : Module.finrank k (T ⧸ P) + 2 = Module.finrank k T := by
        have := Submodule.finrank_quotient_add_finrank P
        rwa [hPrank] at this
      set r' := Module.finrank k (T ⧸ P) with hr'
      let e := (Module.finBasis k (T ⧸ P)).equivFun
      let lam : Fin r' → (T →ₗ[k] k) := fun i => (LinearMap.proj i).comp (e.toLinearMap.comp P.mkQ)
      choose F hF using fun i => isPolyFn_linear (k := k) (lam i)
      have hFm0 : ∀ i, F i ∈ vanishingIdeal k ({0} : Set (Fin (Module.finrank k T) → k)) := by
        intro i
        rw [mem_vanishingIdeal_iff]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        have := hF i 0
        rw [coords_zero] at this
        rw [aeval_eq_eval']
        simpa using this.symm
      have hp0 : p ≤ vanishingIdeal k ({0} : Set (Fin (Module.finrank k T) → k)) :=
        Cone.le_vanishingIdeal_zero hpp.ne_top hps
      have hdim' : ((r' + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (Module.finrank k T)) k ⧸ p) := by
        apply wb_le_of_add_one_le
        have e2 : (r' + 1) + 1 = Module.finrank k T := by omega
        rw [e2]; exact hpd
      obtain ⟨y, hy0, hyp, hyF⟩ := Cone.exists_nonzero_point hp0 F hFm0 hdim'
      obtain ⟨t0, ht0⟩ := exists_coords_eq (k := k) (T := T) y
      have ht0V : ∀ f ∈ p, eval (coords (k := k) t0) f = 0 := by
        intro f hf; rw [ht0]; exact hyp f hf
      have hmk : P.mkQ t0 = 0 := by
        apply e.injective
        funext i
        have h1 : lam i t0 = eval (coords (k := k) t0) (F i) := hF i t0
        rw [ht0] at h1
        have := hyF i
        simp only [lam, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe] at h1
        simp only [map_zero, Pi.zero_apply]
        rw [h1]; exact this
      have ht0P : t0 ∈ P := (Submodule.Quotient.mk_eq_zero P).1 hmk
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 ht0P
      rw [Fin.sum_univ_two] at hc
      have hne : (c 0, c 1) ≠ (0, 0) := by
        intro h
        simp only [Prod.mk.injEq] at h
        apply hy0
        rw [← ht0, ← hc]
        simp [v, h.1, h.2, coords_zero]
      have hmemS : t0 ∈ S := by
        by_contra hnS
        exact hb (c 0) (c 1) hne (by
          have : c 0 • st.1 + c 1 • st.2 = t0 := by simpa [v] using hc
          rw [this]; exact ⟨ht0V, hnS⟩)
      exact hst (c 0) (c 1) hne (by
        have : c 0 • st.1 + c 1 • st.2 = t0 := by simpa [v] using hc
        rw [this]; exact hmemS)
  · have hSne : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      subst h
      apply hlt
      have : Subsingleton (MvPolynomial (Fin (Module.finrank k T)) k ⧸
          MvPolynomial.vanishingIdeal k (coords (k := k) '' (∅ : Set T))) :=
        Ideal.Quotient.subsingleton_iff.2 (by simp [vanishingIdeal_empty])
      unfold closureDim
      rw [ringKrullDim_eq_bot_of_subsingleton]
      simp
    obtain ⟨x, hx⟩ := hSne
    have hN01 : Module.finrank k T = 0 ∨ Module.finrank k T = 1 := by omega
    rcases hN01 with h0 | h1
    · have hsub : Subsingleton T := Module.finrank_zero_iff.1 h0
      obtain ⟨st, hst⟩ := hav.exists
      exact hst 1 0 (by simp) (by
        have : st.1 = x := Subsingleton.elim _ _
        simpa [this] using hx)
    · let i0 : Fin (Module.finrank k T) := ⟨0, by omega⟩
      have hpoly : IsPolyFn (k := k) (fun st : T × T => (Module.finBasis k T).coord i0 st.1) := by
        exact isPolyFn_linear (k := k) (((Module.finBasis k T).coord i0).comp (LinearMap.fst k T T))
      have hex : ∃ st : T × T, (Module.finBasis k T).coord i0 st.1 ≠ 0 :=
        ⟨(Module.finBasis k T i0, 0), by simp⟩
      obtain ⟨st, hφ, hst⟩ := hav.exists_polyFn_ne_zero hpoly hex
      have hs0 : st.1 ≠ 0 := fun h => hφ (by simp [h])
      obtain ⟨c, hcx⟩ := (finrank_eq_one_iff_of_nonzero' st.1 hs0).1 h1 x
      obtain ⟨e, hex'⟩ := (finrank_eq_one_iff_of_nonzero' st.1 hs0).1 h1 st.2
      by_cases hc : c = 0
      · subst hc
        rw [zero_smul] at hcx
        subst hcx
        refine hst e (-1) (by simp) ?_
        rw [← hex']; simpa using hx
      · refine hst 1 0 (by simp) ?_
        have := hcone x hx c⁻¹ (inv_ne_zero hc)
        rw [← hcx, inv_smul_smul₀ hc] at this
        simpa using this

end Main

end KLOS.Ji

end

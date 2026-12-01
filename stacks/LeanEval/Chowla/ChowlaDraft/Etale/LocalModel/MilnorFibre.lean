import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Central
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Monic
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MilnorIndep
import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.PencilData
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleAbelianBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.ShriekConstantCohomology
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MilnorFibre.Translate
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MilnorFibre.Mul

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The Milnor fibre at a bad point

Skeleton for node `LOC` of `BLUEPRINT-SS21.md` (replaces Lemma 2.6 of Sawin–Shusterman).

* `milnorFibre_equiv_model` (step (i)): at a bad point `x = (h₀, 0)` of the pencil
  `c ↦ U_{f + cT^t, t}`, with `g' = gcd(f + h₀, g)`, the Milnor-fibre cohomology equals that of the
  conical model at the origin (CRT splitting `N_g = N_{g'} N_{g*}`, the second factor lisse near
  `x`; translation `h' = h - h₀` since `g' ∣ f + h₀`).
* `exists_longExactAb_model` (step (ii)): the specialization long exact sequence of the model
  (VC, applied to `P^t × 𝔸^1_c` with its single non-acyclic point, the origin).
* `milnorFibre_vanishing`, `finrank_milnorFibre_le_*` (conclusion): `H^i(F_x) = 0` for
  `i ∉ {t-1, t}`, `dim H^{t-1} ≤ binom(d-2,t-1)`, `dim H^t ≤ binom(d-1,t) + binom(d-2,t-1)`.
  Proved here from (i), (ii), `hc_rootsNorm_one`, `hc_central`.
-/

section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **Step (i)**: étale-local factorization + translation.  `αs` are the (distinct) roots of
`g`, `h₀` the coefficients of a bad point, i.e. `d = #badRoots > t`. -/
theorem milnorFibre_equiv_model [IsAlgClosed k] [NeZero (ℓ : k)]
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ}
    (h₀ : Fin t → k) (m : Kummer.MilnorChoice t (badPoint h₀)) (m' : Kummer.MilnorChoice t 0)
    (i : ℤ) :
    Nonempty (Kummer.Hmil ℓ hk (pencilNorm αs f t) m i ≃ₗ[ZMod ℓ]
      Kummer.Hmil ℓ hk (rootsNorm (badRoots αs f h₀) t) m' i) := by
  obtain ⟨R, hR, hpe⟩ := pencilNorm_eq αs f h₀
  rw [hpe]
  obtain ⟨e₁⟩ := hmil_mul_of_eval_ne_zero (ℓ := ℓ) hk
    (translate (-h₀) (rootsNorm (badRoots αs f h₀) t)) R hR m m i
  have hx : (0 : Fin (t + 1) → k) = badPoint h₀ + badPoint (-h₀) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [badPoint]
  obtain ⟨e₂⟩ := hmil_translate (ℓ := ℓ) hk (-h₀) (rootsNorm (badRoots αs f h₀) t) hx m m' i
  exact ⟨e₁.trans e₂⟩

/-- Transport of a long exact sequence along additive equivalences of its terms. -/
def _root_.ChowlaDraft.VanishingCycles.LongExactAb.congr
    {A B D A' B' : ℤ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (D i)] [∀ i, AddCommGroup (A' i)] [∀ i, AddCommGroup (B' i)]
    (L : VanishingCycles.LongExactAb A B D) (eA : ∀ i, A i ≃+ A' i) (eB : ∀ i, B i ≃+ B' i) :
    VanishingCycles.LongExactAb A' B' D where
  a i := ((eB i).toAddMonoidHom.comp (L.a i)).comp (eA i).symm.toAddMonoidHom
  b i := (L.b i).comp (eB i).symm.toAddMonoidHom
  d i := ((eA (i + 1)).toAddMonoidHom.comp (L.d i))
  exact_ab i := by
    intro y
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [L.exact_ab i ((eB i).symm y)]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(eA i) x, by simp [hx]⟩
    · rintro ⟨x, hx⟩
      exact ⟨(eA i).symm x, by simpa using congrArg (eB i).symm hx⟩
  exact_bd i := by
    intro y
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [map_eq_zero_iff _ (eA (i + 1)).injective, L.exact_bd i y]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(eB i) x, by simp [hx]⟩
    · rintro ⟨x, hx⟩
      exact ⟨(eB i).symm x, by simpa using hx⟩
  exact_da i := by
    intro y
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [map_eq_zero_iff _ (eB (i + 1)).injective, L.exact_da i ((eA (i + 1)).symm y)]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by simpa using congrArg (eA (i + 1)) hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, by simp [← hx]⟩

/-- Transport of the third term of a long exact sequence along additive equivalences. -/
def _root_.ChowlaDraft.VanishingCycles.LongExactAb.congrD
    {A B D D' : ℤ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (D i)] [∀ i, AddCommGroup (D' i)]
    (L : VanishingCycles.LongExactAb A B D) (eD : ∀ i, D i ≃+ D' i) :
    VanishingCycles.LongExactAb A B D' where
  a := L.a
  b i := (eD i).toAddMonoidHom.comp (L.b i)
  d i := (L.d i).comp (eD i).symm.toAddMonoidHom
  exact_ab i := by
    intro y
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [map_eq_zero_iff _ (eD i).injective]
    exact L.exact_ab i y
  exact_bd i := by
    intro y
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [L.exact_bd i ((eD i).symm y)]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by simp [hx]⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, by simpa using congrArg (eD i).symm hx⟩
  exact_da i := by
    intro y
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [L.exact_da i y]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(eD i) x, by simpa using hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨(eD i).symm x, by simpa using hx⟩

/-- The pencil norm with `f = 0` is the root norm. -/
theorem pencilNorm_zero (αs : Multiset k) (t : ℕ) : pencilNorm αs 0 t = rootsNorm αs t := by
  simp [pencilNorm, rootsNorm]

/-- The bad point attached to `0` is the origin. -/
theorem badPoint_zero (t : ℕ) : badPoint (0 : Fin t → k) = 0 := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [badPoint]

/-- For `f = 0`, a bad parameter `h₀` (more than `t` roots of `Σ h₀_j X^j` among the distinct
`αs`) is zero. -/
theorem eq_zero_of_lt_card_badRoots {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ}
    (h₀ : Fin t → k) (h : t < Multiset.card (badRoots αs 0 h₀)) : h₀ = 0 := by
  classical
  set p : Polynomial k := ∑ j : Fin t, Polynomial.C (h₀ j) * Polynomial.X ^ (j : ℕ) with hp
  have hnd' : (badRoots αs 0 h₀).Nodup := by
    unfold badRoots; exact hnd.filter _
  have hcard : (badRoots αs 0 h₀).toFinset.card = Multiset.card (badRoots αs 0 h₀) :=
    Multiset.toFinset_card_of_nodup hnd'
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
      (s := (badRoots αs 0 h₀).toFinset) ?_ fun x hx => ?_
    · refine (Polynomial.degree_sum_fin_lt h₀).trans_le ?_
      rw [hcard]; exact_mod_cast h.le
    · rw [Multiset.mem_toFinset] at hx
      unfold badRoots at hx
      rw [Multiset.mem_filter] at hx
      have := hx.2
      simpa [hp, Polynomial.eval_finset_sum] using this
  funext j
  have := congrArg (fun q => q.coeff (j : ℕ)) hp0
  simp only [hp, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at this
  simpa [Fin.val_inj] using this

/-- For `f = 0` and `t < #αs`, the bad set is a singleton. -/
noncomputable abbrev badSetUnique {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ}
    (htd : t < Multiset.card αs) : Unique (BadSet αs 0 t) where
  default := ⟨0, by
    classical
    have : badRoots αs 0 (0 : Fin t → k) = αs := by
      unfold badRoots; simp
    rw [this]; exact htd⟩
  uniq h := Subtype.ext (eq_zero_of_lt_card_badRoots hnd h.1 h.2)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology VanishingCycles in
/-- **Geometric input of step (ii)** (the data to which VC `exists_longExactAb_specialization`
is applied): `X = ℙ^t × 𝔸¹_c` over `S` = strict henselization of `𝔸¹` at `0`, `K = j_! L_G`,
`G = rootsNorm αs t`, `C = {origin}`; `η` a geometric generic point, `ι` the special fibre.

Proof (LEAD): the case `f = 0` of `exists_pencilData` (MainEstimate/PencilData.lean): there
`pencilNorm αs 0 t = rootsNorm αs t`, `BadSet αs 0 t` is a singleton `{0}` (a polynomial of degree `< t`
vanishing at `> t` points is zero), and the Milnor fibre at `badPoint 0 = 0` is independent of the
`MilnorChoice` (`hmil_choice_indep`). Original outline:
1. build `SpecializationSetup` (trait = strict henselization of `𝔸¹` at `0`, geometric generic point,
   special fibre `X_0`) and `IsProper f` (`ℙ^t × S → S`);
2. `hloc`: every point of the special fibre except the origin is locally acyclic (relative SNC of the
   arrangement ∪ boundary: Lemma 2.4, `pencil_isUniversallyLocallyAcyclicRelative`, GEN; fibres
   `c ≠ 0` via scaling);
3. `hzero`: the stalk of `j_! L` at the origin vanishes (origin lies in the boundary);
4. the special-fibre term is `Kummer.Hc k ℓ (fibrePoly G 0)` (compactification independence of `H_c`),
   the generic one is `H_c` at `c̄`, `≅` that at `c = 1` by `𝔾_m`-scaling;
5. the `D` term is `Kummer.Hmil` (`MilnorFibreData` vs `MilnorChoice`: affine chart near the origin). -/
theorem exists_modelData [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ}
    (htd : t < Multiset.card αs) (m₀ : Kummer.MilnorChoice t 0) :
    ∃ (X S T Z : Scheme.{u}) (f : X ⟶ S) (η : T ⟶ S) (ι : Z ⟶ X) (_ : IsProper f)
      (_ : SpecializationSetup f η ι) (B : BigEtaleSite.{u}) (hX : B.Contains X)
      (hS : B.Contains S) (K : smallEtaleDerivedCategory X) (_ : (ℓ : ℤ) • 𝟙 K = 0)
      (m₁ : ℤ) (_ : K.IsGE m₁)
      (C : Set Z) (_ : C.Finite)
      (_ : ∀ z : GeometricPoint Z, Disjoint (Set.range z.hom) C →
        IsLocallyAcyclicAt B hX hS f K (z.map ι))
      (_ : ∀ z : GeometricPoint Z, Set.range z.hom ⊆ C →
        IsZero ((smallEtaleDerivedStalkAb (z.map ι).hom).obj K))
      (m : ∀ c : C, MilnorFibreData (f := f) (η := η) ι B hX hS c.1),
      (∀ i, Nonempty (cohomologyGroup Z ((smallEtaleDerivedPullbackAb ι).obj K) i ≃+
        Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i)) ∧
      (∀ i, Nonempty (cohomologyGroup (genericFibre f η)
        ((smallEtaleDerivedPullbackAb (genericFibreToSource f η)).obj K) i ≃+
        Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i)) ∧
      (∀ i, Nonempty ((∀ c : C, cohomologyGroup (m c).fibre (MilnorFibreData.restrict f η ι (m c) K) i)
        ≃+ Kummer.Hmil ℓ hk (rootsNorm αs t) m₀ i)) := by
  classical
  letI := badSetUnique hnd htd
  have hbad : ∀ h : BadSet αs 0 t, badPoint h.1 = 0 := fun h => by
    rw [Subsingleton.elim h default]; exact badPoint_zero t
  let mc : ∀ h : BadSet αs 0 t, Kummer.MilnorChoice t (badPoint h.1) := fun h =>
    cast (congrArg (Kummer.MilnorChoice t) (hbad h).symm) m₀
  have key : ∀ (x : Fin (t + 1) → k) (hx : x = 0) (i : ℤ),
      Nonempty (Kummer.Hmil ℓ hk (rootsNorm αs t)
        (cast (congrArg (Kummer.MilnorChoice t) hx.symm) m₀) i ≃+
        Kummer.Hmil ℓ hk (rootsNorm αs t) m₀ i) := by
    intro x hx i
    subst hx
    exact ⟨AddEquiv.refl _⟩
  obtain ⟨X, S, T, Z, f', η, ι, hp, hs, B, hX, hS, K, hK, m₁, hKm, C, hC, hloc, hzero, mm, hA,
    hB, hD⟩ := exists_pencilData (ℓ := ℓ) hℓ2 hk hℓK hnd (0 : Polynomial k) htd.le mc
  rw [pencilNorm_zero] at hA
  refine ⟨X, S, T, Z, f', η, ι, hp, hs, B, hX, hS, K, hK, m₁, hKm, C, hC, hloc, hzero, mm,
    hA, hB, fun i => ?_⟩
  have hD' : ∀ G : MvPolynomial (Fin (t + 1)) k, G = rootsNorm αs t →
      (∀ i, Nonempty ((∀ c : C, cohomologyGroup (mm c).fibre
          (MilnorFibreData.restrict f' η ι (mm c) K) i) ≃+
        ∀ h₀ : BadSet αs 0 t, Kummer.Hmil ℓ hk G (mc h₀) i)) →
      Nonempty ((∀ c : C, cohomologyGroup (mm c).fibre
          (MilnorFibreData.restrict f' η ι (mm c) K) i) ≃+
        Kummer.Hmil ℓ hk (rootsNorm αs t) m₀ i) := by
    intro G hG h
    subst hG
    exact ⟨(h i).some.trans ((AddEquiv.piUnique _).trans (key _ (hbad default) i).some)⟩
  exact hD' _ (pencilNorm_zero αs t) hD

/-- **Geometric form of step (ii)**: VC (`exists_longExactAb_specialization`) applied to
`P^t × 𝔸¹_c → 𝔸¹_c` (localized/strictly henselized at `c = 0`) with `K = j_! L_G`: the only point
not locally acyclic is the origin (SNC check as in Lemma 2.4; fibres `c ≠ 0` via GEN/scaling), and
`K_0 = 0`.  The special-fibre term is identified with `H^i_c(U'_0, L)` and the geometric generic
fibre term with `H^i_c(U'_{c̄}, L) ≅ H^i_c(U'_1, L)` (`𝔾_m`-scaling equivariance). -/
theorem exists_longExactAb_model_geometric [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ}
    (htd : t < Multiset.card αs) (m : Kummer.MilnorChoice t 0) :
    ∃ (A B : ℤ → Type (u + 1)) (_ : ∀ i, AddCommGroup (A i)) (_ : ∀ i, AddCommGroup (B i)),
      Nonempty (VanishingCycles.LongExactAb A B (fun i => Kummer.Hmil ℓ hk (rootsNorm αs t) m i)) ∧
      (∀ i, Nonempty (A i ≃+ Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i)) ∧
      (∀ i, Nonempty (B i ≃+ Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i)) := by
  obtain ⟨X, S, T, Z, f, η, ι, hp, hsetup, B, hX, hS, K, hK, m₁, hKm, C, hC, hloc, hzero, mm, hA,
    hB, hD⟩ := exists_modelData (ℓ := ℓ) hℓ2 hℓK hk hnd htd m
  obtain ⟨L⟩ := VanishingCycles.exists_longExactAb_specialization f η ι hsetup B hX hS K ℓ
    (Fact.out : ℓ.Prime).pos hK m₁ hKm C hC hloc hzero mm
  exact ⟨_, _, inferInstance, inferInstance,
    ⟨L.congrD fun i => (hD i).some⟩, hA, hB⟩

/-- **Step (ii)**: the specialization long exact sequence of the model,
`… → H^i_c(U'_0) → H^i_c(U'_1) → H^i(F_0) → H^{i+1}_c(U'_0) → …`, for `t < d = deg g'`. -/
theorem exists_longExactAb_model [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ}
    (htd : t < Multiset.card αs) (m : Kummer.MilnorChoice t 0) :
    Nonempty (VanishingCycles.LongExactAb
      (fun i => Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i)
      (fun i => Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i)
      (fun i => Kummer.Hmil ℓ hk (rootsNorm αs t) m i)) := by
  obtain ⟨A, B, _, _, ⟨L⟩, hA, hB⟩ := exists_longExactAb_model_geometric (ℓ := ℓ) hℓ2 hℓK hk hnd htd m
  exact ⟨L.congr (fun i => (hA i).some) (fun i => (hB i).some)⟩

/-- Cohomology of the Milnor fibre of the model: vanishing outside `{t-1, t}` and the dimension
bounds, derived from the long exact sequence and the two fibres. -/
theorem milnorFibre_model_bounds [IsAlgClosed k] (F₀ : Type*) [Field F₀] [Finite F₀] [Algebra F₀ k] [Algebra.IsAlgebraic F₀ k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (htd : t < Multiset.card αs) (m : Kummer.MilnorChoice t 0) (i : ℤ) :
    (i ≠ (t : ℤ) - 1 → i ≠ t → Subsingleton (Kummer.Hmil ℓ hk (rootsNorm αs t) m i)) ∧
    (i = (t : ℤ) - 1 → Module.finrank (ZMod ℓ) (Kummer.Hmil ℓ hk (rootsNorm αs t) m i) ≤
        (Multiset.card αs - 2).choose (t - 1)) ∧
    (i = t → Module.finrank (ZMod ℓ) (Kummer.Hmil ℓ hk (rootsNorm αs t) m i) ≤
        (Multiset.card αs - 1).choose t + (Multiset.card αs - 2).choose (t - 1)) := by
  haveI : NeZero (ℓ : k) := ⟨hℓK.ne_zero⟩
  obtain ⟨L⟩ := exists_longExactAb_model (ℓ := ℓ) hℓ2 hℓK hk hnd htd m
  have hB := hc_rootsNorm_one (ℓ := ℓ) F₀ hℓ2 hℓK hk hnd htd.le
  have hA := hc_central (ℓ := ℓ) F₀ hℓ2 hℓK hk hnd ht htd.le
  have key := L.finrank_D_le (ℓ := ℓ) i
  haveI := key.1
  have hfa : ∀ j : ℤ, (j ≠ t → j ≠ t + 1 →
      Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk j) = 0) := by
    intro j h1 h2
    haveI := (hA j).1 h1 h2
    exact Module.finrank_zero_of_subsingleton
  have hfb : ∀ j : ℤ, j ≠ t →
      Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk j) = 0 := by
    intro j h1
    haveI := (hB j).1 h1
    exact Module.finrank_zero_of_subsingleton
  refine ⟨fun h1 h2 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · have e1 := hfb i h2
    have e2 := hfa (i + 1) (by omega) (by omega)
    have : Module.finrank (ZMod ℓ) (Kummer.Hmil ℓ hk (rootsNorm αs t) m i) = 0 := by
      have := key.2
      omega
    exact Module.finrank_zero_iff.1 this
  · have e1 := hfb i (by omega)
    have e2 := ((hA (i + 1)).2 (Or.inl (by omega)))
    have := (key).2
    have e3 : (i + 1) = (t : ℤ) := by omega
    omega
  · have e1 := ((hB i).2 h1)
    have e2 := ((hA (i + 1)).2 (Or.inr (by omega)))
    have := (key).2
    omega

/-- The Milnor fibre cohomology of the model is finite: it sits in the specialization sequence
between two (finite) compactly supported cohomology groups (`LongExactAb.finrank_D_le`). This replaces
Deligne's finiteness theorem for nearby cycles. -/
theorem finite_hmil_model [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ}
    (htd : t < Multiset.card αs) (m : Kummer.MilnorChoice t 0) (i : ℤ) :
    Module.Finite (ZMod ℓ) (Kummer.Hmil ℓ hk (rootsNorm αs t) m i) := by
  obtain ⟨L⟩ := exists_longExactAb_model (ℓ := ℓ) hℓ2 hℓK hk hnd htd m
  exact (L.finrank_D_le (ℓ := ℓ) i).1

/-- The Milnor fibre cohomology of the pencil at a bad point is finite (`finite_hmil_model` and the
étale-local comparison `milnorFibre_equiv_model`). -/
theorem finite_hmil_bad [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ}
    (h₀ : Fin t → k) (hd : t < Multiset.card (badRoots αs f h₀))
    (m : Kummer.MilnorChoice t (badPoint h₀)) (i : ℤ) :
    Module.Finite (ZMod ℓ) (Kummer.Hmil ℓ hk (pencilNorm αs f t) m i) := by
  have hnd' : (badRoots αs f h₀).Nodup := by
    classical
    exact hnd.filter _
  obtain ⟨m'⟩ : Nonempty (Kummer.MilnorChoice t (0 : Fin (t + 1) → k)) :=
    Kummer.nonempty_milnorChoice t 0
  haveI : NeZero (ℓ : k) := ⟨hℓK.ne_zero⟩
  obtain ⟨e⟩ := milnorFibre_equiv_model (ℓ := ℓ) hk hnd f h₀ m m' i
  haveI := finite_hmil_model (ℓ := ℓ) hℓ2 hℓK hk hnd' hd m' i
  exact Module.Finite.equiv e.symm

/-- **Conclusion** for the original pencil at a bad point `(h₀, 0)` (`d = deg gcd(f+h₀, g) > t`):
`H^i(F_x, K) = 0` for `i ∉ {t-1, t}`, `dim H^{t-1} ≤ binom(d-2, t-1)`,
`dim H^t ≤ binom(d-1, t) + binom(d-2, t-1)`. -/
theorem milnorFibre_bounds [IsAlgClosed k] (F₀ : Type*) [Field F₀] [Finite F₀] [Algebra F₀ k] [Algebra.IsAlgebraic F₀ k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ}
    (ht : 1 ≤ t) (h₀ : Fin t → k) (hd : t < Multiset.card (badRoots αs f h₀))
    (m : Kummer.MilnorChoice t (badPoint h₀)) (i : ℤ) :
    (i ≠ (t : ℤ) - 1 → i ≠ t → Subsingleton (Kummer.Hmil ℓ hk (pencilNorm αs f t) m i)) ∧
    (i = (t : ℤ) - 1 → Module.finrank (ZMod ℓ) (Kummer.Hmil ℓ hk (pencilNorm αs f t) m i) ≤
        (Multiset.card (badRoots αs f h₀) - 2).choose (t - 1)) ∧
    (i = t → Module.finrank (ZMod ℓ) (Kummer.Hmil ℓ hk (pencilNorm αs f t) m i) ≤
        (Multiset.card (badRoots αs f h₀) - 1).choose t +
          (Multiset.card (badRoots αs f h₀) - 2).choose (t - 1)) := by
  have hnd' : (badRoots αs f h₀).Nodup := by
    classical
    exact hnd.filter _
  obtain ⟨m'⟩ : Nonempty (Kummer.MilnorChoice t (0 : Fin (t + 1) → k)) :=
    Kummer.nonempty_milnorChoice t 0
  haveI : NeZero (ℓ : k) := ⟨hℓK.ne_zero⟩
  obtain ⟨e⟩ := milnorFibre_equiv_model (ℓ := ℓ) hk hnd f h₀ m m' i
  obtain ⟨h1, h2, h3⟩ := milnorFibre_model_bounds (ℓ := ℓ) F₀ hℓ2 hℓK hk hnd' ht hd m' i
  refine ⟨fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · haveI := h1 a b
    exact e.toEquiv.subsingleton
  · rw [e.finrank_eq]; exact h2 a
  · rw [e.finrank_eq]; exact h3 a

end LocalModel
end ChowlaDraft

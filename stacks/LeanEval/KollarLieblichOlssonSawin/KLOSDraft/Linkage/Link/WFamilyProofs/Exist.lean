module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.WFamilyProofs.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.WFamilyProofs.Cotangent
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Embed
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Jets
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Glue
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.Linear

set_option maxSynthPendingDepth 3

/-!
# Existence of `L`-iscis for `L-8.8.4`

* `exists_lisci_missing`: for a closed point `q ∉ P` there is `W ∈ 𝒲(Z,P)` with `q ∉ W`.
* `exists_lisci_jets`: for `p ∈ P` the stalk ideals `(I_W)_p`, `W ∈ 𝒲(Z,P)`, generate `𝔪_p`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme IsLocalRing

universe u

namespace KLOS.Link.WF

open KLOS.Link KLOS.Link.Res KLOS.Link.Res.BP

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-- `dim Z + r < n` gives a natural `d ≥ dim Z` with `d < n - r`. -/
theorem exists_nat_dim_le {n r : ℕ} (Z : Set X) (hrn : r < n)
    (h : topologicalKrullDim Z + r < n) : ∃ d : ℕ, topologicalKrullDim Z ≤ d ∧ d < n - r := by
  generalize topologicalKrullDim Z = D at h ⊢
  induction D using WithBot.recBotCoe with
  | bot => exact ⟨0, bot_le, by omega⟩
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      have e : ((⊤ : ℕ∞) : WithBot ℕ∞) + (r : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_natCast, ← WithBot.coe_add, top_add]
      rw [e] at h
      have := WithBot.coe_lt_coe.1 (h.trans_eq (WithBot.coe_natCast n).symm)
      simp at this
    | coe a =>
      refine ⟨a, by exact_mod_cast le_rfl, ?_⟩
      have : a + r < n := by exact_mod_cast h
      omega

/-- General tuples in `V_m(P)^{n-r}` are good: prime divisors, `P ⊆ W`, `W` irreducible of dimension
`r`, and no common zero on `Z ∖ P`. -/
theorem good_general [CharZero k] [IsProper f] {n r : ℕ} (h : Hr X k f n r)
    (L : X.Modules) [IsInvertibleModule X L] (hL : Scheme.Modules.IsAmple X L)
    (P : Set X) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x})
    (Z : Set X) (hZ : IsClosed Z) {d : ℕ} (hd : topologicalKrullDim Z ≤ d) (hdc : d < n - r) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ [FiniteDimensional k (VP f L P m)],
      IsGeneral (k := k) (V := Fin (n - r) → VP f L P m) (fun s =>
        ((∃ H : Fin (n - r) → CodimOne X,
            ∀ i, PD (H i) = KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s i))) ∧
          IsIrreducible (tupleLocus f L s) ∧
          topologicalKrullDim (tupleLocus f L s) = ((n - (n - r) : ℕ) : WithBot ℕ∞)) ∧
        P ⊆ tupleLocus f L s ∧
        ∀ x ∈ Z, x ∉ P → ∃ i, x ∉ KLOS.Bertini.zeroLocus (tensorPowModule X L m) (sec (s i))) := by
  have hr : 0 < r := by rcases h.adm with rfl | ⟨rfl, _⟩ <;> norm_num
  have hr1 : r < n := by have := h.lt; omega
  obtain ⟨m₁, h1⟩ := KLOS.Bertini.bertini_tuple_irreducible f L h.np h.dim hL P hPf hPc (n - r)
    (by omega)
  obtain ⟨m₂, h2⟩ := general_tuple_misses f L hL P hPf hPc Z hZ hd (n - r) hdc
  refine ⟨max m₁ m₂, fun m hm _ => ?_⟩
  have g1 := h1 m (le_trans (le_max_left _ _) hm)
  have g2 := h2 m (le_trans (le_max_right _ _) hm)
  refine (g1.and g2).mono fun s ⟨⟨hH, hP, hirr, hdim⟩, hmiss⟩ => ?_
  exact ⟨⟨hH, hirr, hdim⟩, hP, hmiss⟩

/-- A closed point `q ∉ P` is missed by some `W ∈ 𝒲(Z, P)`. -/
theorem exists_lisci_missing {n r : ℕ} (h : Hr X k f n r) {H₀ : CodimOne X}
    (h₀ : saOf X H₀ H₀) (Z : Set X) (hZ : IsClosed Z) (hZd : topologicalKrullDim Z + r < n)
    (P : Set X) (hP : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x}) (hPZ : P ⊆ Z)
    (q : X) (hq : IsClosed {q}) (hqP : q ∉ P) :
    ∃ W : Set X, IsLisci (saOf X) n r H₀ W ∧ Z ∩ W = P ∧ q ∉ W := by
  classical
  haveI : CharZero k := h.np.charZero
  haveI : IsProper f := isProper_of_isProjectiveHom h.np.proj
  haveI : Infinite k := CharZero.infinite k
  have hr : 0 < r := by rcases h.adm with rfl | ⟨rfl, _⟩ <;> norm_num
  have hr1 : r < n := by have := h.lt; omega
  obtain ⟨L, hLinv, hL, hQL⟩ := exists_ample_inQL h.np h₀
  have hL' := modulesIsAmple_of_isAmple L hL
  obtain ⟨d, hd, hdc⟩ := exists_nat_dim_le Z hr1 hZd
  obtain ⟨m₁, h1⟩ := good_general h L hL' P hP hPc Z hZ hd hdc
  obtain ⟨m₂, h2⟩ := good_general h L hL' P hP hPc {q} hq (KLOS.Link.Res.dim_singleton q).le (d := 0)
    (by omega)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = max (max m₁ m₂) 1 :=
    ⟨(max (max m₁ m₂) 1).toNat, Int.toNat_of_nonneg (le_trans (by norm_num) (le_max_right _ _))⟩
  have ha1 : 1 ≤ a := by
    have : (1 : ℤ) ≤ a := by rw [ha]; exact le_max_right _ _
    exact_mod_cast this
  haveI := finiteDimensional_vanishingSections f L P (a : ℤ)
  have g1 := h1 (a : ℤ) (by rw [ha]; exact le_trans (le_max_left _ _) (le_max_left _ _))
  have g2 := h2 (a : ℤ) (by rw [ha]; exact le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨s, ⟨hs1, hPW, hmiss⟩, -, -, hqmiss⟩ := (g1.and g2).exists
  refine ⟨tupleLocus f L s, lisci_of_tuple f L h hL hQL P a ha1 s hs1, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hxZ, hxW⟩
      by_contra hxP
      obtain ⟨i, hi⟩ := hmiss x hxZ hxP
      exact hi (Set.mem_iInter.1 hxW i)
    · intro hx
      exact ⟨hPZ hx, hPW hx⟩
  · intro hqW
    obtain ⟨i, hi⟩ := hqmiss q rfl hqP
    exact hi (Set.mem_iInter.1 hqW i)

/-- The stalk ideals at `p ∈ P` of the `W ∈ 𝒲(Z, P)` generate the maximal ideal. -/
theorem exists_lisci_jets {n r : ℕ} (h : Hr X k f n r) {H₀ : CodimOne X}
    (h₀ : saOf X H₀ H₀) (Z : Set X) (hZ : IsClosed Z) (hZd : topologicalKrullDim Z + r < n)
    (P : Set X) (hP : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x}) (hPZ : P ⊆ Z)
    (p : X) (hp : p ∈ P) :
    maximalIdeal (X.presheaf.stalk p) ≤
      ⨆ W ∈ {W : Set X | IsLisci (saOf X) n r H₀ W ∧ Z ∩ W = P},
        IdealSheafData.stalk (redIdeal W) p := by
  classical
  haveI : CharZero k := h.np.charZero
  haveI : IsProper f := isProper_of_isProjectiveHom h.np.proj
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : Infinite k := CharZero.infinite k
  have hr : 0 < r := by rcases h.adm with rfl | ⟨rfl, _⟩ <;> norm_num
  have hr1 : r < n := by have := h.lt; omega
  obtain ⟨L, hLinv, hL, hQL⟩ := exists_ample_inQL h.np h₀
  have hL' := modulesIsAmple_of_isAmple L hL
  obtain ⟨d, hd, hdc⟩ := exists_nat_dim_le Z hr1 hZd
  obtain ⟨m₁, h1⟩ := good_general h L hL' P hP hPc Z hZ hd hdc
  set D := Module.finrank (ResidueField (X.presheaf.stalk p))
    (CotangentSpace (X.presheaf.stalk p)) with hDdef
  have hge : n ≤ D := le_finrank_cotangent f h.dim p (hPc p hp)
  have hc0 : n - r ≤ D := by omega
  obtain ⟨m₃, h3⟩ := jets_general f L hL' P hP hPc p hp (RingHom.id _) Function.surjective_id D le_rfl
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = max (max m₁ m₃) 1 :=
    ⟨(max (max m₁ m₃) 1).toNat, Int.toNat_of_nonneg (le_trans (by norm_num) (le_max_right _ _))⟩
  have ha1 : 1 ≤ a := by
    have : (1 : ℤ) ≤ a := by rw [ha]; exact le_max_right _ _
    exact_mod_cast this
  haveI := finiteDimensional_vanishingSections f L P (a : ℤ)
  have g1 := h1 (a : ℤ) (by rw [ha]; exact le_trans (le_max_left _ _) (le_max_left _ _))
  have g3 := h3 (a : ℤ) (by rw [ha]; exact le_trans (le_max_right _ _) (le_max_left _ _))
  have hDpos : 0 < D := by omega
  haveI : NeZero D := ⟨hDpos.ne'⟩
  have hpos : 0 < n - r := by omega
  let σ : Fin D → Fin (n - r) → Fin D := fun i j => i + Fin.castLE hc0 j
  have σinj : ∀ i, Function.Injective (σ i) :=
    fun i => (add_right_injective i).comp (Fin.castLE_injective hc0)
  have σ0 : ∀ i, σ i ⟨0, hpos⟩ = i := by
    intro i
    simp only [σ]
    rw [show Fin.castLE hc0 ⟨0, hpos⟩ = 0 from Fin.ext (by simp), add_zero]
  have key := IsGeneral.forall_finite (k := k) (V := Fin D → VP f L P (a : ℤ)) (fun i : Fin D =>
    BP.isGeneral_of_surjective (k := k)
      (LinearMap.funLeft k (VP f L P (a : ℤ)) (σ i))
      (LinearMap.funLeft_surjective_of_injective _ _ _ (σinj i)) g1)
  obtain ⟨u, hu1, hu3⟩ := (key.and g3).exists
  choose t ht using fun i => exists_stalk_zeroScheme_eq_span (tensorPowModule X L (a : ℤ)) (sec (u i)) p
  obtain ⟨htm, hind⟩ := hu3 t ht
  have hspan : Ideal.span (Set.range t) = maximalIdeal (X.presheaf.stalk p) :=
    span_eq_maximalIdeal_of_indep t htm hind rfl
  rw [← hspan, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨hs1, hPW, hmiss⟩ := hu1 i
  have hW : IsLisci (saOf X) n r H₀ (tupleLocus f L (fun j => u (σ i j))) :=
    lisci_of_tuple f L h hL hQL P a ha1 _ hs1
  have hZW : Z ∩ tupleLocus f L (fun j => u (σ i j)) = P := by
    ext x
    constructor
    · rintro ⟨hxZ, hxW⟩
      by_contra hxP
      obtain ⟨j, hj⟩ := hmiss x hxZ hxP
      exact hj (Set.mem_iInter.1 hxW j)
    · intro hx
      exact ⟨hPZ hx, hPW hx⟩
  have hsp := span_le_stalk_redIdeal (tensorPowModule X L (a : ℤ))
    (fun j => sec (u (σ i j))) p (fun j => t (σ i j)) (fun j => ht (σ i j))
  have hmem : t i ∈ Ideal.span (Set.range fun j => t (σ i j)) :=
    Ideal.subset_span (show t i ∈ Set.range fun j => t (σ i j) from ⟨⟨0, hpos⟩, by simp only [σ0]⟩)
  have hle : IdealSheafData.stalk (redIdeal (tupleLocus f L (fun j => u (σ i j)))) p ≤
      ⨆ W ∈ {W : Set X | IsLisci (saOf X) n r H₀ W ∧ Z ∩ W = P},
        IdealSheafData.stalk (redIdeal W) p :=
    le_iSup₂_of_le (f := fun W (_ : W ∈ {W : Set X | IsLisci (saOf X) n r H₀ W ∧ Z ∩ W = P}) =>
      IdealSheafData.stalk (redIdeal W) p) (tupleLocus f L (fun j => u (σ i j))) ⟨hW, hZW⟩ le_rfl
  exact hle (hsp hmem)

end KLOS.Link.WF

end

module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.TwE.Basic
public import CFSG.Timmesfeld.Orders.ExceptionalTwistedBruhat
public import CFSG.LieType.Chevalley.GraphFixedOrbitCollection
public import CFSG.LieType.Chevalley.GraphFixedBruhatEquivariance
public import CFSG.LieType.Chevalley.FoldedLengthSigns
public import CFSG.LieType.Chevalley.GraphFixedRankOneScalar
public import CFSG.LieType.Chevalley.GraphFixedCompatibleDiagonal
public import CFSG.LieType.Chevalley.LangWeylChamberStabilizers

/-!
# Node family `lf-TwE-decomp`: `C` is a bounded product of conjugates of relative simple root groups

Mirror of `E/Decomp.lean` (`ex_decomp`).  Corpus: `fixed_root_Bruhat_decomposition`
(`B = T·U`, `C = ⋃_{w ∈ relWeylTwist} B n_w B`), `fixed_positive_orbit_collection`
(`U = ∏` over positive orbits of `rootSpan O ⊓ twistedFixedGroup`) and
`exists_eq_canonicalRep_conj_orbitX` (each factor is `n_w · orbitX a c · n_w⁻¹`), torus:
`graphFixedRootTorus_eq_compatTorus`, `list_prod_orbitH` (`T = ∏ₐ orbitH a (s a)`), and
`orbitH a u = orbitRankOneHomFixed (sl2Diag u)`, `orbitN a 1 = canonicalRep (orbitReflection a)`,
`canonicalRep` along a reduced word of `w ∈ relWeylTwist` is a product of `orbitN a 1`
(`fixed_root_monomial_quotient`: `graphFixedRootMonomial = T ⊔ ⟨orbitN a 1⟩`).
Each of `orbitH a u`, `orbitN a 1` is a product of ≤ 5 factors `X Y X Y X` (rank one,
`orbitRankOneHomFixed_sl2Upper/Lower/Diag`).
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.TwE

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.A NikolovSegal.Quasisimple.LargeField.E
open scoped Pointwise

open scoped Classical in
/-- Root element with `K`-valued parameter (`1` if the parameter is outside `F_a`). -/
@[expose] def twdecomp_rootK (t : TwistTag) (K : Type) [Field K] [Finite K] (σ : K ≃+* K)
    (sg : Bool) (a : Fin t.foldedTag.rank) (c : K) : TwC t K σ :=
  if h : c ∈ orbitField t K σ.toRingHom a then twRoot t K σ sg a ⟨c, h⟩ else 1

/-- Pattern product with `K`-valued parameters. -/
@[expose] def twdecomp_patK (t : TwistTag) (K : Type) [Field K] [Finite K] (σ : K ≃+* K) {n : ℕ}
    (a : Fin n → Fin t.foldedTag.rank) (sg : Fin n → Bool) (g : Fin n → TwC t K σ)
    (c : Fin n → K) : TwC t K σ :=
  prodFin fun j => g j * twdecomp_rootK t K σ (sg j) (a j) (c j) * (g j)⁻¹

/-- Uniform pattern realisation of a family of sets. -/
@[expose] def twdecomp_Cov (t : TwistTag)
    (X : ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K), Set (ModGL t.tag K)) (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K),
    ∃ (a : Fin n → Fin t.foldedTag.rank) (sg : Fin n → Bool) (g : Fin n → TwC t K σ),
      ∀ x ∈ X K σ, ∃ c : Fin n → K, (∀ j, c j ∈ orbitField t K σ.toRingHom (a j)) ∧
        x = ((twdecomp_patK t K σ a sg g c : TwC t K σ) : ModGL t.tag K)

section Generic

variable {t : TwistTag} {K : Type} [Field K] [Finite K] {σ : K ≃+* K}

theorem twdecomp_patK_eq {n : ℕ} (a : Fin n → Fin t.foldedTag.rank) (sg : Fin n → Bool)
    (g : Fin n → TwC t K σ) (c : Fin n → K) (h : ∀ j, c j ∈ orbitField t K σ.toRingHom (a j)) :
    twdecomp_patK t K σ a sg g c = twPat t K σ a sg g (fun j => ⟨c j, h j⟩) := by
  unfold twdecomp_patK twPat
  congr 1
  funext j
  rw [twdecomp_rootK, dif_pos (h j)]

theorem twdecomp_rootK_zero (sg : Bool) (a : Fin t.foldedTag.rank) :
    twdecomp_rootK t K σ sg a 0 = 1 := by
  have h0 : (0 : K) ∈ orbitField t K σ.toRingHom a := zero_mem _
  rw [twdecomp_rootK, dif_pos h0]
  cases sg
  · exact Subtype.ext (by
      show ((orbitX t K σ.toRingHom a ⟨0, h0⟩ : adjointGroup t.tag K) : ModGL t.tag K) = 1
      rw [show (⟨0, h0⟩ : orbitField t K σ.toRingHom a) = 0 from rfl, orbitX_zero]
      rfl)
  · exact Subtype.ext (by
      show ((orbitY t K σ.toRingHom a ⟨0, h0⟩ : adjointGroup t.tag K) : ModGL t.tag K) = 1
      rw [show (⟨0, h0⟩ : orbitField t K σ.toRingHom a) = 0 from rfl, ← coe_orbitYEquiv t _ a 0,
        show Multiplicative.ofAdd (0 : orbitField t K σ.toRingHom a) = 1 from rfl, map_one]
      rfl)

theorem twdecomp_patK_zero {n : ℕ} (a : Fin n → Fin t.foldedTag.rank) (sg : Fin n → Bool)
    (g : Fin n → TwC t K σ) : twdecomp_patK t K σ a sg g 0 = 1 := by
  simp [twdecomp_patK, twdecomp_rootK_zero, prodFin]

theorem twdecomp_patK_append {n m : ℕ} (a₁ : Fin n → Fin t.foldedTag.rank)
    (a₂ : Fin m → Fin t.foldedTag.rank) (s₁ : Fin n → Bool) (s₂ : Fin m → Bool)
    (g₁ : Fin n → TwC t K σ) (g₂ : Fin m → TwC t K σ) (c₁ : Fin n → K) (c₂ : Fin m → K) :
    twdecomp_patK t K σ (Fin.append a₁ a₂) (Fin.append s₁ s₂) (Fin.append g₁ g₂)
        (Fin.append c₁ c₂) =
      twdecomp_patK t K σ a₁ s₁ g₁ c₁ * twdecomp_patK t K σ a₂ s₂ g₂ c₂ := by
  unfold twdecomp_patK
  rw [← prodFin_append]
  congr 1
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

theorem twdecomp_coe_patK {n : ℕ} (a : Fin n → Fin t.foldedTag.rank) (sg : Fin n → Bool)
    (g : Fin n → TwC t K σ) (c : Fin n → K) :
    ((twdecomp_patK t K σ a sg g c : TwC t K σ) : ModGL t.tag K) =
      prodFin fun j => (g j : ModGL t.tag K) *
        (twdecomp_rootK t K σ (sg j) (a j) (c j) : ModGL t.tag K) * (g j : ModGL t.tag K)⁻¹ := by
  unfold twdecomp_patK prodFin
  have h := map_list_prod (graphFixedRootGroup t K σ.toRingHom).subtype
    (List.ofFn fun j => g j * twdecomp_rootK t K σ (sg j) (a j) (c j) * (g j)⁻¹)
  rw [List.map_ofFn] at h
  exact h

end Generic

section Cov

variable {t : TwistTag}

theorem twdecomp_Cov_congr 
    {X Y : ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K), Set (ModGL t.tag K)}
    {n : ℕ} (hX : twdecomp_Cov t X n) (h : ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K),
      X K σ = Y K σ) : twdecomp_Cov t Y n := by
  intro K _ _ σ
  obtain ⟨a, sg, g, hk⟩ := hX K σ
  exact ⟨a, sg, g, fun x hx => hk x (by rw [h K σ]; exact hx)⟩

theorem twdecomp_Cov_mul 
    {X Y : ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K), Set (ModGL t.tag K)}
    {n m : ℕ} (hX : twdecomp_Cov t X n) (hY : twdecomp_Cov t Y m) :
    twdecomp_Cov t (fun K _ _ σ => X K σ * Y K σ) (n + m) := by
  intro K _ _ σ
  obtain ⟨a₁, s₁, g₁, h₁⟩ := hX K σ
  obtain ⟨a₂, s₂, g₂, h₂⟩ := hY K σ
  refine ⟨Fin.append a₁ a₂, Fin.append s₁ s₂, Fin.append g₁ g₂, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨c₁, hc₁, e₁⟩ := h₁ x hx
  obtain ⟨c₂, hc₂, e₂⟩ := h₂ y hy
  refine ⟨Fin.append c₁ c₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hc₁ j
    · simpa using hc₂ j
  · rw [twdecomp_patK_append, Subgroup.coe_mul, ← e₁, ← e₂]

theorem twdecomp_Cov_mono_one 
    {X Y : ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K), Set (ModGL t.tag K)}
    {n : ℕ} (hX : twdecomp_Cov t X n)
    (hY : ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K), Y K σ ⊆ X K σ ∪ {1}) :
    twdecomp_Cov t Y n := by
  intro K _ _ σ
  obtain ⟨a, sg, g, h⟩ := hX K σ
  refine ⟨a, sg, g, fun x hx => ?_⟩
  rcases hY K σ hx with hx | hx
  · exact h x hx
  · refine ⟨0, fun j => zero_mem _, ?_⟩
    rw [twdecomp_patK_zero]
    exact hx

theorem twdecomp_Cov_one : twdecomp_Cov t (fun K _ _ σ => {1}) 0 := by
  intro K _ _ σ
  refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
  rintro x rfl
  exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp [twdecomp_patK, prodFin]⟩

theorem twdecomp_Cov_finprod : ∀ (r : ℕ)
    (F : Fin r → ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K), Set (ModGL t.tag K))
    (m : Fin r → ℕ), (∀ i, twdecomp_Cov t (F i) (m i)) →
    ∃ n, twdecomp_Cov t (fun K _ _ σ => {x | ∃ f : Fin r → ModGL t.tag K, (∀ i, f i ∈ F i K σ) ∧
      x = prodFin f}) n := by
  intro r
  induction r with
  | zero =>
    intro F m hF
    refine ⟨0, twdecomp_Cov_congr twdecomp_Cov_one ?_⟩
    intro K _ _ σ
    ext x
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [prodFin]⟩
    · rintro ⟨f, -, rfl⟩
      simp [prodFin]
  | succ r ih =>
    intro F m hF
    obtain ⟨n', h'⟩ := ih (fun i => F i.succ) (fun i => m i.succ) (fun i => hF i.succ)
    refine ⟨m 0 + n', twdecomp_Cov_congr (twdecomp_Cov_mul (hF 0) h') ?_⟩
    intro K _ _ σ
    ext x
    constructor
    · rintro ⟨a, ha, b, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨Fin.cons a f, fun i => Fin.cases ha hf i, ?_⟩
      simp [prodFin, List.ofFn_succ]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f 0, hf 0, prodFin fun i => f i.succ, ⟨_, fun i => hf _, rfl⟩, ?_⟩
      simp [prodFin, List.ofFn_succ]

theorem twdecomp_Cov_union {ι : Type} [Fintype ι]
    (F : ι → ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K), Set (ModGL t.tag K))
    (hF : ∀ i, ∃ n, twdecomp_Cov t (F i) n) :
    ∃ N, twdecomp_Cov t (fun K _ _ σ => ⋃ i, F i K σ) N := by
  classical
  have key : ∀ s : Finset ι, ∃ N, twdecomp_Cov t (fun K _ _ σ => ⋃ i ∈ s, F i K σ) N := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, fun K _ _ σ => ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩⟩
      simp
    | insert a s _ ih =>
      obtain ⟨n₁, h₁⟩ := hF a
      obtain ⟨n₂, h₂⟩ := ih
      have h₁' : twdecomp_Cov t (fun K _ _ σ => F a K σ ∪ {1}) n₁ :=
        twdecomp_Cov_mono_one h₁ fun K _ _ σ => subset_rfl
      have h₂' : twdecomp_Cov t (fun K _ _ σ => (⋃ i ∈ s, F i K σ) ∪ {1}) n₂ :=
        twdecomp_Cov_mono_one h₂ fun K _ _ σ => subset_rfl
      refine ⟨n₁ + n₂, twdecomp_Cov_mono_one (twdecomp_Cov_mul h₁' h₂')
        fun K _ _ σ x hx => Or.inl ?_⟩
      simp only [Finset.mem_insert, Set.mem_iUnion] at hx
      obtain ⟨i, hi, hx⟩ := hx
      rcases hi with rfl | hi
      · exact ⟨x, Or.inl hx, 1, Or.inr rfl, mul_one x⟩
      · exact ⟨1, Or.inr rfl, x, Or.inl (Set.mem_iUnion₂.2 ⟨i, hi, hx⟩), one_mul x⟩
  obtain ⟨N, hN⟩ := key Finset.univ
  exact ⟨N, twdecomp_Cov_congr hN fun K _ _ σ => by simp⟩

end Cov


section Pieces

variable {t : TwistTag}

theorem twdecomp_orbitY_neg {K : Type} [Field K] (σ : K →+* K) (a : Fin t.foldedTag.rank)
    (c : orbitField t K σ a) : orbitY t K σ a (-c) = (orbitY t K σ a c)⁻¹ := by
  apply Subtype.ext
  have h1 := coe_orbitYEquiv t σ a (-c)
  have h2 := coe_orbitYEquiv t σ a c
  rw [ofAdd_neg, map_inv, Subgroup.coe_inv, h2] at h1
  rw [← h1]
  rfl

theorem twdecomp_coe_rootK_false {K : Type} [Field K] [Finite K] {σ : K ≃+* K}
    (a : Fin t.foldedTag.rank) (c : K) (h : c ∈ orbitField t K σ.toRingHom a) :
    (twdecomp_rootK t K σ false a c : ModGL t.tag K) =
      (orbitX t K σ.toRingHom a ⟨c, h⟩ : ModGL t.tag K) := by
  rw [twdecomp_rootK, dif_pos h]
  rfl

theorem twdecomp_coe_rootK_true {K : Type} [Field K] [Finite K] {σ : K ≃+* K}
    (a : Fin t.foldedTag.rank) (c : K) (h : c ∈ orbitField t K σ.toRingHom a) :
    (twdecomp_rootK t K σ true a c : ModGL t.tag K) =
      (orbitY t K σ.toRingHom a ⟨c, h⟩ : ModGL t.tag K) := by
  rw [twdecomp_rootK, dif_pos h]
  rfl

/-- `X(u) Y(-u⁻¹) X(u)` is a 3-pattern. -/
theorem twdecomp_Cov_orbitN (a : Fin t.foldedTag.rank) :
    twdecomp_Cov t (fun K _ _ σ => {(orbitN t K σ.toRingHom a 1 : ModGL t.tag K)}) 3 := by
  intro K _ _ σ
  refine ⟨fun _ => a, ![false, true, false], fun _ => 1, ?_⟩
  rintro _ rfl
  refine ⟨![1, -1, 1], fun j => ?_, ?_⟩
  · fin_cases j <;> simp
  · rw [twdecomp_coe_patK]
    simp only [prodFin, List.ofFn_succ, List.ofFn_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Subgroup.coe_one, inv_one, one_mul,
      mul_one, List.prod_cons, List.prod_nil]
    rw [twdecomp_coe_rootK_false a 1 (one_mem _),
      twdecomp_coe_rootK_true a (-1) (neg_mem (one_mem _))]
    simp only [orbitN, Subgroup.coe_mul]
    rw [mul_assoc]
    congr 2

theorem twdecomp_orbitN_one_inv {K : Type} [Field K] (σ : K →+* K) (a : Fin t.foldedTag.rank) :
    (orbitN t K σ a 1)⁻¹ = orbitX t K σ a (-1) * orbitY t K σ a 1 * orbitX t K σ a (-1) := by
  rw [orbitN, mul_inv_rev, mul_inv_rev, ← orbitX_neg, ← twdecomp_orbitY_neg]
  simp only [mul_assoc, Units.val_one, inv_one, neg_neg, Units.val_inv_eq_inv_val]

theorem twdecomp_Cov_orbitH (a : Fin t.foldedTag.rank) :
    twdecomp_Cov t (fun K _ _ σ => Set.range fun u : (orbitField t K σ.toRingHom a)ˣ =>
      (orbitH t K σ.toRingHom a u : ModGL t.tag K)) 6 := by
  intro K _ _ σ
  refine ⟨fun _ => a, ![false, true, false, false, true, false], fun _ => 1, ?_⟩
  rintro _ ⟨u, rfl⟩
  refine ⟨![((u : orbitField t K σ.toRingHom a) : K),
    -(((u⁻¹ : (orbitField t K σ.toRingHom a)ˣ) : orbitField t K σ.toRingHom a) : K),
    ((u : orbitField t K σ.toRingHom a) : K), -1, 1, -1], fun j => ?_, ?_⟩
  · fin_cases j <;> simp [neg_mem, one_mem]
  · rw [twdecomp_coe_patK]
    simp only [prodFin, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Subgroup.coe_one, inv_one, one_mul, mul_one, List.prod_cons, List.prod_nil]
    rw [twdecomp_coe_rootK_false a _ (SetLike.coe_mem _),
      twdecomp_coe_rootK_true a _ (neg_mem (SetLike.coe_mem _)),
      twdecomp_coe_rootK_false a (-1) (neg_mem (one_mem _)),
      twdecomp_coe_rootK_true a 1 (one_mem _),
      orbitH, orbitN, twdecomp_orbitN_one_inv]
    simp only [Subgroup.coe_mul, mul_assoc]
    congr 1

/-- The torus `T` is a bounded pattern product. -/
theorem twdecomp_Cov_torus (t : TwistTag) : ∃ n, twdecomp_Cov t
    (fun K _ _ σ => (graphFixedRootTorus t K σ.toRingHom : Set (ModGL t.tag K))) n := by
  obtain ⟨n, hn⟩ := twdecomp_Cov_finprod t.foldedTag.rank
    (fun a K _ _ σ => Set.range fun u : (orbitField t K σ.toRingHom a)ˣ =>
      (orbitH t K σ.toRingHom a u : ModGL t.tag K)) (fun _ => 6) (fun a => twdecomp_Cov_orbitH a)
  refine ⟨n, twdecomp_Cov_congr hn fun K _ _ σ => ?_⟩
  ext x
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine Subgroup.list_prod_mem _ fun y hy => ?_
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hy
    obtain ⟨u, hu⟩ := hf a
    rw [← hu]
    exact orbitH_mem_graphFixedRootTorus t σ.toRingHom a u
  · intro hx
    have hx' : x ∈ CFSG.Timmesfeld.ExceptionalOrders.compatTorus σ.toRingHom := by
      rw [← CFSG.Timmesfeld.ExceptionalOrders.graphFixedRootTorus_eq_compatTorus σ.surjective]
      exact hx
    obtain ⟨c, hc, hcx⟩ := (CFSG.Timmesfeld.ExceptionalOrders.mem_compatTorus σ.toRingHom).1 hx'
    obtain ⟨s, rfl⟩ := exists_compatDiag_eq (σ := σ.toRingHom) hc
    refine ⟨fun a => (orbitH t K σ.toRingHom a (s a) : ModGL t.tag K), fun a => ⟨s a, rfl⟩, ?_⟩
    rw [← hcx, coe_torusCoordHom, List.ofFn_eq_map]
    have h := list_prod_orbitH (K := K) (σ := σ.toRingHom) s
    rw [prodFin, List.ofFn_eq_map, ← h]

theorem twdecomp_orbit_conj {O : Finset (Fin t.tag.rank → ℤ)} (hO : O ∈ t.diagramRootOrbits) :
    ∃ w ∈ relWeylTwist t, ∃ a : Fin t.foldedTag.rank, ∀ (K : Type) [Field K] (σ : K →+* K)
      (u : ModGL t.tag K), u ∈ rootSpan t.tag K (O : Set (Fin t.tag.rank → ℤ)) ⊓
        twistedFixedGroup t K σ → ∃ c : orbitField t K σ a,
      u = canonicalRep (coxeterSystem t.tag) K w * orbitX t K σ a c *
        (canonicalRep (coxeterSystem t.tag) K w)⁻¹ := by
  obtain ⟨α, hα, rfl⟩ := hO
  obtain ⟨w, hw, a, h⟩ := t.exists_diagramOrbit_eq hα
  refine ⟨w, hw, a, fun K _ σ u hu => ?_⟩
  rw [h, Finset.coe_image] at hu
  obtain ⟨c, hc⟩ := (orbitConjHom_bijective t σ a hw).2 ⟨u, hu⟩
  exact ⟨c.toAdd, (congrArg Subtype.val hc).symm⟩

/-- `U` is a bounded pattern product. -/
theorem twdecomp_Cov_unip (t : TwistTag) : ∃ n, twdecomp_Cov t
    (fun K _ _ σ => (graphFixedPosUnipotent t K σ.toRingHom : Set (ModGL t.tag K))) n := by
  obtain ⟨k, O, hO, hrange⟩ := exists_ordering_posOrbits t
  refine ⟨k, fun K _ _ σ => ?_⟩
  have hOj : ∀ j, O j ∈ t.diagramRootOrbits := fun j => by
    have h : O j ∈ Set.range O := Set.mem_range_self j
    rw [hrange] at h
    exact h.1
  choose w hw a ha using fun j => twdecomp_orbit_conj (hOj j)
  refine ⟨a, fun _ => false,
    fun j => ⟨canonicalRep (coxeterSystem t.tag) K (w j),
      canonicalRep_mem_graphFixedRootGroup (hw j)⟩,
    ?_⟩
  intro x hx
  have hposρ : ∀ α ∈ {α | IsRoot t.tag α ∧ 0 < height α},
      permLattice t.perm α ∈ {α | IsRoot t.tag α ∧ 0 < height α} := fun α hα => by
    rw [← image_permLattice_posRoots t]
    exact ⟨α, hα, rfl⟩
  have hposcl : ∀ α ∈ {α | IsRoot t.tag α ∧ 0 < height α},
      ∀ β ∈ {α | IsRoot t.tag α ∧ 0 < height α}, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        IsRoot t.tag (a • α + b • β) → a • α + b • β ∈ {α | IsRoot t.tag α ∧ 0 < height α} :=
    fun α hα β hβ a b ha hb hr => by
      refine ⟨hr, ?_⟩
      rw [height_nsmul_add_nsmul]
      have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
      have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
      nlinarith [hα.2, hβ.2]
  have hbij := (fixed_positive_orbit_collection t K σ).1 {α | IsRoot t.tag α ∧ 0 < height α}
    (fun α hα => hα) hposρ hposcl O hO hrange
  obtain ⟨u, -, rfl⟩ := hbij.surjOn hx
  choose c hc using fun j => ha j K σ.toRingHom (u j) (u j).2
  refine ⟨fun j => (c j : K), fun j => (c j).2, ?_⟩
  rw [twdecomp_coe_patK, prodFin]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  rw [twdecomp_coe_rootK_false _ _ (c j).2]
  exact (hc j)

/-- Canonical Weyl representatives of `relWeylTwist` are bounded pattern products. -/
theorem twdecomp_Cov_weyl (t : TwistTag) : ∀ n, ∀ w ∈ relWeylTwist t,
    (coxeterSystem t.tag).length w = n → ∃ m, twdecomp_Cov t
      (fun K _ _ σ => {canonicalRep (coxeterSystem t.tag) K w}) m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw hlen
    by_cases h1 : w = 1
    · subst h1
      exact ⟨0, twdecomp_Cov_congr twdecomp_Cov_one fun K _ _ σ => by rw [canonicalRep_one]⟩
    obtain ⟨a, ha⟩ := exists_forall_height_smul_single_neg t hw h1
    obtain ⟨-, hl⟩ := length_mul_orbitReflection_of_neg t hw ha
    set v := w * t.orbitReflection a
    have hv : v ∈ relWeylTwist t := mul_mem hw (t.orbitReflection_mem a)
    have hvw : v * t.orbitReflection a = w := by
      rw [mul_assoc, t.orbitReflection_mul_self, mul_one]
    have hrep : ∀ (K : Type) [Field K], canonicalRep (coxeterSystem t.tag) K w =
        canonicalRep (coxeterSystem t.tag) K v *
          canonicalRep (coxeterSystem t.tag) K (t.orbitReflection a) := fun K _ => by
      rw [← canonicalRep_mul_of_length_eq (by rw [hvw, length_orbitReflection a, ← hl]), hvw]
    have hcard : 0 < (t.orbit a).card := Finset.card_pos.2 ⟨_, t.orbitMin_mem a⟩
    obtain ⟨m, hm⟩ := ih _ (by omega) v hv rfl
    refine ⟨m + 3, twdecomp_Cov_congr (twdecomp_Cov_mul hm (twdecomp_Cov_orbitN a)) ?_⟩
    intro K _ _ σ
    rw [hrep K, canonicalRep_orbitReflection_eq_orbitN t σ.toRingHom a, Set.singleton_mul_singleton]

/-- Each Bruhat cell is a bounded pattern product. -/
theorem twdecomp_Cov_cell (t : TwistTag) (w : WeylGroup t.tag) (hw : w ∈ relWeylTwist t) :
    ∃ n, twdecomp_Cov t
      (fun K _ _ σ => (graphFixedRootBruhatCell t K σ.toRingHom w : Set (ModGL t.tag K))) n := by
  obtain ⟨n₁, h₁⟩ := twdecomp_Cov_torus t
  obtain ⟨n₂, h₂⟩ := twdecomp_Cov_unip t
  obtain ⟨n₃, h₃⟩ := twdecomp_Cov_weyl t _ w hw rfl
  have hB := twdecomp_Cov_congr (twdecomp_Cov_mul h₁ h₂)
    fun K _ _ σ => (fixed_root_Bruhat_decomposition t K σ).1.symm
  exact ⟨_, twdecomp_Cov_congr (twdecomp_Cov_mul (twdecomp_Cov_mul hB h₃) hB) fun K _ _ σ => rfl⟩

end Pieces

/-- (`lf-TwE-decomp`) bounded product, uniformly in `K, σ`. -/
theorem tw_decomp (t : TwistTag) : ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K),
    ∃ (a : Fin N → Fin t.foldedTag.rank) (sg : Fin N → Bool) (g : Fin N → TwC t K σ),
      ∀ x : TwC t K σ, ∃ c : (j : Fin N) → TwF t K σ (a j), x = twPat t K σ a sg g c := by
  haveI : Finite (WeylGroup t.tag) := (exceptional_Lang_Weyl_chamber_point_stabilizers t.tag).2.1
  haveI : Fintype (relWeylTwist t) := Fintype.ofFinite _
  obtain ⟨N, hN⟩ := twdecomp_Cov_union
    (fun (w : relWeylTwist t) K _ _ σ =>
      (graphFixedRootBruhatCell t K σ.toRingHom w : Set (ModGL t.tag K)))
    (fun w => twdecomp_Cov_cell t w w.2)
  refine ⟨N, fun K _ _ σ => ?_⟩
  obtain ⟨a, sg, g, h⟩ := hN K σ
  refine ⟨a, sg, g, fun x => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hC, -⟩ := fixed_root_Bruhat_decomposition t K σ
  have hx : (x : ModGL t.tag K) ∈
      ⋃ w : relWeylTwist t, graphFixedRootBruhatCell t K σ.toRingHom w := by
    rw [← hC]
    exact x.2
  obtain ⟨c, hc, e⟩ := h _ hx
  refine ⟨fun j => ⟨c j, hc j⟩, ?_⟩
  rw [← twdecomp_patK_eq a sg g c hc]
  exact Subtype.ext e

end NikolovSegal.Quasisimple.LargeField.TwE

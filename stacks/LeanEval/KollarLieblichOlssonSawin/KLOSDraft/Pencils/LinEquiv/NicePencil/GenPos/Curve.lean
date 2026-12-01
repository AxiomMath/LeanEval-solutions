module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Exists
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Misc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Zariski
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.ZarBasic

set_option maxSynthPendingDepth 3

/-!
# The surface case: a pair of sections of `V_m(x₀)` with no common zero on `Y`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.GenPos

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem finite_of_closedPoints [TopologicalSpace.NoetherianSpace X] {N : Set X} (hN : IsClosed N)
    (h : ∀ b ∈ N, IsClosed ({b} : Set X)) : N.Finite := by
  obtain ⟨S, hSf, hSc, hSi, rfl⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hN
  refine Set.Finite.sUnion hSf fun t ht => ?_
  have hg := (hSi t ht).isGenericPoint_genericPoint_closure
  set g := (hSi t ht).genericPoint with hgdef
  have hclos : closure ({g} : Set X) = t := by
    rw [hg.def]; exact (hSc t ht).closure_eq
  have hgmem : g ∈ t := hclos ▸ subset_closure rfl
  have hgcl : IsClosed ({g} : Set X) := h g ⟨t, ht, hgmem⟩
  rw [← hclos, hgcl.closure_eq]
  exact Set.finite_singleton g

theorem lt_of_specializes_ne {a b : X} (h : a ⤳ b) (hne : a ≠ b) : b < a := by
  refine lt_of_le_not_ge (show b ≤ a from h) ?_
  intro h'
  exact hne (h.antisymm (show b ⤳ a from h')).eq

section Surface

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- On a surface, a point strictly specializing a codimension-one point is closed. -/
theorem isClosed_of_strict_specializes [IsProper f] (hX : NPVar X k f)
    (hdX : topologicalKrullDim X = 2) (y : CodimOne X) (b : X)
    (hb : b ∈ closure ({y.1} : Set X)) (hne : b ≠ y.1) : IsClosed ({b} : Set X) := by
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨c, hcb, hcc⟩ := (jacobsonSpace_iff_locallyClosed.mp ‹_›) (closure ({b} : Set X))
    ⟨b, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  by_cases hcb' : c = b
  · subst hcb'; exact hcc
  exfalso
  have hyb : y.1 ⤳ b := specializes_iff_mem_closure.2 hb
  have hbc : b ⤳ c := specializes_iff_mem_closure.2 hcb
  have h1 : b < y.1 := lt_of_specializes_ne hyb (Ne.symm hne)
  have h2 : c < b := lt_of_specializes_ne hbc (Ne.symm hcb')
  have e1 := Order.coheight_add_one_le h1
  have e2 := Order.coheight_add_one_le h2
  have hc : Order.coheight c = 2 := by
    have := NicePencil.IsPairProof.coheight_closedPoint hX (n := 2) (by simpa using hdX) c hcc
    simpa using this
  rw [y.2] at e1
  rw [hc] at e2
  have : (1 : ℕ∞) + 1 + 1 ≤ 2 := by
    calc (1 : ℕ∞) + 1 + 1 ≤ Order.coheight b + 1 := by gcongr
      _ ≤ 2 := e2
  norm_num at this

end Surface

section Ample

variable {A : Div X} (hA : IsBasisAmple X A)

include hA in
theorem isOpen_compl_supp {m : ℕ} (hm : 1 ≤ m) (E : LinSys X (m • A)) :
    IsOpen ((E.1.supp)ᶜ) :=
  hA.2.2.isOpen ⟨m, hm, E, rfl⟩

include hA in
/-- `m • A` is Cartier at every point (base point freeness). -/
theorem isCartierAt_nsmul {m : ℕ} (hm : 1 ≤ m) (b : X) : IsCartierAt (m • A) b := by
  obtain ⟨E, hE⟩ := hA.2.1 m hm b
  obtain ⟨g, hg0, hg⟩ := E.2.2
  refine ⟨g⁻¹, inv_ne_zero hg0, fun y hy => ?_⟩
  have h1 : E.1 y = 0 := coeff_eq_zero_of_not_mem_supp hy hE
  have h2 := hg y
  simp only [Pi.sub_apply] at h2
  rw [KLOS.ord_inv hg0, h2, h1]
  simp

include hA in
/-- Uniform base point freeness of `V_m(x₀)` off `x₀`. -/
theorem exists_uniform_bpf [TopologicalSpace.NoetherianSpace X] (x₀ : X) (hcl : IsClosed ({x₀} : Set X)) :
    ∃ m₁ : ℕ, 1 ≤ m₁ ∧ ∀ m : ℕ, m₁ ≤ m → ∀ p : X, p ≠ x₀ →
      ∃ E : LinSys X (m • A), x₀ ∈ E.1.supp ∧ p ∉ E.1.supp := by
  have hS : IsCompact (({x₀} : Set X)ᶜ) := TopologicalSpace.NoetherianSpace.isCompact _
  have hex : ∀ p : (({x₀} : Set X)ᶜ : Set X), ∃ m₁ : ℕ, 1 ≤ m₁ ∧
      ∃ E : LinSys X (m₁ • A), p.1 ∉ E.1.supp ∧ (E.1.supp)ᶜ ⊆ ({x₀} : Set X)ᶜ :=
    fun p => exists_linSys_open hA hcl.isOpen_compl p.2
  choose M hM E hE hEp using hex
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun p : (({x₀} : Set X)ᶜ : Set X) => (E p).1.supp ᶜ)
    (fun p => isOpen_compl_supp hA (hM p) (E p)) (fun p hp => Set.mem_iUnion.2 ⟨⟨p, hp⟩, hE ⟨p, hp⟩⟩)
  refine ⟨max (t.sup M) 1, le_max_right _ _, fun m hm p hp => ?_⟩
  have hpS : p ∈ (({x₀} : Set X)ᶜ) := hp
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (ht hpS)
  have hmq : M q ≤ m := le_trans (le_trans (Finset.le_sup hq) (le_max_left _ _)) hm
  obtain ⟨E', hsub, hpE'⟩ := exists_pad hA hmq (E q) p hpq
  refine ⟨E', hsub ?_, hpE'⟩
  by_contra h
  exact hEp q h rfl

end Ample

section Avoid

variable {k : Type u} [Field k] [Algebra k X.functionField] [IsNormal X]

/-- The sections of `V` vanishing at (or identically zero near) `b`: a subspace when `E` is
Cartier at `b`. -/
def vanishSub (hκ : IsConstantField X k) (E : Div X) (b : X) (hb : IsCartierAt E b)
    (V : Submodule k X.functionField) (hV : ∀ g ∈ V, g ∈ L k E) : Submodule k V where
  carrier := {g | (g : X.functionField) = 0 ∨ b ∈ (divisorOf (g : X.functionField) + E).supp}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro g h hg hh
    have hmem : ∀ x : V, (x : X.functionField) ≠ 0 → Div.IsEffective (divisorOf (x : X.functionField) + E) :=
      fun x hx => ((mem_L k hκ).1 (hV x x.2)).resolve_left hx
    by_cases hg0 : (g : X.functionField) = 0
    · have e : ((g + h : V) : X.functionField) = (h : X.functionField) := by simp [hg0]
      show ((g + h : V) : X.functionField) = 0 ∨ b ∈ (divisorOf ((g + h : V) : X.functionField) + E).supp
      rw [e]; exact hh
    by_cases hh0 : (h : X.functionField) = 0
    · have e : ((g + h : V) : X.functionField) = (g : X.functionField) := by simp [hh0]
      show ((g + h : V) : X.functionField) = 0 ∨ b ∈ (divisorOf ((g + h : V) : X.functionField) + E).supp
      rw [e]; exact hg
    by_cases hgh : ((g + h : V) : X.functionField) = 0
    · exact Or.inl hgh
    right
    have hgh' : (g : X.functionField) + (h : X.functionField) ≠ 0 := hgh
    exact mem_supp_add hb hg0 hh0 hgh' (hmem g hg0) (hmem h hh0) (hmem (g + h) hgh)
      (hg.resolve_left hg0) (hh.resolve_left hh0)
  smul_mem' := by
    intro c g hg
    by_cases hc : c = 0
    · left; simp [hc]
    by_cases hg0 : (g : X.functionField) = 0
    · left; simp [hg0]
    right
    have := hg.resolve_left hg0
    show b ∈ (divisorOf (c • (g : X.functionField)) + E).supp
    rw [divisorOf_smul k hκ hc]
    exact this

theorem exists_avoid_pts [Infinite k] (hκ : IsConstantField X k) {A : Div X}
    (hA : IsBasisAmple X A) {m : ℕ} (hm1 : 1 ≤ m) {x₀ : X} {V : Submodule k X.functionField}
    [FiniteDimensional k V] (hV : IsVan k (m • A) x₀ V) (F : Finset X)
    (hbpf : ∀ b ∈ F, ∃ E : LinSys X (m • A), x₀ ∈ E.1.supp ∧ b ∉ E.1.supp)
    (hne : ∃ g ∈ V, g ≠ 0) :
    ∃ t ∈ V, t ≠ 0 ∧ ∀ b ∈ F, b ∉ (divisorOf t + m • A).supp := by
  have hVL : ∀ g ∈ V, g ∈ L k (m • A) := fun g hg => ((hV g).1 hg).1
  let T : Option X → Submodule k V := fun i =>
    match i with
    | none => ⊥
    | some b => vanishSub hκ (m • A) b (isCartierAt_nsmul hA hm1 b) V hVL
  have hT : ∀ i ∈ Finset.insertNone F, T i ≠ ⊤ := by
    intro i hi
    cases i with
    | none =>
      obtain ⟨g, hg, hg0⟩ := hne
      intro htop
      have : (⟨g, hg⟩ : V) ∈ (⊥ : Submodule k V) := by
        have : (⟨g, hg⟩ : V) ∈ T none := by rw [htop]; trivial
        exact this
      apply hg0
      simpa using congrArg Subtype.val ((Submodule.mem_bot k).1 this)
    | some b =>
      have hb : b ∈ F := by simpa using hi
      obtain ⟨E, hx, hbE⟩ := hbpf b hb
      obtain ⟨g, hg0, hgV, hgd⟩ := exists_section_of_linSys hκ hV E hx
      intro htop
      have : (⟨g, hgV⟩ : V) ∈ T (some b) := by rw [htop]; trivial
      rcases this with h | h
      · exact hg0 h
      · rw [hgd] at h; exact hbE h
  obtain ⟨v, -, hv⟩ := FreshPair.exists_mem_isZariskiOpen_avoid (k := k) (Finset.insertNone F) T hT
    isZariskiOpen_univ ⟨0, trivial⟩
  refine ⟨v, v.2, ?_, fun b hb hbs => ?_⟩
  · intro h0
    apply hv none (by simp)
    show v ∈ (⊥ : Submodule k V)
    rw [Submodule.mem_bot]; exact Subtype.ext h0
  · apply hv (some b) (by simpa using hb)
    show (v : X.functionField) = 0 ∨ b ∈ (divisorOf (v : X.functionField) + m • A).supp
    exact Or.inr hbs

end Avoid

section Exist

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem exists_disjoint_pair [IsProper f] (hX : NPVar X k f)
    (hdX : topologicalKrullDim X = 2) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (y : CodimOne X) (hy : x₀ ∉ closure ({y.1} : Set X)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V → ∃ s ∈ V, ∃ t ∈ V, s ≠ 0 ∧ t ≠ 0 ∧
        ∀ b ∈ closure ({y.1} : Set X), b ∈ (divisorOf s + m • A).supp →
          b ∉ (divisorOf t + m • A).supp := by
  letI := functionFieldAlgebra f
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hκ : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  haveI : TopologicalSpace.NoetherianSpace X := KLOS.Bertini.Jouanolou.Misc.noetherianSpace_of_isProper (f := f)
  obtain ⟨m₁, hm₁, hbpf⟩ := exists_uniform_bpf hA x₀ hcl
  refine ⟨m₁, hm₁, fun m hm V hV => ?_⟩
  have hm1 : 1 ≤ m := le_trans hm₁ hm
  have hAm : IsBasisAmple X (m • A) := hA.smul hm1
  haveI : FiniteDimensional k (L k (m • A)) := finiteDimensional_L hX.normal f hX.proj k hκ hAm
  haveI : FiniteDimensional k V :=
    Submodule.finiteDimensional_of_le (fun g hg => ((hV g).1 hg).1)
  have hyx : y.1 ≠ x₀ := fun h => hy (h ▸ subset_closure rfl)
  obtain ⟨Es, hx₀, hyE⟩ := hbpf m hm y.1 hyx
  obtain ⟨s, hs0, hsV, hsd⟩ := exists_section_of_linSys hκ hV Es hx₀
  have hEsc : IsClosed Es.1.supp := isOpen_compl_iff.1 (isOpen_compl_supp hA hm1 Es)
  have hNc : IsClosed (closure ({y.1} : Set X) ∩ Es.1.supp) := isClosed_closure.inter hEsc
  have hNcl : ∀ b ∈ closure ({y.1} : Set X) ∩ Es.1.supp, IsClosed ({b} : Set X) := by
    rintro b ⟨hb, hbE⟩
    refine isClosed_of_strict_specializes hX hdX y b hb ?_
    rintro rfl; exact hyE hbE
  have hNfin := finite_of_closedPoints hNc hNcl
  obtain ⟨t, htV, ht0, htF⟩ := exists_avoid_pts hκ hA hm1 hV hNfin.toFinset
    (fun b hb => by
      have hb' := hNfin.mem_toFinset.1 hb
      exact hbpf m hm b (fun h => hy (h ▸ hb'.1)))
    ⟨s, hsV, hs0⟩
  refine ⟨s, hsV, t, htV, hs0, ht0, fun b hb hbs => htF b ?_⟩
  rw [hsd] at hbs
  exact hNfin.mem_toFinset.2 ⟨hb, hbs⟩

end Exist

end KLOS.NicePencil.GenPos

end

module

public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Components
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ImmediateSpecialization
public import StacksFrontier.AlgebraicGeometry.CartierAffineLocalConverse.Basic
public import StacksFrontier.Topology.Dimension.NowhereDense

set_option maxSynthPendingDepth 3

/-!
# Dimension theory over a field for KLOS 3.3.12

* `KLOS.dim_stalk_add_aux` : `dim 𝒪_{Y,x} + dim closure {x} = dim Y` for `Y` irreducible and
  locally of finite type over a field.
* `KLOS.dim_component_cartier_aux` : Krull's principal ideal theorem for an effective Cartier
  divisor meeting an irreducible closed subset.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS

variable {Y : Scheme.{u}} {k : Type u} [Field k]

theorem dim_stalk_add_aux [IrreducibleSpace Y] (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (x : Y) :
    ringKrullDim (Y.presheaf.stalk x) + topologicalKrullDim (closure {x} : Set Y) =
      topologicalKrullDim Y := by
  have h1 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k Y π x
  have h2 := topologicalKrullDim_closure_singleton_eq_trdeg k Y π x
  have h3 := topologicalKrullDimAt_eq_iSup_irreducibleComponents k Y π x
  rw [irreducibleComponents_eq_singleton] at h3
  have h4 : {Z : Set Y | Z ∈ ({Set.univ} : Set (Set Y)) ∧ x ∈ Z} = {Set.univ} := by
    ext Z; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.mem_univ x⟩⟩
  rw [h4] at h3
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at h3
  rw [h2, add_comm, ← h1, h3, topologicalKrullDim_univ]

/-- Krull's principal ideal theorem, in the form used for specializations: if `Q` is minimal among
the primes containing `P` and `f`, with `f ∉ P`, there is no prime strictly between `P` and `Q`. -/
theorem _root_.Ideal.eq_or_eq_of_mem_minimal_sup_span {A : Type*} [CommRing A]
    [IsNoetherianRing A] {P R Q : Ideal A} [P.IsPrime] [R.IsPrime] [Q.IsPrime] (hPR : P ≤ R)
    (hRQ : R ≤ Q) {f : A} (hfP : f ∉ P) (hfQ : f ∈ Q)
    (hmin : ∀ Q' : Ideal A, Q'.IsPrime → P ≤ Q' → f ∈ Q' → Q' ≤ Q → Q' = Q) :
    R = P ∨ R = Q := by
  by_cases hfR : f ∈ R
  · exact Or.inr (hmin R ‹_› hPR hfR hRQ)
  left
  have hQmin : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes := by
    refine ⟨⟨‹_›, sup_le (hPR.trans hRQ) ((Ideal.span_singleton_le_iff_mem _).2 hfQ)⟩, ?_⟩
    rintro Q' ⟨hQ', hle⟩ hQ'Q
    exact (hmin Q' hQ' (le_sup_left.trans hle)
      (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))) hQ'Q).ge
  have h1 := Ideal.map_height_le_one_of_mem_minimalPrimes hQmin
  let φ := Ideal.Quotient.mk P
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker φ = P := Ideal.mk_ker
  have hR : (R.map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ (by rwa [hker])
  have hQ : (Q.map φ).IsPrime :=
    Ideal.map_isPrime_of_surjective hφ (by rw [hker]; exact hPR.trans hRQ)
  have hcR : (R.map φ).comap φ = R := by
    rw [Ideal.comap_map_of_surjective φ hφ, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.2 hPR]
  have hcQ : (Q.map φ).comap φ = Q := by
    rw [Ideal.comap_map_of_surjective φ hφ, ← RingHom.ker_eq_comap_bot, hker,
      sup_eq_left.2 (hPR.trans hRQ)]
  have hlt : R.map φ < Q.map φ := by
    refine lt_of_le_of_ne (Ideal.map_mono hRQ) fun h ↦ hfR ?_
    rw [← hcR, h, hcQ]
    exact hfQ
  have : (Q.map φ).FiniteHeight :=
    (Q.map φ).finiteHeight_iff.mpr (Or.inr (h1.trans_lt (WithTop.coe_lt_top 1)).ne)
  have h2 := (Ideal.height_strict_mono_of_isPrime_of_isPrime hlt).trans_le h1
  rw [Order.lt_one_iff, Ideal.height_eq_zero_iff] at h2
  have hbot : (⊥ : Ideal (A ⧸ P)).IsPrime := Ideal.isPrime_bot
  have h3 : R.map φ ≤ ⊥ := h2.2 ⟨hbot, bot_le⟩ bot_le
  refine le_antisymm (fun x hx ↦ ?_) hPR
  have := h3 (Ideal.mem_map_of_mem φ hx)
  rwa [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this

/-- Krull's principal ideal theorem for a specialization `c ⤳ w` with `c ∉ V(I)`, `w ∈ V(I)` and
`w` maximal among the specializations of `c` lying in `V(I)`, where `I` is principal on an affine
open containing `w`: the specialization is immediate. -/
theorem isImmediateSpecialization_of_ideal_eq_span {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (V : X.affineOpens) (f : Γ(X, V.1))
    (hIV : I.ideal V = Ideal.span {f}) {c w : X} (hw : w ∈ V.1) (hcw : c ⤳ w)
    (hc : c ∉ I.support) (hwI : w ∈ I.support)
    (hmax : ∀ z, c ⤳ z → z ⤳ w → z ∈ I.support → z = w) :
    IsImmediateSpecialization c w := by
  refine ⟨hcw, fun h ↦ hc (h ▸ hwI), fun z hcz hzw ↦ ?_⟩
  have hV : IsAffineOpen V.1 := V.2
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have : IsNoetherianRing Γ(X, V.1) := IsLocallyNoetherian.component_noetherian V
  have hemb : Topology.IsEmbedding hV.fromSpec := hV.fromSpec.isOpenEmbedding.isEmbedding
  have hmem : ∀ y, y ⤳ w → ∃ p, hV.fromSpec p = y := fun y h ↦ by
    have : y ∈ Set.range hV.fromSpec := by
      rw [hV.range_fromSpec]; exact h.mem_open V.1.2 hw
    exact this
  have hsupp : ∀ p, hV.fromSpec p ∈ I.support ↔ f ∈ p.asIdeal := fun p ↦ by
    have hpV : hV.fromSpec p ∈ V.1 := by
      rw [← SetLike.mem_coe, ← hV.range_fromSpec]; exact ⟨p, rfl⟩
    rw [I.mem_support_iff_of_mem hpV, hIV, ← Set.mem_preimage, hV.fromSpec_preimage_zeroLocus]
    change ((Ideal.span {f} : Ideal Γ(X, V.1)) : Set Γ(X, V.1)) ⊆ (p.asIdeal : Set Γ(X, V.1)) ↔ _
    rw [SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
  obtain ⟨pc, rfl⟩ := hmem c hcw
  obtain ⟨pw, rfl⟩ := hmem _ le_rfl
  obtain ⟨pz, rfl⟩ := hmem z hzw
  rw [hemb.specializes_iff] at hcz hzw
  have := pc.isPrime
  have := pz.isPrime
  have := pw.isPrime
  have key := Ideal.eq_or_eq_of_mem_minimal_sup_span (P := pc.asIdeal) (R := pz.asIdeal)
    (Q := pw.asIdeal) ((PrimeSpectrum.le_iff_specializes _ _).2 hcz)
    ((PrimeSpectrum.le_iff_specializes _ _).2 hzw) (f := f) (fun h ↦ hc ((hsupp pc).2 h)) ((hsupp pw).1 hwI)
    (fun Q' hQ' h1 h2 h3 ↦ by
      have := hmax (hV.fromSpec ⟨Q', hQ'⟩)
        (hemb.specializes_iff.2 ((PrimeSpectrum.le_iff_specializes pc _).1 h1))
        (hemb.specializes_iff.2 ((PrimeSpectrum.le_iff_specializes _ _).1 h3))
        ((hsupp _).2 h2)
      exact congrArg PrimeSpectrum.asIdeal (hemb.injective this))
  rcases key with h | h
  · exact Or.inl (congrArg _ (PrimeSpectrum.ext h))
  · exact Or.inr (congrArg _ (PrimeSpectrum.ext h))


/-- Krull's principal ideal theorem for an effective Cartier divisor on an irreducible closed
subset `C` not contained in it: every component of `C ∩ V(I)` has dimension `dim C - 1`. -/
theorem dim_component_cartier_aux (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (I : Y.IdealSheafData) (hI : Stacks.Divisors.IsEffectiveCartierDivisor I)
    (C : Set Y) (hC : IsIrreducible C) (hCc : IsClosed C) (hCI : ¬ C ⊆ (I.support : Set Y))
    (W : Set Y) (hW : Maximal (fun T : Set Y => IsIrreducible T ∧ T ⊆ C ∩ I.support) W) :
    topologicalKrullDim W + 1 = topologicalKrullDim C := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  have hCIc : IsClosed (C ∩ (I.support : Set Y)) := hCc.inter I.support.isClosed
  have hWc : IsClosed W := by
    have h := hW.2 ⟨hW.1.1.closure, closure_minimal hW.1.2 hCIc⟩ subset_closure
    exact closure_subset_iff_isClosed.mp h
  have hwgen := hW.1.1.isGenericPoint_genericPoint_closure
  have hcgen := hC.isGenericPoint_genericPoint_closure
  rw [hWc.closure_eq] at hwgen
  rw [hCc.closure_eq] at hcgen
  set w := hW.1.1.genericPoint
  set c := hC.genericPoint
  have hwW : w ∈ W := hwgen.mem
  have hcw : c ⤳ w := hcgen.specializes (hW.1.2 hwW).1
  have hc : c ∉ I.support := fun h ↦
    hCI (hcgen ▸ closure_minimal (Set.singleton_subset_iff.2 h) I.support.isClosed)
  have hwI : w ∈ I.support := (hW.1.2 hwW).2
  have hmax : ∀ z, c ⤳ z → z ⤳ w → z ∈ I.support → z = w := by
    intro z hcz hzw hzI
    have hzC : z ∈ C := hcgen.specializes_iff_mem.mp hcz
    have hsub : closure {z} ⊆ C ∩ I.support :=
      closure_minimal (Set.singleton_subset_iff.2 ⟨hzC, hzI⟩) hCIc
    have hWz : W ⊆ closure {z} := by
      rw [← hwgen.def]
      exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.mp hzw))
        isClosed_closure
    have h := hW.2 ⟨isIrreducible_singleton.closure, hsub⟩ hWz
    have hzW : z ∈ W := h (subset_closure rfl)
    exact (hzw.antisymm (hwgen.specializes_iff_mem.mpr hzW)).eq
  obtain ⟨V, hwV, f, -, hIV⟩ :=
    (Stacks.CartierAffineLocalConverse.isEffectiveCartierDivisor_iff_isRegular I).mp hI w hwI
  have himm := isImmediateSpecialization_of_ideal_eq_span I V f hIV hwV hcw hc hwI hmax
  have htr := trdeg_residueField_eq_add_one_of_isImmediateSpecialization k Y π himm
  rw [← hwgen.def, ← hcgen.def, topologicalKrullDim_closure_singleton_eq_trdeg k Y π,
    topologicalKrullDim_closure_singleton_eq_trdeg k Y π, htr]
  simp

end KLOS

end

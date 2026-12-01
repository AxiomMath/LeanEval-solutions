module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Defs

set_option maxSynthPendingDepth 3

/-!
# N1.3: Grassmannian charts

An `r`-dimensional subspace `Λ ⊆ K^M` admits a set `π` of `r` *pivot coordinates* such that the
projection `Λ → K^π` is bijective; then `Λ` is spanned by the unique rows `v_p ∈ Λ` (`p ∈ π`)
with `v_p|_π = e_p`, and the remaining entries `a(p, c)` (`c ∉ π`) are the coordinates of `Λ`
in the chart `𝔸^{π × π^c}`.  (Replaces the reduced row echelon form of the blueprint.)
-/

@[expose] public noncomputable section

open Classical

namespace KLOS.Chow.N1

section Chart

variable {M : ℕ}

/-- Free coordinates of the chart with pivot set `π`. -/
abbrev Fr (π : Finset (Fin M)) : Type := π × {c : Fin M // c ∉ π}

/-- The row of the chart `π` with coordinates `a` attached to the pivot `p`. -/
def row (π : Finset (Fin M)) {A : Type*} [CommRing A] (a : Fr π → A) (p : π) : Fin M → A :=
  fun c => if h : c ∈ π then (if c = p.1 then 1 else 0) else a (p, ⟨c, h⟩)

theorem row_pivot (π : Finset (Fin M)) {A : Type*} [CommRing A] (a : Fr π → A) (p q : π) :
    row π a p q.1 = if q = p then 1 else 0 := by
  by_cases h : q = p
  · subst h; simp [row]
  · have : q.1 ≠ p.1 := fun e => h (Subtype.ext e)
    simp [row, h, this]

theorem row_free (π : Finset (Fin M)) {A : Type*} [CommRing A] (a : Fr π → A) (p : π)
    (c : {c : Fin M // c ∉ π}) : row π a p c.1 = a (p, c) := by
  simp [row, c.2]

theorem row_map (π : Finset (Fin M)) {A B : Type*} [CommRing A] [CommRing B] (σ : A →+* B)
    (a : Fr π → A) (p : π) : (fun c => σ (row π a p c)) = row π (fun x => σ (a x)) p := by
  funext c
  by_cases h : c ∈ π
  · by_cases h' : c = p.1 <;> simp [row, h, h']
  · simp [row, h]

/-- Uniqueness of chart coordinates: if the rows of `a` lie in the span of the rows of `a'`,
then `a = a'`. -/
theorem chart_unique (π : Finset (Fin M)) {K : Type*} [Field K] (a a' : Fr π → K)
    (h : ∀ p, row π a p ∈ Submodule.span K (Set.range (row π a'))) : a = a' := by
  funext ⟨p, c⟩
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (h p)
  have key : ∀ q : π, μ q = if q = p then 1 else 0 := by
    intro q
    have := congrFun hμ q.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row_pivot] at this
    simpa using this
  have hrow : row π a p = row π a' p := by
    rw [← hμ]
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, key]
    simp [Finset.sum_ite_eq']
  have := congrFun hrow c.1
  rwa [row_free, row_free] at this

/-- The restriction of a subspace of `K^M` to the coordinates `π`. -/
def restr (π : Finset (Fin M)) {K : Type*} [Field K] (Λ : Submodule K (Fin M → K)) :
    Λ →ₗ[K] (π → K) :=
  LinearMap.pi fun p => (LinearMap.proj p.1).comp Λ.subtype

/-- Every subspace has a set of pivot coordinates on which it projects isomorphically. -/
theorem exists_pivots {K : Type*} [Field K] (Λ : Submodule K (Fin M → K)) :
    ∃ π : Finset (Fin M), Function.Bijective (restr π Λ) := by
  let ρ : Fin M → Module.Dual K Λ := fun c => (LinearMap.proj c).comp Λ.subtype
  have hspan : Submodule.span K (Set.range ρ) = ⊤ := by
    have hsurj := LinearMap.dualMap_surjective_of_injective (K := K) (f := Λ.subtype)
      Λ.injective_subtype
    rw [eq_top_iff]
    intro φ _
    obtain ⟨ψ, rfl⟩ := hsurj φ
    have hφ : (Λ.subtype).dualMap ψ = ∑ c : Fin M, ψ (fun j => if c = j then 1 else 0) • ρ c := by
      ext v
      simp only [LinearMap.dualMap_apply, LinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtype, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, ρ, LinearMap.coe_proj, Function.eval]
      conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ ψ (v : Fin M → K)]
      simp [mul_comm]
    rw [hφ]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  obtain ⟨b, -, -, hsub, hli⟩ := exists_linearIndepOn_extension (K := K) (v := ρ)
    (s := (∅ : Set (Fin M))) (t := Set.univ) (linearIndepOn_empty K ρ) (Set.empty_subset _)
  have hspan' : Submodule.span K (ρ '' b) = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    exact hsub ⟨c, trivial, rfl⟩
  refine ⟨b.toFinset, ?_⟩
  have hinj : Function.Injective (restr b.toFinset Λ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : ∀ c ∈ b, ρ c v = 0 := fun c hc => by
      have := congrFun hv ⟨c, by simpa using hc⟩
      simpa [restr, ρ] using this
    rw [← Module.forall_dual_apply_eq_zero_iff K v]
    intro φ
    have : φ ∈ Submodule.span K (ρ '' b) := hspan' ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx => obtain ⟨c, hc, rfl⟩ := hx; exact hv' c hc
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  have hcard : Module.finrank K Λ = b.toFinset.card := by
    have h1 : LinearIndependent K (fun c : b => ρ c) := hli
    have h2 := finrank_span_eq_card h1
    have h3 : Set.range (fun c : b => ρ c) = ρ '' b := by
      ext; simp
    rw [h3, hspan', finrank_top, Subspace.dual_finrank_eq] at h2
    simpa [Set.toFinset_card] using h2
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [hcard])).1 hinj

/-- **Existence of a chart.** Every subspace of `K^M` is the row span of a chart matrix. -/
theorem exists_chart {K : Type*} [Field K] (Λ : Submodule K (Fin M → K)) :
    ∃ (π : Finset (Fin M)) (a : Fr π → K), Λ = Submodule.span K (Set.range (row π a)) := by
  obtain ⟨π, hbij⟩ := exists_pivots Λ
  let e := LinearEquiv.ofBijective (restr π Λ) hbij
  let v : π → Λ := fun p => e.symm (Pi.single p 1)
  have hv : ∀ p (q : π), (v p : Fin M → K) q.1 = if q = p then 1 else 0 := by
    intro p q
    have := congrFun (e.apply_symm_apply (Pi.single p 1)) q
    simp only [e, LinearEquiv.ofBijective_apply] at this
    simpa [restr, Pi.single_apply, v, e] using this
  let a : Fr π → K := fun x => (v x.1 : Fin M → K) x.2.1
  have hrow : ∀ p, row π a p = (v p : Fin M → K) := by
    intro p
    funext c
    by_cases hc : c ∈ π
    · rw [show c = (⟨c, hc⟩ : π).1 from rfl, row_pivot, hv]
    · simp [row, hc, a]
  refine ⟨π, a, le_antisymm ?_ ?_⟩
  · intro w hw
    have hR : ∀ p, restr π Λ (v p) = Pi.single p 1 := fun p => e.apply_symm_apply _
    have : (⟨w, hw⟩ : Λ) = ∑ p : π, (restr π Λ ⟨w, hw⟩ p) • v p := by
      apply hbij.1
      funext q
      simp [map_sum, hR, Pi.single_apply]
    have h2 : w = ∑ p : π, (restr π Λ ⟨w, hw⟩ p) • (v p : Fin M → K) := by
      have := congrArg Subtype.val this
      simpa using this
    rw [h2]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨p, (hrow p)⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    rw [hrow]
    exact (v p).2

end Chart


end KLOS.Chow.N1

end

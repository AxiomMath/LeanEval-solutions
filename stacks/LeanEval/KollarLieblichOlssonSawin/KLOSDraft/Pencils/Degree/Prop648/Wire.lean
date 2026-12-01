module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs

set_option maxSynthPendingDepth 3

/-!
# Helper lemmas for the wiring of book 6.4.8 (cluster P-deg)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem compactSpace_of_proper [IsProper f] : CompactSpace X := by
  have : QuasiCompact f := inferInstance
  have h := QuasiCompact.isCompact_preimage (f := f) Set.univ isOpen_univ isCompact_univ
  exact ⟨by simpa using h⟩

theorem exists_closedPt_specializes [CompactSpace X] (x : X) :
    ∃ c : X, IsClosed ({c} : Set X) ∧ x ⤳ c := by
  obtain ⟨V, hVS, hVne, hVc, hmin⟩ :=
    (isClosed_closure (s := ({x} : Set X))).exists_minimal_nonempty_closed_subset ⟨x, subset_closure rfl⟩
  obtain ⟨c, hc⟩ := hVne
  have hcl : ∀ y ∈ V, closure ({y} : Set X) = V := fun y hy =>
    hmin _ (closure_minimal (by simpa using hy) hVc) ⟨y, subset_closure rfl⟩ isClosed_closure
  have hV : V = {c} := by
    ext y; constructor
    · intro hy
      have : closure ({y} : Set X) = closure {c} := by rw [hcl y hy, hcl c hc]
      exact (inseparable_iff_closure_eq.mpr this).eq
    · rintro rfl; exact hc
  refine ⟨c, hV ▸ hVc, ?_⟩
  exact specializes_iff_mem_closure.mpr (hVS hc)

/-- A point in general position for a curve is closed if it is not the curve. -/
theorem isClosed_of_lt_curve {c w : X} (hc : IsCurvePt c) (hcw : c ⤳ w) (hne : w ≠ c) :
    IsClosed ({w} : Set X) := by
  have h1 : w < c := lt_of_le_not_ge (show w ≤ c from hcw)
    (fun h => hne ((hcw.antisymm (show w ⤳ c from h)).eq.symm))
  have hc1 : height c = 1 := hc
  have hlt : height c < ⊤ := by rw [hc1]; exact ENat.coe_lt_top 1
  have e1 : height w < height c :=
    Order.height_strictMono h1 (lt_of_le_of_lt (Order.height_mono h1.le) hlt)
  rw [hc1] at e1
  have hh : height w = 0 := ENat.lt_one_iff_eq_zero.mp e1
  exact (isMin_iff_isClosed_singleton w).mp (Order.height_eq_zero.mp hh)

/-- A closed set of closed points of a Noetherian quasi-sober space is finite. -/
theorem finite_of_closed_of_closedPts [TopologicalSpace.NoetherianSpace X] [QuasiSober X] {T : Set X}
    (hT : IsClosed T) (hcl : ∀ b ∈ T, IsClosed ({b} : Set X)) : T.Finite := by
  obtain ⟨S, hSf, hScl, hSirr, hBS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hT
  have hsing : ∀ t ∈ S, ∃ g, t = {g} := by
    intro t ht
    have hg := (hSirr t ht).genericPoint_closure_eq
    rw [(hScl t ht).closure_eq] at hg
    obtain ⟨g, hg⟩ : ∃ g, closure ({g} : Set X) = t := ⟨_, hg⟩
    have hgB : g ∈ T := by
      rw [hBS]; exact ⟨t, ht, hg ▸ subset_closure rfl⟩
    exact ⟨g, by rw [← hg, (hcl _ hgB).closure_eq]⟩
  rw [hBS]
  refine hSf.sUnion fun t ht => ?_
  obtain ⟨g, rfl⟩ := hsing t ht
  exact Set.finite_singleton g

/-- A curve lying in no member of `D` meets `tSupp D` in a finite set. -/
theorem finite_inter_tSupp [TopologicalSpace.NoetherianSpace X] [QuasiSober X] {c : X}
    (hc : IsCurvePt c) {D : Set (CodimOne X)} (hD : D.Finite) (hcD : c ∉ tSupp D) :
    (closure ({c} : Set X) ∩ tSupp D).Finite := by
  have hcl : IsClosed (tSupp D) := by
    unfold tSupp
    exact hD.isClosed_biUnion fun y _ => isClosed_closure
  refine finite_of_closed_of_closedPts (isClosed_closure.inter hcl) ?_
  rintro w ⟨hw, hwD⟩
  exact isClosed_of_lt_curve hc (specializes_iff_mem_closure.mpr hw)
    (fun h => hcD (h ▸ hwD))

/-- A curve in general position meets some member in a nonempty finite set, so `1 ≤ tDeg`. -/
theorem one_le_tDeg [IsProper f] (hX : NPVar X k f) (𝒟 : Set (Set (CodimOne X))) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (c : X) (hc : IsCurvePt c) (hGP : InGeneralPosition 𝒟 B c) :
    1 ≤ tDeg 𝒟 c := by
  haveI := compactSpace_of_proper (f := f)
  haveI := hX.irreducible
  haveI : IsNoetherian X := isNoetherian_of_isProper_of_locallyOfFiniteType k f
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  obtain ⟨x, hx, hcx⟩ := exists_closedPt_specializes c
  obtain ⟨D, hD, hxD⟩ := hB.cover x hx
  have hne : (closure ({c} : Set X) ∩ tSupp D).Nonempty :=
    ⟨x, specializes_iff_mem_closure.mp hcx, hxD⟩
  have hcD : c ∉ tSupp D := hGP.1 (by have : height c = 1 := hc; rw [this]) D hD
  have hfin := finite_inter_tSupp hc (hB.finite_nonempty D hD).1 hcD
  refine le_trans (Set.one_le_encard_iff_nonempty.mpr hne) ?_
  unfold tDeg
  haveI : Nonempty X := ⟨c⟩
  refine le_trans ?_ (le_iSup₂ (f := fun D (_ : D ∈ 𝒟) => if (closure ({c} : Set X) ∩ tSupp D).Finite
    then (closure ({c} : Set X) ∩ tSupp D).encard else 0) D hD)
  simp [hfin]

theorem isCodimTwo_union {B B' : Set X} (h : IsCodimTwo B) (h' : IsCodimTwo B') :
    IsCodimTwo (B ∪ B') :=
  ⟨h.1.union h'.1, fun b hb => hb.elim (h.2 b) (h'.2 b)⟩

theorem nat_rel (t0 t : ℕ∞) (a b p₀ q₀ p q n0 n : ℕ) (hab : (a : ℕ∞) * t0 = b * t)
    (h0 : (q₀ : ℕ∞) * t0 = ((p₀ * n0 : ℕ) : ℕ∞)) (h : (q : ℕ∞) * t = ((p * n : ℕ) : ℕ∞)) :
    q * a * p₀ * n0 = q₀ * b * p * n := by
  have h0' : ((p₀ : ℕ∞) * n0) = q₀ * t0 := by exact_mod_cast h0.symm
  have h' : ((p : ℕ∞) * n) = q * t := by exact_mod_cast h.symm
  have : ((q * a * p₀ * n0 : ℕ) : ℕ∞) = ((q₀ * b * p * n : ℕ) : ℕ∞) := by
    push_cast
    calc (q : ℕ∞) * a * p₀ * n0 = q * a * (p₀ * n0) := by ring
      _ = q * a * (q₀ * t0) := by rw [h0']
      _ = q * q₀ * (a * t0) := by ring
      _ = q * q₀ * (b * t) := by rw [hab]
      _ = q₀ * b * (q * t) := by ring
      _ = q₀ * b * (p * n) := by rw [h']
      _ = _ := by ring
  exact_mod_cast this

/-- A pencil in general position for a curve misses it in the base locus. -/
theorem disjoint_of_gp_curve {𝒟 : Set (Set (CodimOne X))} {B : Set X} {c : X}
    (hc : IsCurvePt c) (h : InGeneralPosition 𝒟 B c) : Disjoint (closure {c}) B := by
  rw [Set.disjoint_left]
  intro b hb hbB
  obtain ⟨w, hcw, hwb, hwc, hwb'⟩ := h.2 b ⟨hb, hbB⟩
  have h1 : w < c := lt_of_le_not_ge (show w ≤ c from hcw)
    (fun h => hwc ((hcw.antisymm (show w ⤳ c from h)).symm.eq))
  have h2 : b < w := lt_of_le_not_ge (show b ≤ w from hwb)
    (fun h => hwb' ((show w ⤳ b from hwb).antisymm (show b ⤳ w from h)).eq)
  have hc1 : height c = 1 := hc
  have hlt : height c < ⊤ := by rw [hc1]; exact ENat.coe_lt_top 1
  have hw : height w < ⊤ := lt_of_le_of_lt (Order.height_mono h1.le) hlt
  have e1 : height w < height c := Order.height_strictMono h1 hw
  have e2 : height b < height w := Order.height_strictMono h2
    (lt_of_le_of_lt (Order.height_mono h2.le) hw)
  rw [hc1] at e1
  have : height w = 0 := ENat.lt_one_iff_eq_zero.mp e1
  rw [this] at e2
  simp at e2

theorem final_arith (t : ℕ∞) (a' b' p q n0 n : ℕ) (hnat : a' * n0 = b' * n)
    (h : (q : ℕ∞) * t = ((p * n : ℕ) : ℕ∞)) :
    ((b' * q : ℕ) : ℕ∞) * t = ((p * a' * n0 : ℕ) : ℕ∞) := by
  have e : p * a' * n0 = p * (b' * n) := by rw [← hnat]; ring
  rw [e]
  calc ((b' * q : ℕ) : ℕ∞) * t = b' * ((q : ℕ∞) * t) := by push_cast; ring
    _ = b' * ((p * n : ℕ) : ℕ∞) := by rw [h]
    _ = _ := by push_cast; ring

end KLOS.P648

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Abstract

set_option maxSynthPendingDepth 3

/-!
# Fibres of a linear pencil over arbitrary places (abstract form)

For `F = k(t)`, `y` vertical and `S` the set of vertical `j` with the same valuation ring as `y`, all
generically reduced: either `v y t < 0` and `1_S = max 0 (-v t)`, or there is an irreducible `q`
with `1_S = v (q(t)) + deg q * max 0 (-v t)` (the fibre over the place `q` is `div (q(t))` plus
`deg q` times the polar divisor of `t`).
-/

@[expose] public noncomputable section

open Polynomial Classical

namespace KLOS.TrueMembers

variable {K : Type*} [Field K] {k : Type*} [Field k] [Algebra k K] {ι : Type*}
variable {v : ι → K → ℤ}

theorem aeval_mem_adjoin (t : K) (p : k[X]) :
    Polynomial.aeval t p ∈ IntermediateField.adjoin k {t} :=
  IntermediateField.algebra_adjoin_le_adjoin k {t} (Polynomial.aeval_mem_adjoin_singleton k t (p := p))

theorem sign_eq_of_pos_irred {τ : K} (hτ : Transcendental k τ) {q : k[X]} (hirr : Irreducible q)
    {w w' : K → ℤ} (hw : IsOrd k w) (hw' : IsOrd k w') (h : 0 < w (Polynomial.aeval τ q))
    (h' : 0 < w' (Polynomial.aeval τ q)) {g : K} (hg : g ∈ IntermediateField.adjoin k {τ})
    (hg0 : g ≠ 0) : 0 ≤ w g ↔ 0 ≤ w' g := by
  obtain ⟨n, hn⟩ := exists_val_eq_irred hτ hirr hg hg0
  rw [hn w hw h, hn w' hw' h']
  exact ⟨fun H => by nlinarith, fun H => by nlinarith⟩

/-- Fibre over the finite place `q` (an irreducible polynomial with `v y (q t) > 0`). -/
theorem indicator_eq_finite_place {t : K} (ht : Transcendental k t) (hv : ∀ i, IsOrd k (v i))
    (y : ι) {q : k[X]} (hirr : Irreducible q) (hqpos : 0 < v y (Polynomial.aeval t q))
    (S : Set ι) (hS : ∀ j, j ∈ S ↔ Vert k v t j ∧ SameRing k v t y j)
    (hred : ∀ j ∈ S, ∃ π ∈ IntermediateField.adjoin k {t}, π ≠ 0 ∧ v j π = 1) :
    ∀ j, (if j ∈ S then (1 : ℤ) else 0) =
      v j (Polynomial.aeval t q) + q.natDegree * max 0 (- v j t) := by
  have hinj := transcendental_iff_injective.1 ht
  have ht0 := transcendental_ne_zero' ht
  have htF : t ∈ IntermediateField.adjoin k {t} := IntermediateField.mem_adjoin_simple_self k t
  have hq0 : q ≠ 0 := hirr.ne_zero
  have hdeg : 0 < q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2
    (Polynomial.degree_pos_of_irreducible hirr)
  have hnn : 0 ≤ v y t := by
    have := nn_of_pos_aeval (hv y) ht hq0 hdeg hqpos
    exact this.resolve_left ht0
  have hqne : Polynomial.aeval t q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq0
  have hQF := aeval_mem_adjoin (k := k) t q
  intro j
  by_cases hj : j ∈ S
  · obtain ⟨hjv, hjs⟩ := (hS j).1 hj
    have hjt : 0 ≤ v j t := (hjs t htF ht0).1 hnn
    have hjpos := pos_of_sameRing (hv j) (hv y) hjs hQF hqne hqpos
    obtain ⟨π, hπF, hπ0, hπ1⟩ := hred j hj
    obtain ⟨n, hn⟩ := exists_val_eq_irred ht hirr hπF hπ0
    have h1 : v j (Polynomial.aeval t q) = 1 :=
      eq_one_of_mul hjpos (by rw [← hn (v j) (hv j) hjpos, hπ1])
    rw [if_pos hj, h1, max_eq_left (by omega)]
    ring
  · rw [if_neg hj]
    by_cases hjt : 0 ≤ v j t
    · have hnnj : Nn (v j) (Polynomial.aeval t q) := Nn.aeval (hv j) (Or.inr hjt) q
      have hge := hnnj.resolve_left hqne
      have h0 : v j (Polynomial.aeval t q) = 0 := by
        by_contra hne
        have hgt : 0 < v j (Polynomial.aeval t q) := lt_of_le_of_ne hge (Ne.symm hne)
        apply hj
        rw [hS]
        refine ⟨⟨(Polynomial.aeval t q)⁻¹, inv_mem hQF, inv_ne_zero hqne, ?_⟩, ?_⟩
        · rw [(hv j).inv hqne]; omega
        · intro g hg hg0
          exact sign_eq_of_pos_irred ht hirr (hv y) (hv j) hqpos hgt hg hg0
      rw [h0, max_eq_left (by omega)]; ring
    · push Not at hjt
      have := (val_aeval_of_neg (hv j) ht hjt _ q hq0 rfl).2
      rw [this, max_eq_right (by omega)]; ring

/-- A vertical `y` with `t` integral at `y` lies over a finite place. -/
theorem exists_finite_place {t : K} (ht : Transcendental k t) (hv : ∀ i, IsOrd k (v i))
    (y : ι) (hvert : Vert k v t y) (hnn : 0 ≤ v y t) :
    ∃ q : k[X], Irreducible q ∧ 0 < v y (Polynomial.aeval t q) := by
  obtain ⟨g, hgF, hg0, hgneg⟩ := hvert
  exact exists_irred_pos (hv y) ht (Or.inr hnn) hgF hg0 hgneg

/-- Fibre over the place at infinity. -/
theorem indicator_eq_infinite_place {t : K} (ht : Transcendental k t) (hv : ∀ i, IsOrd k (v i))
    (y : ι) (hvert : Vert k v t y) (hneg : v y t < 0)
    (S : Set ι) (hS : ∀ j, j ∈ S ↔ Vert k v t j ∧ SameRing k v t y j)
    (hred : ∀ j ∈ S, ∃ π ∈ IntermediateField.adjoin k {t}, π ≠ 0 ∧ v j π = 1) :
    ∀ j, (if j ∈ S then (1 : ℤ) else 0) = max 0 (- v j t) := by
  have ht0 := transcendental_ne_zero ht
  have htF : t ∈ IntermediateField.adjoin k {t} := IntermediateField.mem_adjoin_simple_self k t
  set s := t⁻¹ with hs_def
  have hs : Transcendental k s := by
    intro hal
    apply ht
    have := hal.inv
    simpa [hs_def] using this
  have hs0 := transcendental_ne_zero hs
  have hFs : IntermediateField.adjoin k {t} ≤ IntermediateField.adjoin k {s} := by
    rw [IntermediateField.adjoin_simple_le_iff]
    have : t = s⁻¹ := by simp [hs_def]
    rw [this]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k s)
  have hsF : s ∈ IntermediateField.adjoin k {t} := inv_mem htF
  have hsa : ∀ j, v j (s - algebraMap k K 0) = - v j t := fun j => by
    simp [hs_def, (hv j).inv ht0]
  have hpos : 0 < v y (s - algebraMap k K 0) := by rw [hsa]; omega
  intro j
  by_cases hj : j ∈ S
  · obtain ⟨hjv, hjs⟩ := (hS j).1 hj
    have hjpos : 0 < v j s := pos_of_sameRing (hv j) (hv y) hjs hsF hs0 (by simpa using hpos)
    obtain ⟨π, hπF, hπ0, hπ1⟩ := hred j hj
    obtain ⟨n, hn⟩ := exists_val_eq hs 0 (hFs hπF) hπ0
    have hjpos' : 0 < v j (s - algebraMap k K 0) := by simpa using hjpos
    have h1 : v j (s - algebraMap k K 0) = 1 :=
      eq_one_of_mul hjpos' (by rw [← hn (v j) (hv j) hjpos', hπ1])
    rw [hsa] at h1
    rw [if_pos hj, max_eq_right (by omega)]; omega
  · rw [if_neg hj]
    by_cases hjt : v j t < 0
    · exfalso; apply hj
      rw [hS]
      refine ⟨⟨t, htF, ht0, hjt⟩, fun g hg hg0 => ?_⟩
      have hjp : 0 < v j (s - algebraMap k K 0) := by rw [hsa]; omega
      exact sign_eq_of_pos hs 0 (hv y) (hv j) hpos hjp (hFs hg) hg0
    · push Not at hjt
      rw [max_eq_left (by omega)]

/-- Zero divisor of `q(t)` plus `deg q` times the polar divisor, without reducedness. -/
theorem divisor_finite_place {t : K} (ht : Transcendental k t) (hv : ∀ i, IsOrd k (v i))
    (y : ι) {q : k[X]} (hirr : Irreducible q) (hqpos : 0 < v y (Polynomial.aeval t q))
    (S : Set ι) (hS : ∀ j, j ∈ S ↔ Vert k v t j ∧ SameRing k v t y j) (j : ι) :
    (j ∈ S → 1 ≤ v j (Polynomial.aeval t q) ∧ max 0 (- v j t) = 0) ∧
    (j ∉ S → v j (Polynomial.aeval t q) + q.natDegree * max 0 (- v j t) = 0) := by
  have hinj := transcendental_iff_injective.1 ht
  have ht0 := transcendental_ne_zero' ht
  have htF : t ∈ IntermediateField.adjoin k {t} := IntermediateField.mem_adjoin_simple_self k t
  have hq0 : q ≠ 0 := hirr.ne_zero
  have hdeg : 0 < q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2
    (Polynomial.degree_pos_of_irreducible hirr)
  have hnn : 0 ≤ v y t := by
    have := nn_of_pos_aeval (hv y) ht hq0 hdeg hqpos
    exact this.resolve_left ht0
  have hqne : Polynomial.aeval t q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq0
  have hQF := aeval_mem_adjoin (k := k) t q
  constructor
  · intro hj
    obtain ⟨hjv, hjs⟩ := (hS j).1 hj
    have hjt : 0 ≤ v j t := (hjs t htF ht0).1 hnn
    have hjpos := pos_of_sameRing (hv j) (hv y) hjs hQF hqne hqpos
    exact ⟨by omega, max_eq_left (by omega)⟩
  · intro hj
    by_cases hjt : 0 ≤ v j t
    · have hnnj : Nn (v j) (Polynomial.aeval t q) := Nn.aeval (hv j) (Or.inr hjt) q
      have hge := hnnj.resolve_left hqne
      have h0 : v j (Polynomial.aeval t q) = 0 := by
        by_contra hne
        have hgt : 0 < v j (Polynomial.aeval t q) := lt_of_le_of_ne hge (Ne.symm hne)
        apply hj
        rw [hS]
        refine ⟨⟨(Polynomial.aeval t q)⁻¹, inv_mem hQF, inv_ne_zero hqne, ?_⟩, ?_⟩
        · rw [(hv j).inv hqne]; omega
        · intro g hg hg0
          exact sign_eq_of_pos_irred ht hirr (hv y) (hv j) hqpos hgt hg hg0
      rw [h0, max_eq_left (by omega)]; ring
    · push Not at hjt
      have := (val_aeval_of_neg (hv j) ht hjt _ q hq0 rfl).2
      rw [this, max_eq_right (by omega)]; ring

/-- At infinity: the members over the place are exactly the poles of `t`. -/
theorem divisor_infinite_place {t : K} (ht : Transcendental k t) (hv : ∀ i, IsOrd k (v i))
    (y : ι) (hvert : Vert k v t y) (hneg : v y t < 0)
    (S : Set ι) (hS : ∀ j, j ∈ S ↔ Vert k v t j ∧ SameRing k v t y j) (j : ι) :
    (j ∈ S → v j t < 0) ∧ (j ∉ S → 0 ≤ v j t) := by
  have ht0 := transcendental_ne_zero ht
  have htF : t ∈ IntermediateField.adjoin k {t} := IntermediateField.mem_adjoin_simple_self k t
  set s := t⁻¹ with hs_def
  have hs : Transcendental k s := by
    intro hal
    apply ht
    have := hal.inv
    simpa [hs_def] using this
  have hFs : IntermediateField.adjoin k {t} ≤ IntermediateField.adjoin k {s} := by
    rw [IntermediateField.adjoin_simple_le_iff]
    have : t = s⁻¹ := by simp [hs_def]
    rw [this]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k s)
  have hsa : ∀ j, v j (s - algebraMap k K 0) = - v j t := fun j => by
    simp [hs_def, (hv j).inv ht0]
  have hpos : 0 < v y (s - algebraMap k K 0) := by rw [hsa]; omega
  constructor
  · intro hj
    obtain ⟨hjv, hjs⟩ := (hS j).1 hj
    have hsF : s ∈ IntermediateField.adjoin k {t} := inv_mem htF
    have hjpos : 0 < v j s := pos_of_sameRing (hv j) (hv y) hjs hsF (transcendental_ne_zero hs)
      (by simpa using hpos)
    have := hsa j
    simp only [map_zero, sub_zero] at this
    omega
  · intro hj
    by_contra hjt
    push Not at hjt
    apply hj
    rw [hS]
    refine ⟨⟨t, htF, ht0, hjt⟩, fun g hg hg0 => ?_⟩
    have hjp : 0 < v j (s - algebraMap k K 0) := by rw [hsa]; omega
    exact sign_eq_of_pos hs 0 (hv y) (hv j) hpos hjp (hFs hg) hg0

end KLOS.TrueMembers

end

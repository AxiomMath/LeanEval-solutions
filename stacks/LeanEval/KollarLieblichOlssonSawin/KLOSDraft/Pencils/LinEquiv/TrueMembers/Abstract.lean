module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Valuation

set_option maxSynthPendingDepth 3

/-!
# E13, abstract form

For a family of order functions `v j` on `K ⊇ k` and `t ∈ K` transcendental over `k`, `F = k(t)`:
if `S` is the set of `j` with `F ⊄ 𝒪_j` and the same valuation ring on `F` as `y₁`, where `y₁` is
`k`-rational, and every `j ∈ S` is generically reduced, then there is `h ∈ Fˣ` with
`1_S(j) = v j h + max 0 (- v j t)` for all `j`.
-/

@[expose] public noncomputable section

open Polynomial Classical

namespace KLOS.TrueMembers

variable {K : Type*} [Field K] {k : Type*} [Field k] [Algebra k K] {ι : Type*}

/-- `F ⊄ 𝒪_j`. -/
def Vert (k : Type*) [Field k] [Algebra k K] (v : ι → K → ℤ) (t : K) (j : ι) : Prop :=
  ∃ g ∈ IntermediateField.adjoin k {t}, g ≠ 0 ∧ v j g < 0

/-- `F ∩ 𝒪_i = F ∩ 𝒪_j`. -/
def SameRing (k : Type*) [Field k] [Algebra k K] (v : ι → K → ℤ) (t : K) (i j : ι) : Prop :=
  ∀ g ∈ IntermediateField.adjoin k {t}, g ≠ 0 → (0 ≤ v i g ↔ 0 ≤ v j g)

variable {v : ι → K → ℤ}

theorem Nn.sub_alg {w : K → ℤ} (hw : IsOrd k w) {x : K} (hx : Nn w x) (a : k) :
    Nn w (x - algebraMap k K a) := by
  have : x - algebraMap k K a = x + algebraMap k K (-a) := by simp [sub_eq_add_neg]
  rw [this]
  exact hx.add hw (Nn.alg hw _)

theorem ne_alg_of_transcendental {t : K} (ht : Transcendental k t) (a : k) :
    t - algebraMap k K a ≠ 0 := by
  have hinj := transcendental_iff_injective.1 ht
  have : t ≠ algebraMap k K a := fun h => by
    have := hinj (a₁ := X) (a₂ := C a) (by simpa using h)
    exact absurd this (by simp [Polynomial.X_ne_C])
  exact sub_ne_zero.2 this

theorem transcendental_ne_zero {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  simpa using ne_alg_of_transcendental ht 0

/-- Two order functions positive on `τ - a` agree on the sign of every element of `k(τ)`. -/
theorem sign_eq_of_pos {τ : K} (hτ : Transcendental k τ) (a : k) {w w' : K → ℤ} (hw : IsOrd k w)
    (hw' : IsOrd k w') (h : 0 < w (τ - algebraMap k K a)) (h' : 0 < w' (τ - algebraMap k K a))
    {g : K} (hg : g ∈ IntermediateField.adjoin k {τ}) (hg0 : g ≠ 0) : 0 ≤ w g ↔ 0 ≤ w' g := by
  obtain ⟨n, hn⟩ := exists_val_eq hτ a hg hg0
  rw [hn w hw h, hn w' hw' h']
  exact ⟨fun H => by nlinarith, fun H => by nlinarith⟩

/-- Positivity transfers across equal rings. -/
theorem pos_of_sameRing {t : K} {i j : ι} (hv : IsOrd k (v j)) (hi : IsOrd k (v i))
    (hs : SameRing k v t i j) {g : K} (hg : g ∈ IntermediateField.adjoin k {t}) (hg0 : g ≠ 0)
    (hpos : 0 < v i g) : 0 < v j g := by
  have h1 : 0 ≤ v j g := (hs g hg hg0).1 hpos.le
  by_contra hcon
  have h0 : v j g = 0 := le_antisymm (not_lt.1 hcon) h1
  have hgi : g⁻¹ ∈ IntermediateField.adjoin k {t} := inv_mem hg
  have h2 : 0 ≤ v i g⁻¹ := (hs _ hgi (inv_ne_zero hg0)).2 (by rw [hv.inv hg0, h0]; simp)
  rw [hi.inv hg0] at h2
  omega

theorem eq_one_of_mul {n w : ℤ} (hw : 0 < w) (h : n * w = 1) : w = 1 :=
  Int.eq_one_of_mul_eq_one_left hw.le h

/-- **E13, abstract form.** -/
theorem exists_div_eq_of_true_member {t : K} (ht : Transcendental k t) (hv : ∀ i, IsOrd k (v i))
    (y₁ : ι) (hvert : Vert k v t y₁)
    (hkr : ∀ g ∈ IntermediateField.adjoin k {t}, g ≠ 0 → 0 ≤ v y₁ g →
      ∃ a : k, g - algebraMap k K a = 0 ∨ 0 < v y₁ (g - algebraMap k K a))
    (S : Set ι) (hS : ∀ j, j ∈ S ↔ Vert k v t j ∧ SameRing k v t y₁ j)
    (hred : ∀ j ∈ S, ∃ π ∈ IntermediateField.adjoin k {t}, π ≠ 0 ∧ v j π = 1) :
    ∃ h ∈ IntermediateField.adjoin k {t}, h ≠ 0 ∧
      ∀ j, (if j ∈ S then (1 : ℤ) else 0) = v j h + max 0 (- v j t) := by
  have ht0 := transcendental_ne_zero ht
  have htF : t ∈ IntermediateField.adjoin k {t} := IntermediateField.mem_adjoin_simple_self k t
  by_cases hnn : 0 ≤ v y₁ t
  · -- finite place
    obtain ⟨a, ha⟩ := hkr t htF ht0 hnn
    have hta := ne_alg_of_transcendental ht a
    have hpos : 0 < v y₁ (t - algebraMap k K a) := ha.resolve_left hta
    have haF : algebraMap k K a ∈ IntermediateField.adjoin k {t} := IntermediateField.algebraMap_mem _ a
    have htaF : t - algebraMap k K a ∈ IntermediateField.adjoin k {t} := sub_mem htF haF
    refine ⟨t - algebraMap k K a, htaF, hta, fun j => ?_⟩
    by_cases hj : j ∈ S
    · obtain ⟨hjv, hjs⟩ := (hS j).1 hj
      have hjt : 0 ≤ v j t := (hjs t htF ht0).1 hnn
      have hjpos := pos_of_sameRing (hv j) (hv y₁) hjs htaF hta hpos
      obtain ⟨π, hπF, hπ0, hπ1⟩ := hred j hj
      obtain ⟨n, hn⟩ := exists_val_eq ht a hπF hπ0
      have h1 : v j (t - algebraMap k K a) = 1 :=
        eq_one_of_mul hjpos (by rw [← hn (v j) (hv j) hjpos, hπ1])
      rw [if_pos hj, h1, max_eq_left (by omega)]
      ring
    · rw [if_neg hj]
      by_cases hjt : 0 ≤ v j t
      · have hnnj : Nn (v j) (t - algebraMap k K a) := Nn.sub_alg (hv j) (Or.inr hjt) a
        have hge := hnnj.resolve_left hta
        have h0 : v j (t - algebraMap k K a) = 0 := by
          by_contra hne
          have hgt : 0 < v j (t - algebraMap k K a) := lt_of_le_of_ne hge (Ne.symm hne)
          apply hj
          rw [hS]
          refine ⟨⟨(t - algebraMap k K a)⁻¹, inv_mem htaF, inv_ne_zero hta, ?_⟩, ?_⟩
          · rw [(hv j).inv hta]; omega
          · intro g hg hg0
            exact sign_eq_of_pos ht a (hv y₁) (hv j) hpos hgt hg hg0
        rw [h0, max_eq_left (by omega)]; ring
      · push Not at hjt
        have : v j (t - algebraMap k K a) = v j t := by
          by_cases ha0 : a = 0
          · subst ha0; simp
          · have hane : algebraMap k K a ≠ 0 := by simpa using ha0
            have := (hv j).sub_of_lt ht0 hane (by rw [(hv j).const a ha0]; exact hjt)
            exact this.2
        rw [this, max_eq_right (by omega)]; ring
  · -- place at infinity: use s = t⁻¹
    push Not at hnn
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
    have hpos : 0 < v y₁ (s - algebraMap k K 0) := by rw [hsa]; omega
    refine ⟨1, one_mem _, one_ne_zero, fun j => ?_⟩
    rw [(hv j).one, zero_add]
    by_cases hj : j ∈ S
    · obtain ⟨hjv, hjs⟩ := (hS j).1 hj
      have hjpos : 0 < v j s := pos_of_sameRing (hv j) (hv y₁) hjs hsF hs0
        (by simpa using hpos)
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
        exact sign_eq_of_pos hs 0 (hv y₁) (hv j) hpos hjp (hFs hg) hg0
      · push Not at hjt
        rw [max_eq_left (by omega)]

end KLOS.TrueMembers

end

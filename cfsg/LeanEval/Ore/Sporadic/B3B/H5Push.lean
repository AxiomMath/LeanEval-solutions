module

public import LeanEval.Ore.Sporadic.B3B.H5Main

/-!
# H5a: pushing H4 data along a surjection with kernel of exponent 2 (`πB' : C_M(u0)-quotient → B`)

`H5Data_of_push`: from the data on `K` (the `M`-side group) and a hom `π : K →* G` all of whose kernel elements
square to `1`, the same data on `G`: `φ_G = π ∘ φ_K` is injective since `Heis` has exponent 3.
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {K G : Type*} [Group K] [Group G] [Finite K] [Finite G]

/-- `π ∘ φ` is injective when the kernel of `π` has exponent 2 -/
theorem push_injective (D : ConjData K) (π : K →* G) (hπ : ∀ k, π k = 1 → k ^ 2 = 1) :
    Function.Injective (π.comp D.φ) := by
  intro x y hxy
  apply D.φinj
  have h1 : π (D.φ (x⁻¹ * y)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_inv]
    have : π (D.φ x) = π (D.φ y) := hxy
    rw [this]; group
  have h2 := hπ _ h1
  have h3 : D.φ (x⁻¹ * y) ^ 3 = 1 := by rw [← map_pow, heis_cube_all, map_one]
  have h4 : D.φ (x⁻¹ * y) = 1 := by
    calc D.φ (x⁻¹ * y) = D.φ (x⁻¹ * y) ^ 3 * (D.φ (x⁻¹ * y) ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3, h2]; group
  have : D.φ x = D.φ y := by
    have : D.φ (x⁻¹ * y) = (D.φ x)⁻¹ * D.φ y := by rw [map_mul, map_inv]
    rw [this] at h4
    exact (inv_mul_eq_one.1 h4)
  exact this

/-- push of the conjugation data -/
@[expose] def ConjData.push (D : ConjData K) (π : K →* G) (hπ : ∀ k, π k = 1 → k ^ 2 = 1) : ConjData G where
  φ := π.comp D.φ
  φinj := push_injective D π hπ
  t := π D.t
  ht := by simp [D.ht]
  n i := π (D.n i)
  v := D.v
  ncomm i := by rw [← map_mul, ← map_mul, D.ncomm]
  nacts i y := by
    have := D.nacts i y
    simp only [MonoidHom.comp_apply]
    rw [← map_inv, ← map_mul, ← map_mul, this]

theorem ConjData.Acts.push {D : ConjData K} {π : K →* G} {hπ : ∀ k, π k = 1 → k ^ 2 = 1} {c : K} {X : Mod}
    (h : D.Acts c X) : (D.push π hπ).Acts (π c) X := by
  intro y
  have := h y
  simp only [ConjData.push, MonoidHom.comp_apply]
  rw [← map_inv, ← map_mul, ← map_mul, this]

theorem comm_push (π : K →* G) {x : K} (h : x ∈ commutatorSet K) : π x ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨π a, π b, by simp [commutatorElement_def]⟩

/-- the data on `K` (the `M`-side group) -/
structure H5DataK (K : Type*) [Group K] [Finite K] where
  D : ConjData K
  Cu : CubeData D
  S9 : S9Data D
  W3 : W3Data D
  W9 : W9Data D
  j0w : K
  j0_acts : D.Acts j0w j0

/-- **`H5Data_of_push`**: the data on `G` from the data on `K` and a surjection-like hom `π : K →* G`
whose kernel has exponent 2, together with the `G`-level inputs (`hC`, `zB`, `hE1`) -/
@[expose] noncomputable def H5Data_of_push (H : H5DataK K) (π : K →* G) (hπ : ∀ k, π k = 1 → k ^ 2 = 1)
    (hC : Nat.card (Subgroup.centralizer ({π H.D.t} : Set G)) ≤ 65303470080)
    (zB : G) (zB_sq : zB ^ 2 = 1)
    (hE1 : ∀ g j : G, IsConj j zB → Commute g j → g ∈ commutatorSet G)
    (hj0 : IsConj (π H.j0w) zB) : H5Data G where
  D := H.D.push π hπ
  hC := hC
  E :=
    { zB := zB
      zB_sq := zB_sq
      hE1 := hE1
      j0w := π H.j0w
      j0_acts := ConjData.Acts.push H.j0_acts
      j0_conj := hj0 }
  Cu :=
    { s0 := π H.Cu.s0
      s2 := π H.Cu.s2
      s3 := π H.Cu.s3
      s0_acts := ConjData.Acts.push H.Cu.s0_acts
      s2_acts := ConjData.Acts.push H.Cu.s2_acts
      s3_acts := ConjData.Acts.push H.Cu.s3_acts
      s0_cube := by rw [← map_pow, H.Cu.s0_cube, map_one]
      s2_cube := by rw [← map_pow, H.Cu.s2_cube, map_one]
      s3_cube := by rw [← map_pow, H.Cu.s3_cube, map_one] }
  S9 :=
    { s9 := π H.S9.s9
      acts := ConjData.Acts.push H.S9.acts
      pow9 := by rw [← map_pow, H.S9.pow9, map_one] }
  W3 :=
    { w := fun c σ => π (H.W3.w c σ)
      w_comm := fun c σ => comm_push π (H.W3.w_comm c σ)
      w_acts := fun c σ => ConjData.Acts.push (H.W3.w_acts c σ)
      w_pow := fun c σ => by
        show (π (H.W3.w c σ)) ^ _ = (π H.D.t) ^ _
        rw [← map_pow, H.W3.w_pow, map_zpow] }
  W9 :=
    { wit := fun W hW => by
        obtain ⟨w, hw, hwa⟩ := H.W9.wit W hW
        exact ⟨π w, comm_push π hw, ConjData.Acts.push hwa⟩ }

end CFSG.LeanEval.Ore.B3B

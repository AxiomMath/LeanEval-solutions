module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfA

/-!
# ²E₆(4) node 0: the algebra steps of the fixed-point-freeness proof

* `ad_z`: the central torus element `z` (with `Ad z (xm γ c) = xm γ (ν^{γ(α₂)} c)`) acts on `Lsp σ`
  by the scalar `ν^σ`;
* `fixed_to_sh6`: if `Ad Eg` fixes the level-1 block `v` of `Ey − 1` and the group commutator is in
  `Sh 6`, then `Ey − 1 ∈ Sh 6`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6G

variable {k : Type} [Field k]

/-! ### `ad_z` -/

section AdZ

variable [Finite k] {θ : k →+* k}

theorem ad_z_root (ν : kˣ) {z : fixedGroup k θ}
    (hzx : ∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
      (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α (((ν ^ (α (nd 1)) : kˣ) : k) * c))
    {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) :
    Ef z * e6Data.rootOp k γ * Ef z⁻¹ = ((ν ^ (γ (nd 1)) : kˣ) : k) • e6Data.rootOp k γ := by
  have h1 := congrArg (e6Data_valid.endo k) (hzx γ hγ 1)
  have hAA : Ef z * Ef z⁻¹ = 1 := by
    have := e6Data_valid.endo_mul_inv k (z : e6Data_valid.minGroup k)
    simpa [Ef] using this
  simp only [e6Data_valid.endo_mul, e6Data_valid.endo_xm, mul_one, one_smul] at h1
  have h2 : Ef z * (1 + e6Data.rootOp k γ) * Ef z⁻¹ = 1 + ((ν ^ (γ (nd 1)) : kˣ) : k) • e6Data.rootOp k γ := by
    simpa [Ef] using h1
  rw [mul_add, add_mul, mul_one, hAA] at h2
  exact add_left_cancel h2

theorem ad_z (hθ : ∀ c, θ (θ c) = c) {z : fixedGroup k θ} {ν : kˣ}
    (hzx : ∀ α, IsRoot .E6 α → ∀ c : k, (z : e6Data_valid.minGroup k) * e6Data_valid.xm k α c *
      (z : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k α (((ν ^ (α (nd 1)) : kˣ) : k) * c))
    (σ : ℤ) (X : Module.End k (Fin e6Data.d →₀ k)) (hX : X ∈ Lsp k σ) :
    Ef z * X * Ef z⁻¹ = ((ν ^ σ : kˣ) : k) • X := by
  refine Submodule.span_induction (p := fun X _ => Ef z * X * Ef z⁻¹ = ((ν ^ σ : kˣ) : k) • X)
    ?_ ?_ ?_ ?_ hX
  · rintro X ⟨γ, hγ, hl, rfl⟩
    have := ad_z_root ν hzx (mem_rootFinset.1 hγ)
    rw [hl] at this
    exact this
  · simp
  · intro x y _ _ hx hy
    rw [mul_add, add_mul, hx, hy, smul_add]
  · intro a x _ hx
    rw [mul_smul_comm, smul_mul_assoc, hx, smul_comm]

end AdZ

/-! ### shift calculus for `fixed_to_sh6` -/

section Shift

variable {n : ℕ}

theorem Pres.sh0 {G : Fin n → ℤ} {X : Module.End k (Fin n →₀ k)} (h : Pres G X) : Sh G 0 X :=
  fun a b hne => le_of_eq (by have := h a b hne; omega)

theorem Pres.neg {G : Fin n → ℤ} {X : Module.End k (Fin n →₀ k)} (h : Pres G X) :
    Pres (fun a => -G a) X := fun a b hne => by
  have := h a b hne
  simp [this]

theorem Ex.sh {G : Fin n → ℤ} {s : ℤ} {X : Module.End k (Fin n →₀ k)} (h : Ex G s X) :
    Sh G s X := fun a b hne => le_of_eq (by have := h a b hne; omega)

theorem Ex.sh_neg {G : Fin n → ℤ} {s : ℤ} {X : Module.End k (Fin n →₀ k)} (h : Ex G s X) :
    Sh (fun a => -G a) (-s) X := fun a b hne => by
  have := h a b hne
  show -G a + -s ≤ -G b
  omega

theorem Sh.sub {G : Fin n → ℤ} {s : ℤ} {X Y : Module.End k (Fin n →₀ k)} (hX : Sh G s X)
    (hY : Sh G s Y) : Sh G s (X - Y) := by
  rw [sub_eq_add_neg]; exact hX.add hY.neg

theorem Sh.ad {G : Fin n → ℤ} {s : ℤ} {M Eg Eg' : Module.End k (Fin n →₀ k)} (hM : Sh G s M)
    (h : Pres G Eg) (h' : Pres G Eg') : Sh G s (Eg * M * Eg') := by
  have h1 : Sh G (0 + s) (Eg * M) := Sh.mul hM h.sh0
  have h2 : Sh G (s + 0) (Eg * M * Eg') := Sh.mul h'.sh0 (h1.mono (by omega))
  exact h2.mono (by omega)

/-- an operator with `Sh G s` and `Sh (-G) (-t)` with `t < s` is zero -/
theorem eq_zero_of_sh_sh_neg {G : Fin n → ℤ} {s t : ℤ} {X : Module.End k (Fin n →₀ k)}
    (h : Sh G s X) (h' : Sh (fun a => -G a) (-t) X) (hst : t < s) : X = 0 := by
  apply LinearMap.ext
  intro v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg]; simp
  | single a c =>
    have h0 : ∀ b, X (Finsupp.single a 1) b = 0 := fun b => by
      by_contra hne
      have h1 := h a b hne
      have h2 : -G a + -t ≤ -G b := h' a b hne
      omega
    have : X (Finsupp.single a 1) = 0 := Finsupp.ext h0
    have e : (Finsupp.single a c : Fin n →₀ k) = c • Finsupp.single a 1 := by simp
    rw [e, map_smul, this]; simp

end Shift

theorem lspan_ex_gs [Finite k] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {X : Module.End k (Fin e6Data.d →₀ k)}
    (hX : X ∈ Lsp k σ) : Ex (Gs σ) 3 X := by
  refine Submodule.span_induction (p := fun X _ => Ex (Gs σ) 3 X) ?_ ?_ ?_ ?_ hX
  · rintro X ⟨γ, hγ, hl, rfl⟩
    have := ex_rootOp_gs (k := k) σ (mem_rootFinset.1 hγ)
    rw [hl] at this
    have e : 3 * σ * σ = 3 := by rcases hσ with rfl | rfl <;> norm_num
    rwa [e] at this
  · intro a b hne; simp at hne
  · intro x y _ _ hx hy a b hne
    by_contra hne'
    have hx0 : x (Finsupp.single a 1) b = 0 := by
      by_contra h0; exact hne' (hx a b h0)
    have hy0 : y (Finsupp.single a 1) b = 0 := by
      by_contra h0; exact hne' (hy a b h0)
    exact hne (by simp [hx0, hy0])
  · intro c x _ hx a b hne
    by_cases hc : c = 0
    · subst hc; simp at hne
    · refine hx a b ?_
      intro h0
      exact hne (by simp [h0])

theorem fixed_to_sh6 [Finite k] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {Eg Eg' Ey Ey' : Module.End k (Fin e6Data.d →₀ k)}
    (h1 : Eg * Eg' = 1) (h2 : Eg' * Eg = 1) (h3 : Ey * Ey' = 1) (h4 : Ey' * Ey = 1)
    (hP : Pres (Gs σ) Eg ∧ Pres (Gs σ) Eg') (hy3 : Sh (Gs σ) 3 (Ey - 1))
    (v : Module.End k (Fin e6Data.d →₀ k)) (hv : v ∈ Lsp k σ)
    (hv6 : Sh (Gs σ) 6 (Ey - 1 - v)) (hc : Sh (Gs σ) 6 (Eg * Ey * Eg' * Ey' - 1))
    (hcert : ∀ v' ∈ Lsp k σ, Eg * v' * Eg' = v' → v' = 0) : Sh (Gs σ) 6 (Ey - 1) := by
  obtain ⟨hPg, hPg'⟩ := hP
  set X := Ey - 1 with hX
  have hEy : Sh (Gs σ) 0 Ey := by
    have : Ey = 1 + X := by rw [hX]; abel
    rw [this]
    exact (Sh.one _).add (hy3.mono (by norm_num))
  -- Ad X − X ∈ Sh 6
  have hAdX : Sh (Gs σ) 6 (Eg * X * Eg' - X) := by
    have e : (Eg * Ey * Eg' * Ey' - 1) * Ey = Eg * X * Eg' - X := by
      have : Eg * Ey * Eg' = 1 + Eg * X * Eg' := by
        rw [hX, mul_sub, sub_mul, mul_one, h1]; abel
      calc (Eg * Ey * Eg' * Ey' - 1) * Ey = Eg * Ey * Eg' * (Ey' * Ey) - Ey := by
            rw [sub_mul, one_mul, mul_assoc]
        _ = Eg * X * Eg' - X := by
            rw [h4, mul_one, this, hX]; abel
    have := Sh.mul hEy hc
    rw [e] at this
    exact this.mono (by norm_num)
  -- w := X − v ∈ Sh 6, so Ad w − w ∈ Sh 6, hence Ad v − v ∈ Sh 6
  have hw : Sh (Gs σ) 6 (X - v) := hv6
  have hAdw : Sh (Gs σ) 6 (Eg * (X - v) * Eg' - (X - v)) := (hw.ad hPg hPg').sub hw
  have hAdv : Sh (Gs σ) 6 (Eg * v * Eg' - v) := by
    have e : Eg * v * Eg' - v = (Eg * X * Eg' - X) - (Eg * (X - v) * Eg' - (X - v)) := by
      noncomm_ring
    rw [e]
    exact hAdX.sub hAdw
  -- Ad v − v has exact shift 3 entries only, so it is 0
  have hex : Ex (Gs σ) 3 v := lspan_ex_gs hσ hv
  have hAd3 : Sh (fun a => -(Gs σ a)) (-3) (Eg * v * Eg' - v) := by
    refine Sh.sub ?_ hex.sh_neg
    exact (hex.sh_neg).ad hPg.neg hPg'.neg
  have hzero : Eg * v * Eg' - v = 0 := eq_zero_of_sh_sh_neg hAdv hAd3 (by norm_num)
  have hfix : Eg * v * Eg' = v := sub_eq_zero.1 hzero
  have hv0 : v = 0 := hcert v hv hfix
  rw [hv0, sub_zero] at hv6
  exact hv6

end CFSG.LeanEval.Ore.TwistedE6Core

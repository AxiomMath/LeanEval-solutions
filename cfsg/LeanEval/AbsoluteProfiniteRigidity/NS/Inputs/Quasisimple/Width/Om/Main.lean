module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Bruhat
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Levi

/-!
# Commutator width of `Ω` (node `wOm-main`)

`ω = u l r u'` (Bruhat); `u, r, u'` are single commutators (radical lemma, `ℓ = dMat a ∈ Ω`, `a` Singer
of determinant one); `l ∈ L ∩ Ω` has width `16 + |K|^{(6+|κ|)²}`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om

open Matrix CFSG.Open

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Transpose of a `GL` element. -/
@[expose] def glT {n : ℕ} (a : GL (Fin n) K) : GL (Fin n) K :=
  ⟨(a : Matrix (Fin n) (Fin n) K)ᵀ, ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ,
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩

theorem comm_mem_OmG (M₀ : Matrix κ κ K) {x y : GL (OI m κ) K} (hx : x ∈ OG m M₀)
    (hy : y ∈ OG m M₀) : x * y * x⁻¹ * y⁻¹ ∈ OmG m M₀ :=
  Subgroup.commutator_mem_commutator hx hy

theorem radical_mem_OmG {R : Subgroup (GL (OI m κ) K)} {M₀ : Matrix κ κ K} (hR : R ≤ OG m M₀)
    {l : GL (OI m κ) K} (hl : l ∈ OG m M₀)
    (hsurj : ∀ r ∈ R, ∃ r' ∈ R, r = l * r' * l⁻¹ * r'⁻¹) {r : GL (OI m κ) K} (hr : r ∈ R) :
    r ∈ OmG m M₀ := by
  obtain ⟨r', hr', rfl⟩ := hsurj r hr
  exact comm_mem_OmG M₀ hl (hR hr')

theorem om_radical_isCommProd {R : Subgroup (GL (OI m κ) K)} {M₀ : Matrix κ κ K}
    (hR : R ≤ OG m M₀) {l : GL (OI m κ) K} (hl : l ∈ OmG m M₀)
    (hsurj : ∀ r ∈ R, ∃ r' ∈ R, r = l * r' * l⁻¹ * r'⁻¹) {r : GL (OI m κ) K} (hr : r ∈ R) :
    ∃ h : r ∈ OmG m M₀, IsCommProd 1 (⟨r, h⟩ : OmG m M₀) := by
  have hlO : l ∈ OG m M₀ := OmG_le_OG M₀ hl
  have hmem := radical_mem_OmG hR hlO hsurj hr
  refine ⟨hmem, ?_⟩
  obtain ⟨r', hr', hrr⟩ := hsurj r hr
  have hr'Ω : r' ∈ OmG m M₀ := radical_mem_OmG hR hlO hsurj hr'
  have := isCommProd_one (⟨l, hl⟩ : OmG m M₀) ⟨r', hr'Ω⟩
  convert this using 2

theorem om_Rp_isCommProd [Finite K] (M₀ : Matrix κ κ K) (hm : 3 ≤ m) {r : GL (OI m κ) K}
    (hr : r ∈ Rp m M₀) : ∃ h : r ∈ OmG m M₀, IsCommProd 1 (⟨r, h⟩ : OmG m M₀) := by
  obtain ⟨a, hdet, h1, h2⟩ := om_singer (K := K) hm
  obtain ⟨hl, -⟩ := dMat_isCommProd (κ := κ) M₀ hm hdet
  exact om_radical_isCommProd (R := Rp m M₀) (M₀ := M₀) (fun _ hx => hx.1) hl (om_radical_plus M₀ h1 h2) hr

theorem om_Rm_isCommProd [Finite K] (M₀ : Matrix κ κ K) (hm : 3 ≤ m) {r : GL (OI m κ) K}
    (hr : r ∈ Rm m M₀) : ∃ h : r ∈ OmG m M₀, IsCommProd 1 (⟨r, h⟩ : OmG m M₀) := by
  obtain ⟨a, hdet, h1, h2⟩ := om_singer (K := K) hm
  have hdetc : ((glT a : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).det = 1 := by
    show (a : Matrix (Fin m) (Fin m) K)ᵀ.det = 1
    rw [Matrix.det_transpose, hdet]
  obtain ⟨hl, -⟩ := dMat_isCommProd (κ := κ) M₀ hm hdetc
  exact om_radical_isCommProd (R := Rm m M₀) (M₀ := M₀) (fun _ hx => hx.1) hl
    (om_radical_minus M₀ (c := glT a) (by simpa [glT] using h1) (by simpa [glT] using h2)) hr

/-- **Main theorem.** -/
theorem om_isCommProd [Finite K] (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0) (hκ : Nonempty κ)
    (hm : 3 ≤ m) (ω : OmG m M₀) :
    IsCommProd (19 + Nat.card K ^ ((6 + Fintype.card κ) ^ 2)) ω := by
  obtain ⟨ω, hω⟩ := ω
  obtain ⟨u, hu, l, hl, r, hr, u', hu', rfl⟩ := om_bruhat M₀ hnd hκ (OmG_le_OG M₀ hω)
  obtain ⟨huΩ, hu1⟩ := om_Rp_isCommProd M₀ hm hu
  obtain ⟨hrΩ, hr1⟩ := om_Rm_isCommProd M₀ hm hr
  obtain ⟨hu'Ω, hu'1⟩ := om_Rp_isCommProd M₀ hm hu'
  have hlΩ : l ∈ OmG m M₀ := by
    have : l = u⁻¹ * (u * l * r * u') * u'⁻¹ * r⁻¹ := by group
    rw [this]
    exact (OmG m M₀).mul_mem ((OmG m M₀).mul_mem ((OmG m M₀).mul_mem ((OmG m M₀).inv_mem huΩ) hω)
      ((OmG m M₀).inv_mem hu'Ω)) ((OmG m M₀).inv_mem hrΩ)
  have hl1 := om_levi_width M₀ hnd hκ hm hl hlΩ
  have := ((hu1.mul hl1).mul hr1).mul hu'1
  have e : (⟨u * l * r * u', hω⟩ : OmG m M₀) = ⟨u, huΩ⟩ * ⟨l, hlΩ⟩ * ⟨r, hrΩ⟩ * ⟨u', hu'Ω⟩ := rfl
  rw [e]
  have h19 : 1 + (16 + Nat.card K ^ ((6 + Fintype.card κ) ^ 2)) + 1 + 1 =
      19 + Nat.card K ^ ((6 + Fintype.card κ) ^ 2) := by omega
  rwa [h19] at this

end NikolovSegal.Quasisimple.Width.Om

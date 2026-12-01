module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Shape

/-!
# Standard form on the uniform model (node `om_lf_stdunif`)

Every automorphism of `PΩ` is `conj g * omDesc (stdLev 1 1 δ ν H) σ`, given a standard class on a
carrier consisting of block-shaped semilinear similarities.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open NikolovSegal.Quasisimple.LargeField

variable {K : Type} [Field K] [Finite K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}

theorem omDesc_congr (M₀ : Matrix κ κ K) {ℓ₁ ℓ₂ : GL (OI m κ) K} {σ : K ≃+* K} (e : ℓ₁ = ℓ₂)
    (h₁ : OHs M₀ ℓ₁ σ) (h₂ : OHs M₀ ℓ₂ σ) : omDesc M₀ h₁ = omDesc M₀ h₂ := by
  subst e; rfl

theorem omDesc_cmul (M₀ : Matrix κ κ K) {ℓ : GL (OI m κ) K} {σ : K ≃+* K} (h : OHs M₀ ℓ σ)
    (c : OmG m M₀) (h' : OHs M₀ ((c : GL (OI m κ) K) * ℓ) σ) :
    omDesc M₀ h' = MulAut.conj ((c : OmG m M₀ ⧸ OSc m κ K M₀)) * omDesc M₀ h := by
  ext x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAut.mul_apply, omDesc_mk, omDesc_mk, MulAut.conj_apply]
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  congr 1
  apply Subtype.ext
  show omAut ((c : GL (OI m κ) K) * ℓ) σ y = _
  rw [omAut_mul]
  simp [MulAut.mul_apply, MulAut.conj_apply, omRes_val]

theorem obr_tr_injective {A B : Type} [Group A] [Group B] (e : A ≃* B) {α β : MulAut A}
    (h : obr_tr e α = obr_tr e β) : α = β := by
  ext x
  have := congrArg (fun γ : MulAut B => γ (e x)) h
  simpa [obr_tr] using this

theorem o_std_uniform (hm : 3 ≤ m) (M₀ : Matrix κ κ K) (f : OI m κ ≃ Fin d)
    (Qc : QuadraticForm K (Fin d → K))
    (hfQ : ∀ v : Fin d → K, Qc v = Qf M₀ (fun i => v (f i)))
    (E : OmG m M₀ ⧸ OSc m κ K M₀ ≃* matrixProjectiveDerived Qc)
    (hE : ∀ y : OmG m M₀, ∃ z : matrixDerived Qc,
      E (y : OmG m M₀ ⧸ OSc m κ K M₀) = matrixProjectiveProjection Qc z ∧
      (z.val : Matrix (Fin d) (Fin d) K) = Matrix.reindex f f (y.val : Matrix (OI m κ) (OI m κ) K))
    (S : Set (MulAut (matrixProjectiveDerived Qc)))
    (hS : ∀ γ ∈ S, ∃ s : similarityPairs Qc, ShapeOK (oSimMat f s.val) ∧
      γ = matrixProjectiveConjugationHom Qc s)
    (hAF : ∀ β : MulAut (matrixProjectiveDerived Qc), ∃ g, ∃ γ ∈ S, β = MulAut.conj g * γ)
    (α : MulAut (OmG m M₀ ⧸ OSc m κ K M₀)) :
    ∃ g : OmG m M₀ ⧸ OSc m κ K M₀,
      ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL κ K) (h : OHs M₀ (stdLev (m := m) 1 1 δ ν H) σ),
        α = MulAut.conj g * omDesc M₀ h := by
  obtain ⟨g, γ, hγ, hα⟩ := obr_std_transport E S hAF α
  obtain ⟨s, hsh, hs⟩ := hS _ hγ
  have hOHs := oSim_OHs M₀ f Qc hfQ s
  have hγeq : γ = omDesc M₀ hOHs := obr_tr_injective E (hs.trans (oSim_desc M₀ f Qc hfQ E hE s).symm)
  obtain ⟨a, b, H, hℓ⟩ := levGL_of_shape hsh
  obtain ⟨μ, hμ⟩ := s.property
  have hab : ∀ j, b j = μ * (a j)⁻¹ := by
    intro j
    have h1 := levGL_ab M₀ a b H s.val.right μ (fun w => by
      have := oSim_form M₀ f Qc hfQ s.val μ hμ w
      rwa [hℓ] at this) j
    apply Units.ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    have : (a j : K) ≠ 0 := Units.ne_zero _
    field_simp
    linear_combination h1
  obtain ⟨a'', δ, hdec⟩ := levGL_decomp (by omega) a b H μ hab
  have hc : dSL m κ K a'' ∈ OmG m M₀ := dSL_mem_OmG M₀ hm a''
  have hstd : OHs M₀ (stdLev (m := m) 1 1 δ μ H) s.val.right := by
    have h0 : stdLev (m := m) 1 1 δ μ H = ((dSL m κ K a'')⁻¹) * oSimMat f s.val := by
      rw [hℓ, hdec]; group
    rw [h0]
    exact hOHs.cmul (inv_mem (OmG_le_OG M₀ hc))
  refine ⟨g * ((⟨dSL m κ K a'', hc⟩ : OmG m M₀) : OmG m M₀ ⧸ OSc m κ K M₀), s.val.right, δ, μ, H,
    hstd, ?_⟩
  have hh' : OHs M₀ (((⟨dSL m κ K a'', hc⟩ : OmG m M₀) : GL (OI m κ) K) *
      stdLev (m := m) 1 1 δ μ H) s.val.right := by
    show OHs M₀ (dSL m κ K a'' * stdLev (m := m) 1 1 δ μ H) _
    rw [← hdec, ← hℓ]; exact hOHs
  rw [hα, hγeq, map_mul, mul_assoc, ← omDesc_cmul M₀ hstd ⟨dSL m κ K a'', hc⟩ hh']
  congr 1
  exact omDesc_congr M₀ (by show oSimMat f s.val = dSL m κ K a'' * _; rw [← hdec, ← hℓ]) _ _

end NikolovSegal.Quasisimple.LargeField.O

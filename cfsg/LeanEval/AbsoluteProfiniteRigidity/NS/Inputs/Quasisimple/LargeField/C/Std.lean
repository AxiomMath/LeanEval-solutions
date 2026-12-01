module

public import CFSG.LieType.Universal.Symplectic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Basic

/-!
# Node `lf-C1`: standard form of automorphisms of `PSp_{2n}(K)` and `Sp_{2n}(K)`, `n ≥ 3`
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag

variable {n : ℕ} {K : Type} [Field K]

theorem sp_conjAut_eq (A : gsp n K) (g : StatedSp n K)
    (hg : (g : GL (Fin n ⊕ Fin n) K) = (A : GL (Fin n ⊕ Fin n) K)) :
    conjAut n K A = MulAut.conj (proj n K g) := by
  ext x
  obtain ⟨h, rfl⟩ := proj_surjective x
  rw [conjAut_proj, MulAut.conj_apply, ← map_mul, ← map_inv, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [coe_conjSp]
  simp [hg]

/-- Standard form of automorphisms of `PSp_{2n}(K)`, given the corpus description. -/
theorem sp_psp_std_form_of [NeZero n]
    (hform : ∀ α : MulAut (StatedProj (StatedSp n K)), ∃ (A : gsp n K) (σ : K ≃+* K),
      α = conjAut n K A * fieldAut n K σ) (β : MulAut (StatedProj (StatedSp n K))) :
    ∃ (g : StatedProj (StatedSp n K)) (μ : Kˣ) (σ : K ≃+* K),
      β = MulAut.conj g * (conjAut n K (dMu n K μ) * fieldAut n K σ) := by
  obtain ⟨A, σ, hA⟩ := hform β
  set μ := multiplier n K A with hμ
  let s : gsp n K := A * (dMu n K μ)⁻¹
  have hs : s ∈ (multiplier n K).ker := by
    simp [MonoidHom.mem_ker, s, dMu_multiplier, hμ]
  rw [ker_multiplier, Subgroup.mem_subgroupOf] at hs
  let g : StatedSp n K := ⟨(s : GL (Fin n ⊕ Fin n) K), hs⟩
  refine ⟨proj n K g, μ, σ, ?_⟩
  have h1 : conjAut n K A = MulAut.conj (proj n K g) * conjAut n K (dMu n K μ) := by
    have : A = s * dMu n K μ := by simp [s]
    conv_lhs => rw [this, map_mul]
    rw [sp_conjAut_eq s g rfl]
  rw [hA, h1]
  simp only [mul_assoc]

/-- Every automorphism of `PSp_{2n}(K)` is `conj g * conjAut (dMu μ) * fieldAut σ`. -/
theorem sp_psp_std_form (hn : 3 ≤ n) [Finite K] (β : MulAut (StatedProj (StatedSp n K))) :
    ∃ (g : StatedProj (StatedSp n K)) (μ : Kˣ) (σ : K ≃+* K),
      β = MulAut.conj g * (conjAut n K (dMu n K μ) * fieldAut n K σ) := by
  haveI : NeZero n := ⟨by omega⟩
  exact sp_psp_std_form_of (automorphism_generation (K := K) hn).2 β

theorem sp_center_eq (n : ℕ) (K : Type) [Field K] :
    Subgroup.center (StatedSp n K) = spScalars n K :=
  CFSG.LieType.Universal.Symplectic.center_eq n K

/-- An automorphism of `Sp` induces one of `PSp`. -/
@[expose] noncomputable def spDescent (n : ℕ) (K : Type) [Field K] :
    MulAut (StatedSp n K) →* MulAut (StatedProj (StatedSp n K)) :=
  quotientAutHom (MonoidHom.id (MulAut (StatedSp n K))) (spScalars n K) (fun α z hz => by
    rw [← sp_center_eq] at hz ⊢
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro g
    have h1 := congrArg α (hz (α.symm g))
    simpa [map_mul] using h1)

theorem spDescent_proj (α : MulAut (StatedSp n K)) (g : StatedSp n K) :
    spDescent n K α (proj n K g) = proj n K (α g) := rfl

theorem spDescent_conj (g : StatedSp n K) :
    spDescent n K (MulAut.conj g) = MulAut.conj (proj n K g) := by
  ext x
  obtain ⟨h, rfl⟩ := proj_surjective x
  rw [spDescent_proj]
  simp [MulAut.conj_apply, map_mul, map_inv]

theorem spDescent_spStd (μ : Kˣ) (σ : K ≃+* K) :
    spDescent n K (spStd n K μ σ) = conjAut n K (dMu n K μ) * fieldAut n K σ := by
  ext x
  obtain ⟨h, rfl⟩ := proj_surjective x
  rfl

/-- `Sp` is perfect, so an automorphism inducing the identity on `PSp` is trivial. -/
theorem sp_aut_trivial_of_descent (hn : 1 ≤ n) (hK : 4 ≤ Nat.card K) [Finite K]
    (β : MulAut (StatedSp n K)) (h : spDescent n K β = 1) : β = 1 := by
  have hz : ∀ x : StatedSp n K, x⁻¹ * β x ∈ Subgroup.center (StatedSp n K) := by
    intro x
    have h1 : proj n K (β x) = proj n K x := by
      have := spDescent_proj β x
      rw [h] at this
      exact this.symm
    have h2 : proj n K (x⁻¹ * β x) = 1 := by
      rw [map_mul, map_inv, h1, inv_mul_cancel]
    rw [sp_center_eq]
    exact (QuotientGroup.eq_one_iff _).mp h2
  let φ : StatedSp n K →* Subgroup.center (StatedSp n K) :=
    MonoidHom.mk' (fun x => ⟨x⁻¹ * β x, hz x⟩) (fun x y => by
      apply Subtype.ext
      have hc := Subgroup.mem_center_iff.mp (hz x) y⁻¹
      show (x * y)⁻¹ * β (x * y) = (x⁻¹ * β x) * (y⁻¹ * β y)
      rw [map_mul, _root_.mul_inv_rev]
      calc y⁻¹ * x⁻¹ * (β x * β y) = y⁻¹ * (x⁻¹ * β x) * β y := by group
        _ = (y⁻¹ * (x⁻¹ * β x)) * β y := rfl
        _ = ((x⁻¹ * β x) * y⁻¹) * β y := by rw [hc]
        _ = (x⁻¹ * β x) * (y⁻¹ * β y) := by group)
  have hperf : Group.IsPerfect (StatedSp n K) :=
    (CFSG.LieType.Universal.Symplectic.isQuasisimple n K hn (Or.inl (Or.inr hK))).1
  have htop : commutator (StatedSp n K) = ⊤ := hperf.commutator_eq_top
  have hker : ∀ x : StatedSp n K, φ x = 1 := by
    intro x
    have : x ∈ φ.ker := Abelianization.commutator_subset_ker φ (by rw [htop]; trivial)
    exact this
  apply MulEquiv.ext
  intro x
  have h1 := congrArg Subtype.val (hker x)
  have h2 : x⁻¹ * β x = 1 := h1
  show β x = x
  have := mul_eq_one_iff_eq_inv.mp h2
  exact (inv_injective this).symm

/-- Every automorphism of `Sp_{2n}(K)` is `conj g * spStd μ σ`, given the `PSp` form. -/
theorem sp_std_form_of [NeZero n] [Finite K] (hK : 4 ≤ Nat.card K)
    (hform : ∀ α : MulAut (StatedProj (StatedSp n K)), ∃ (A : gsp n K) (σ : K ≃+* K),
      α = conjAut n K A * fieldAut n K σ) (β : MulAut (StatedSp n K)) :
    ∃ (g : StatedSp n K) (μ : Kˣ) (σ : K ≃+* K), β = MulAut.conj g * spStd n K μ σ := by
  obtain ⟨g, μ, σ, h⟩ := sp_psp_std_form_of hform (spDescent n K β)
  obtain ⟨g, rfl⟩ := proj_surjective g
  refine ⟨g, μ, σ, ?_⟩
  have hd : spDescent n K (MulAut.conj g * spStd n K μ σ) = spDescent n K β := by
    rw [map_mul, spDescent_conj, spDescent_spStd, ← h]
  have h1 : spDescent n K ((MulAut.conj g * spStd n K μ σ)⁻¹ * β) = 1 := by
    rw [map_mul, map_inv, hd, inv_mul_cancel]
  have := sp_aut_trivial_of_descent (n := n) (NeZero.one_le) hK _ h1
  exact (inv_mul_eq_one.mp this).symm

/-- Every automorphism of `Sp_{2n}(K)` is `conj g * spStd μ σ`. -/
theorem sp_std_form (hn : 3 ≤ n) [Finite K] (hK : 4 ≤ Nat.card K) (β : MulAut (StatedSp n K)) :
    ∃ (g : StatedSp n K) (μ : Kˣ) (σ : K ≃+* K), β = MulAut.conj g * spStd n K μ σ := by
  haveI : NeZero n := ⟨by omega⟩
  exact sp_std_form_of hK (automorphism_generation (K := K) hn).2 β

end NikolovSegal.Quasisimple.LargeField.C

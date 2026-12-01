module
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactOrthonormalFinite
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An orthonormal family contained in an actual compact set has a finite index type. -/
theorem finite (v : ι → H) (hv : Orthonormal ℂ v) {K : Set H} (hK : IsCompact K)
    (hmem : ∀ i, v i∈K) : Finite ι := by
  classical
  obtain ⟨t,htK,ht,hcover⟩ := hK.finite_cover_balls (by norm_num : (0:ℝ)<1/2)
  have hchoice : ∀ i, ∃ y : t, dist (v i) y.val<1/2 := by
    intro i
    obtain ⟨y,hy,hiy⟩ := Set.mem_iUnion₂.mp (hcover (hmem i))
    exact ⟨⟨y,hy⟩,hiy⟩
  choose f hf using hchoice
  let := ht.fintype
  apply Finite.of_injective f
  intro i j hij
  by_contra hne
  have hd : dist (v i) (v j)<1 := by
    have h := dist_triangle (v i) (f i).val (v j)
    have h1 := hf i
    have h2 := hf j
    rw [← hij] at h2
    rw [dist_comm (v j)] at h2
    linarith
  have hs : ‖v i-v j‖^2=2 := by
    rw [norm_sub_sq (𝕜 := ℂ),hv.norm_eq_one,hv.norm_eq_one,hv.inner_eq_zero hne]
    norm_num
  rw [dist_eq_norm] at hd
  have hn := norm_nonneg (v i-v j)
  nlinarith

end DirichletWeylBound.CompactOrthonormalFinite

module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CanonicalMeromorphicPrincipalPart

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CanonicalSimplePole
open Complex Filter Set Topology CanonicalMeromorphicPrincipalPart

/-- The canonical coefficient of (z-s)^(-1), with zero at a removable point. -/
def residueCoefficient {f : ℂ → ℂ} {s : ℂ} (hf : MeromorphicAt f s) : ℂ :=
  if hp : 0 < meromorphicPolarOrderAt f s then meromorphicPolarCoeffAt hf ⟨0,hp⟩ else 0

lemma poleOrder_le_one_of_quotient {f g : ℂ → ℂ} {s : ℂ} (hf : MeromorphicAt f s)
    (hg : AnalyticAt ℂ g s) (he : f =ᶠ[𝓝[≠] s] fun z=>g z/(z-s)) :
    meromorphicPolarOrderAt f s ≤ 1 := by
  have heq : (fun z : ℂ=>(z-s)*f z)=ᶠ[𝓝[≠] s] g := by
    filter_upwards [he,self_mem_nhdsWithin] with z hz hzs
    rw [hz]
    field_simp [sub_ne_zero.mpr hzs]
  have hm : MeromorphicAt (fun z : ℂ=>z-s) s :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have ho := hg.meromorphicOrderAt_nonneg
  rw [←meromorphicOrderAt_congr heq] at ho
  change 0 ≤ meromorphicOrderAt ((fun z : ℂ=>z-s)*f) s at ho
  rw [meromorphicOrderAt_mul hm hf,meromorphicOrderAt_id_sub_const] at ho
  apply meromorphicPolarOrderAt_le_one_iff.mpr
  rcases eq_or_ne (meromorphicOrderAt f s) ⊤ with ht | ht
  · simp [ht]
  · obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp ht
    rw [←hn] at ho ⊢
    norm_cast at ho ⊢
    omega

lemma tendsto_mul_residue {f : ℂ → ℂ} {s : ℂ} (hf : MeromorphicAt f s)
    (hp : meromorphicPolarOrderAt f s ≤ 1) :
    Tendsto (fun z : ℂ=>(z-s)*f z) (𝓝[≠] s) (𝓝 (residueCoefficient hf)) := by
  have hlin : Tendsto (fun z : ℂ=>z-s) (𝓝[≠] s) (𝓝 (0:ℂ)) := by
    simpa using ((continuous_sub_right s).tendsto s).mono_left nhdsWithin_le_nhds
  have hA : Tendsto (meromorphicAnalyticPartAt hf) (𝓝[≠] s)
      (𝓝 (meromorphicAnalyticPartAt hf s)) :=
    (meromorphicAnalyticPartAt_analyticAt hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimit : Tendsto (fun z : ℂ=>(z-s)*meromorphicAnalyticPartAt hf z+residueCoefficient hf)
      (𝓝[≠] s) (𝓝 (residueCoefficient hf)) := by
    simpa using (hlin.mul hA).add_const (residueCoefficient hf)
  apply hlimit.congr'
  filter_upwards [eventuallyEq_meromorphicAnalyticPartAt_add_meromorphicPolarPartAt hf,
    self_mem_nhdsWithin] with z hz hzs
  have hne : z-s ≠ 0 := sub_ne_zero.mpr hzs
  rw [hz,mul_add]
  by_cases hp0 : 0 < meromorphicPolarOrderAt f s
  · have hu (k : Fin (meromorphicPolarOrderAt f s)) : k=⟨0,hp0⟩ := by
      apply Fin.ext
      have hk := k.isLt
      omega
    have hsum : meromorphicPolarPartAt hf z=meromorphicPolarCoeffAt hf ⟨0,hp0⟩/(z-s) := by
      unfold meromorphicPolarPartAt
      rw [Finset.sum_eq_single ⟨0,hp0⟩]
      · simp
      · intro k hk hkn
        exact (hkn (hu k)).elim
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hsum,residueCoefficient,dite_eq_left hp0]
    field_simp
  · have hsum : meromorphicPolarPartAt hf z=0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkb := k.isLt
      omega
    simp [hsum,residueCoefficient,hp0]

/-- Canonical residue agrees with the actual analytic regularization at a possible simple pole. -/
lemma residue_eq_of_quotient {f g : ℂ → ℂ} {s : ℂ} (hf : MeromorphicAt f s)
    (hg : AnalyticAt ℂ g s) (he : f =ᶠ[𝓝[≠] s] fun z=>g z/(z-s)) :
    residueCoefficient hf=g s := by
  have hlim : Tendsto (fun z : ℂ=>(z-s)*f z) (𝓝[≠] s) (𝓝 (g s)) := by
    apply (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [he,self_mem_nhdsWithin] with z hz hzs
    rw [hz]
    field_simp [sub_ne_zero.mpr hzs]
  exact tendsto_nhds_unique (tendsto_mul_residue hf (poleOrder_le_one_of_quotient hf hg he)) hlim

end DirichletWeylBound.CanonicalSimplePole

module
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PeriodicStripAE
open MeasureTheory

@[expose] def strip (n : ℤ) : Set (ℝ × ℝ) := Set.Ico (n:ℝ) ((n:ℝ)+1) ×ˢ Set.Ioi (0:ℝ)
@[expose] def shift (n : ℤ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1-(n:ℝ),p.2)

theorem measurable_strip (n : ℤ) : MeasurableSet (strip n) := measurableSet_Ico.prod measurableSet_Ioi

theorem preimage_strip (n : ℤ) : shift n ⁻¹' (Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi (0:ℝ)) = strip n := by
  ext p
  simp only [Set.mem_preimage,shift,strip,Set.mem_prod,Set.mem_Ico,Set.mem_Ioi]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc⟩
    exact ⟨⟨by linarith,by linarith⟩,hc⟩
  · rintro ⟨⟨ha,hb⟩,hc⟩
    exact ⟨⟨by linarith,by linarith⟩,hc⟩

theorem measurePreserving_shift (n : ℤ) : MeasurePreserving (shift n) volume volume := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-(n:ℝ))).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  unfold shift
  simpa only [← Measure.volume_eq_prod,Prod.map_def,sub_eq_add_neg,id_eq] using h

theorem iUnion_strip : (⋃ n : ℤ, strip n) = {p : ℝ × ℝ | 0 < p.2} := by
  ext p
  simp only [Set.mem_iUnion,strip,Set.mem_prod,Set.mem_Ico,Set.mem_Ioi,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n,hn,hp⟩
    exact hp
  · intro hp
    exact ⟨⌊p.1⌋,⟨Int.floor_le _,Int.lt_floor_add_one _⟩,hp⟩

/-- A.e. equality on a unit strip extends to the whole positive half-plane by actual period one. -/
theorem ae_eq {F G : ℝ × ℝ → ℂ}
    (hF : ∀ y : ℝ, 0 < y → Function.Periodic (fun x => F (x,y)) 1)
    (hG : ∀ y : ℝ, 0 < y → Function.Periodic (fun x => G (x,y)) 1)
    (h : F =ᵐ[volume.restrict (Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi (0:ℝ))] G) :
    F =ᵐ[volume.restrict {p : ℝ × ℝ | 0 < p.2}] G := by
  unfold Filter.EventuallyEq
  rw [← iUnion_strip,ae_restrict_iUnion_iff]
  intro n
  have ht := ((measurePreserving_shift n).restrict_preimage (measurableSet_Ico.prod measurableSet_Ioi)).quasiMeasurePreserving.ae h
  rw [preimage_strip] at ht
  filter_upwards [ht,ae_restrict_mem (measurable_strip n)] with p hp hpI
  have hf := (hF p.2 hpI.2).sub_int_mul_eq (x := p.1) n
  have hg := (hG p.2 hpI.2).sub_int_mul_eq (x := p.1) n
  simp only [mul_one] at hf hg
  simpa only [shift,hf,hg] using hp

end DirichletWeylBound.PeriodicStripAE

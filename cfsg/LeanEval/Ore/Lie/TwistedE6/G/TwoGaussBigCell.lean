module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoGaussLongest

/-!
# Field-free big cell (generic): every element has a conjugate in `U⁻ · T · U⁺`

`g ∈ R(w) ⊆ R(w₀)R(w₀)`; a unipotent translate of `n_w` lies in `U⁻ T B`.
-/

public section

namespace CFSG.LeanEval.Ore.TwoGauss

open CFSG.LieType.Universal CFSG.LieType.CurtisTits CFSG.LieType.RootSystem CFSG.LieType.Steinberg
open scoped Pointwise

variable {K : Type*} [Group K]

section BigCell

variable {D : UniversalRootDatum K} {n : Fin D.rank → K} {H : Fin D.rank → Subgroup K}

set_option hygiene false in
local notation "W" => (coxeterMatrix D.isFiniteType).Group
set_option hygiene false in
local notation "cs" => (coxeterMatrix D.isFiniteType).toCoxeterSystem
set_option hygiene false in
local notation "ρ" => weylAction D.isFiniteType

variable (hct : IsCTGroupDatum cs ρ D.roots D.rootGroup n H) (hext : SteinbergExtras D n H)
include hct hext

theorem torus_le_normalizer_neg :
    (⨆ i, H i) ≤ Subgroup.normalizer (negUnipotent D : Set K) :=
  iSup_le fun _ => le_normalizer_iSup fun _ => le_normalizer_iSup fun hγ =>
    fun _ hh => mem_normalizer_rootGroup hct hh hγ.1

theorem borel_eq_pos_torus {b : K} (hb : b ∈ borel D H) :
    ∃ u ∈ posUnipotent D, ∃ t ∈ ⨆ i, H i, b = u * t := by
  rw [← SetLike.mem_coe, coe_borel hct, Set.mem_mul] at hb
  obtain ⟨t, ht, v, hv, rfl⟩ := hb
  refine ⟨t * v * t⁻¹, ?_, t, ht, by group⟩
  exact (Subgroup.mem_normalizer_iff.1 (iSup_le_borel.trans
    (borel_le_normalizer_posUnipotent hct) ht) v).1 hv

theorem borel_eq_torus_pos {b : K} (hb : b ∈ borel D H) :
    ∃ t ∈ ⨆ i, H i, ∃ u ∈ posUnipotent D, b = t * u := by
  rw [← SetLike.mem_coe, coe_borel hct, Set.mem_mul] at hb
  obtain ⟨t, ht, v, hv, rfl⟩ := hb
  exact ⟨t, ht, v, hv, rfl⟩

variable (w0 : W) (hmax : ∀ u, (cs).length u ≤ (cs).length w0) (hsq : w0 * w0 = 1)
  (hlen : ∀ w, (cs).length w + (cs).length (w * w0) = (cs).length w0)
  (hrev : ∀ γ ∈ D.roots, 0 < ht γ → ht (ρ w0 γ) < 0)
include hmax hsq hlen hrev

theorem exists_unip_mul_nrep (w : W) :
    ∃ u ∈ posUnipotent D, ∃ V ∈ negUnipotent D, ∃ t ∈ ⨆ i, H i, ∃ bb ∈ borel D H,
      u * nrep hct w = V * t * bb := by
  obtain ⟨r1, hr1, r2, hr2, hr⟩ := Set.mem_mul.1
    (cell_sub_w0_mul_w0 hct hext w0 hmax hsq hlen w (nrep_mem_bruhatCell hct w))
  obtain ⟨b1, hb1, b1', hb1', rfl⟩ := hr1
  obtain ⟨b2, hb2, b2', hb2', rfl⟩ := hr2
  obtain ⟨t2, ht2, u2, hu2, he2⟩ := borel_eq_torus_pos hct hext (mul_mem hb1' hb2)
  obtain ⟨u1, hu1, t1, ht1, he1⟩ := borel_eq_pos_torus hct hext hb1
  have hn0 : nrep hct w0 ∈ weylN n H := nrep_mem_weylN hct w0
  have ht' : nrep hct w0 * t2 * (nrep hct w0)⁻¹ ∈ ⨆ i, H i :=
    conj_mem_iSup_of_mem_weylN hct hn0 ht2
  have hu2' : u2 ∈ inversionUnipotent D w0 :=
    (iSup₂_le fun γ hγ => rootGroup_le_inversionUnipotent hγ.1
      hγ.2 (hrev γ hγ.1 hγ.2) : posUnipotent D ≤ inversionUnipotent D w0) hu2
  have hv := nrep_conj_mem_negUnipotent hct hu2'
  have hk : nrep hct w0 * nrep hct w0 ∈ ⨆ i, H i := by
    refine mem_iSup_of_actsAs_one hct hext (mul_mem hn0 hn0) ?_
    have := (actsAs_nrep hct w0).mul (actsAs_nrep hct w0)
    rwa [hsq] at this
  set T := t1 * (nrep hct w0 * t2 * (nrep hct w0)⁻¹) with hT
  have hTm : T ∈ ⨆ i, H i := mul_mem ht1 ht'
  refine ⟨u1⁻¹, inv_mem hu1, T * (nrep hct w0 * u2 * (nrep hct w0)⁻¹) * T⁻¹,
    (Subgroup.mem_normalizer_iff.1 (torus_le_normalizer_neg hct hext hTm) _).1 hv, T, hTm,
    (nrep hct w0 * nrep hct w0) * b2',
    mul_mem (iSup_le_borel hk) hb2', ?_⟩
  have e : b1' * b2 = t2 * u2 := he2
  calc u1⁻¹ * nrep hct w = u1⁻¹ * (b1 * nrep hct w0 * (b1' * b2) * nrep hct w0 * b2') := by
        rw [← hr]; group
    _ = _ := by rw [he1, e, hT]; group


/-- **Field-free big cell.** Every element has a conjugate `V * t * u`, `V ∈ U⁻`, `t ∈ T`, `u ∈ U⁺`. -/
theorem exists_conj_neg_torus_pos (g : K) :
    ∃ kk : K, ∃ V ∈ negUnipotent D, ∃ t ∈ ⨆ i, H i, ∃ u ∈ posUnipotent D,
      kk * g * kk⁻¹ = V * t * u := by
  obtain ⟨w, b, hb, b', hb', rfl⟩ := exists_mem_bruhatCell hct hext g
  obtain ⟨u, hu, V, hV, t, ht, bb, hbb, he⟩ := exists_unip_mul_nrep hct hext w0 hmax hsq hlen hrev w
  obtain ⟨t'', ht'', u'', hu'', he''⟩ := borel_eq_torus_pos hct hext
    (mul_mem (mul_mem hbb hb') (mul_mem hb (inv_mem (posUnipotent_le_borel hu))))
  refine ⟨u * b⁻¹, V, hV, t * t'', mul_mem ht ht'', u'', hu'', ?_⟩
  calc u * b⁻¹ * (b * nrep hct w * b') * (u * b⁻¹)⁻¹ = (u * nrep hct w) * (b' * b * u⁻¹) := by
        group
    _ = V * t * (bb * (b' * b * u⁻¹)) := by rw [he]; group
    _ = V * t * (t'' * u'') := by rw [← he'']; group
    _ = _ := by group

end BigCell

end CFSG.LeanEval.Ore.TwoGauss

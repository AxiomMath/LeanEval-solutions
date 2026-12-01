module

public import CFSG.LieType.Steinberg.Bruhat

/-!
# Hecke bookkeeping for Bruhat cells of a generic Curtis–Tits group datum

`R(s)R(w) = R(sw)` (length up), `R(sw) ∪ R(w) ⊇ R(s)R(w)` (length down), generic over a
`UniversalRootDatum` with `SteinbergExtras` (field-free).
-/

public section

namespace CFSG.LeanEval.Ore.TwoGauss

open CFSG.LieType.Universal CFSG.LieType.CurtisTits CFSG.LieType.RootSystem CFSG.LieType.Steinberg
open scoped Pointwise

variable {K : Type*} [Group K]

section Hecke

variable {D : UniversalRootDatum K} {n : Fin D.rank → K} {H : Fin D.rank → Subgroup K}

set_option hygiene false in
local notation "W" => (coxeterMatrix D.isFiniteType).Group
set_option hygiene false in
local notation "cs" => (coxeterMatrix D.isFiniteType).toCoxeterSystem
set_option hygiene false in
local notation "ρ" => weylAction D.isFiniteType
set_option hygiene false in
local notation "Φ" => RootSystem.ofCartan D.isFiniteType D.divisible

variable (hct : IsCTGroupDatum cs ρ D.roots D.rootGroup n H) (hext : SteinbergExtras D n H)
include hct hext

theorem n_mul_nrep_up {w : W} {i : Fin D.rank} (hw : ¬ (cs).IsLeftDescent w i) {b : K}
    (hb : b ∈ borel D H) : n i * b * nrep hct w ∈ bruhatCell hct ((cs).simple i * w) := by
  obtain ⟨b', hb', x, hx, he⟩ := exists_n_mul_mul_nrep hct hext hw hb
  exact ⟨b', hb', x, rootGroup_le_borel (weylAction_mem_roots _ _ ((Φ).single_mem i))
    (ht_weylAction_inv_single_pos hw) hx, he⟩

theorem cell_mul_cell_up {w : W} {i : Fin D.rank} (hw : ¬ (cs).IsLeftDescent w i) :
    bruhatCell hct ((cs).simple i * w) = bruhatCell hct ((cs).simple i) * bruhatCell hct w := by
  ext y
  constructor
  · rintro ⟨b1, hb1, b2, hb2, rfl⟩
    refine Set.mem_mul.2 ⟨b1 * nrep hct ((cs).simple i), ⟨b1, hb1, 1, one_mem _, by group⟩,
      nrep hct w * b2, ⟨1, one_mem _, b2, hb2, by group⟩, ?_⟩
    rw [nrep_simple_mul hct hw, nrep_simple]
    group
  · intro hy
    obtain ⟨a, ⟨b1, hb1, b2, hb2, rfl⟩, c, ⟨b3, hb3, b4, hb4, rfl⟩, rfl⟩ := Set.mem_mul.1 hy
    rw [nrep_simple]
    have := n_mul_nrep_up hct hext hw (mul_mem hb2 hb3)
    obtain ⟨c1, hc1, c2, hc2, he⟩ := this
    refine ⟨b1 * c1, mul_mem hb1 hc1, c2 * b4, mul_mem hc2 hb4, ?_⟩
    calc b1 * n i * b2 * (b3 * nrep hct w * b4) = b1 * (n i * (b2 * b3) * nrep hct w) * b4 := by
          group
      _ = _ := by rw [he]; group

theorem exists_not_mem_conj (i : Fin D.rank) :
    ∃ c ∈ borel D H, n i * c * n i ∈ bruhatCell hct ((cs).simple i) := by
  by_contra hcon
  push Not at hcon
  apply not_map_conj_n_borel_le hct hext i
  rintro _ ⟨c, hc, rfl⟩
  have h := n_mul_mul_nrep_mem hct hext ((cs).simple i) i hc
  rw [nrep_simple, (cs).simple_mul_simple_self] at h
  rcases h with h | h
  · exact absurd h (hcon c hc)
  · rw [bruhatCell_one] at h
    have hsq : (n i ^ 2) ∈ borel D H := iSup_le_borel (sq_n_mem_iSup hct i)
    have e : (MulAut.conj (n i)).toMonoidHom c = n i * c * n i * (n i ^ 2)⁻¹ := by
      simp [MulAut.conj_apply]; group
    rw [e]
    exact mul_mem h (inv_mem hsq)

theorem cell_sub_cell_mul_self {v : W} {i : Fin D.rank}
    (h : (cs).length ((cs).simple i * v) + 1 = (cs).length v) :
    bruhatCell hct v ⊆ bruhatCell hct ((cs).simple i) * bruhatCell hct v := by
  have hv : (cs).IsLeftDescent v i := by
    rw [(cs).isLeftDescent_iff]; omega
  have hv' : ¬ (cs).IsLeftDescent ((cs).simple i * v) i :=
    (cs).isLeftDescent_iff_not_isLeftDescent_mul.mp hv
  have hnv : nrep hct v = n i * nrep hct ((cs).simple i * v) := by
    rw [← nrep_simple_mul hct hv', (cs).simple_mul_simple_cancel_left]
  obtain ⟨c, hc, hz⟩ := exists_not_mem_conj hct hext i
  have hsq : (n i ^ 2) ∈ borel D H := iSup_le_borel (sq_n_mem_iSup hct i)
  have hinv : (n i)⁻¹ = n i * (n i ^ 2)⁻¹ := by group
  rintro _ ⟨b1, hb1, b2, hb2, rfl⟩
  have hw := n_mul_nrep_up hct hext hv' (b := (n i ^ 2)⁻¹ * c⁻¹) (mul_mem (inv_mem hsq) (inv_mem hc))
  rw [(cs).simple_mul_simple_cancel_left] at hw
  refine Set.mem_mul.2 ⟨b1 * (n i * c * n i), mul_mem_bruhatCell hct hb1 hz,
    (n i * ((n i ^ 2)⁻¹ * c⁻¹) * nrep hct ((cs).simple i * v)) * b2,
    mul_mem_bruhatCell_right hct hw hb2, ?_⟩
  rw [hnv]
  group

theorem cell_sub_mul_of_down {v : W} {i : Fin D.rank}
    (h : (cs).length ((cs).simple i * v) + 1 = (cs).length v) :
    bruhatCell hct ((cs).simple i * v) ⊆ bruhatCell hct ((cs).simple i) * bruhatCell hct v := by
  have hv : (cs).IsLeftDescent v i := by
    rw [(cs).isLeftDescent_iff]; omega
  have hv' : ¬ (cs).IsLeftDescent ((cs).simple i * v) i :=
    (cs).isLeftDescent_iff_not_isLeftDescent_mul.mp hv
  have hnv : nrep hct v = n i * nrep hct ((cs).simple i * v) := by
    rw [← nrep_simple_mul hct hv', (cs).simple_mul_simple_cancel_left]
  have hsq : (n i ^ 2) ∈ borel D H := iSup_le_borel (sq_n_mem_iSup hct i)
  rintro _ ⟨b1, hb1, b2, hb2, rfl⟩
  refine Set.mem_mul.2 ⟨b1 * nrep hct ((cs).simple i), ⟨b1, hb1, 1, one_mem _, by group⟩,
    ((n i ^ 2)⁻¹ * nrep hct v) * b2, mul_mem_bruhatCell_right hct
      (mul_mem_bruhatCell hct (inv_mem hsq) (nrep_mem_bruhatCell hct v)) hb2, ?_⟩
  rw [nrep_simple, hnv]
  group

end Hecke

end CFSG.LeanEval.Ore.TwoGauss

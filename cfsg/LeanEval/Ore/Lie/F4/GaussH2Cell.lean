module

public import LeanEval.Ore.Lie.F4.GaussH2Defs

/-!
# H2′: from a good cell element to the big-cell form
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

theorem goodAt_to_bigCell {h : ModGL τ K} (hg : GoodAt h Finset.univ) :
    ∃ (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ), SimpleNe cp ∧
      bigCellMat cm a cp = natMat τ K (h : Module.End K (RootModule τ K)) := by
  obtain ⟨V, T, U, hV, hT, hU, rfl, hC⟩ := hg
  have hbij := (positive_root_collection τ K).2 (posRootEnum τ) (posRootEnum_injective τ)
    (range_posRootEnum τ)
  have hV' : nLong K * V * (nLong K)⁻¹ ∈ posUnipotent τ K := by
    have h := (canonical_weyl_root_transport τ K).1 (longest τ) {α | IsRoot τ α ∧ height α < 0}
      fun α hα => hα.1
    rw [image_longest_negRoots] at h
    have hmem : (MulAut.conj (nLong K)).toMonoidHom V ∈
        (rootSpan τ K {α | IsRoot τ α ∧ height α < 0}).map
          (MulAut.conj (nLong K)).toMonoidHom := Subgroup.mem_map_of_mem _ hV
    rw [h] at hmem
    exact hmem
  obtain ⟨cm, -, hcm⟩ := hbij.2.2 hV'
  obtain ⟨cp, -, hcp⟩ := hbij.2.2 hU
  obtain ⟨a, ha⟩ := exists_rootDiagUnit_eq_of_mem_torusGroup hT
  have e1 : uProd K cm = nLong K * V * (nLong K)⁻¹ := hcm
  have e2 : uProd K cp = U := hcp
  refine ⟨cm, cp, a, ?_, ?_⟩
  · intro j ⟨k, hjk⟩
    obtain ⟨b, hb, hCk⟩ := hC k (Finset.mem_univ _)
    obtain ⟨b', hb', -, -⟩ := prod_coord k j hjk cp (List.finRange (nPos τ)) (List.nodup_finRange _)
    have hmem : j ∈ List.finRange (nPos τ) := List.mem_finRange _
    have h1 : Coord τ K k (uProd K cp) (cp j) := by
      rw [uProd, List.ofFn_eq_map]
      obtain ⟨b'', hb'', hb1, -⟩ := prod_coord k j hjk cp (List.finRange (nPos τ))
        (List.nodup_finRange _)
      rwa [hb1 hmem] at hb''
    rw [e2] at h1
    have := hCk.E.symm.trans h1.E
    rw [← this]; exact hb
  · rw [bigCellMat_eq_natMat, ha, e1, e2]
    congr 2
    group

end CFSG.LeanEval.Ore.Chev

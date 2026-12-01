module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Chain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Fpp
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # GENS: transport of the hypotheses to a quotient `G ⧸ N` and lifting generation back -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u v

section

variable {G : Type u} [Group G] {Q : Type v} [Group Q]

theorem map_closure_range {ι : Type*} (f : G →* Q) (z : ι → G) :
    (Subgroup.closure (Set.range z)).map f = Subgroup.closure (Set.range (f ∘ z)) := by
  rw [MonoidHom.map_closure, ← Set.range_comp]

theorem comp_conjFam {r k : ℕ} (f : G →* Q) (y : Fin r → G) (x : Fin r → Fin k → G) :
    f ∘ conjFam y x = conjFam (f ∘ y) (fun i j => f (x i j)) := by
  funext p; simp [conjFam]

theorem map_sup_eq_top_of_surjective {f : G →* Q} (hf : Function.Surjective f) {A B : Subgroup G}
    (h : A ⊔ B = ⊤) : A.map f ⊔ B.map f = ⊤ := by
  rw [← Subgroup.map_sup, h, Subgroup.map_top, MonoidHom.range_eq_top.2 hf]

theorem map_commutator_eq {f : G →* Q} (hf : Function.Surjective f) :
    (commutator G).map f = commutator Q := by
  rw [commutator_def, commutator_def, Subgroup.map_commutator, Subgroup.map_top,
    MonoidHom.range_eq_top.2 hf]

theorem sup_ker_eq_top_of_map_eq_top {f : G →* Q} {A : Subgroup G} (h : A.map f = ⊤) :
    A ⊔ f.ker = ⊤ := by
  rw [← Subgroup.comap_map_eq f A, h, Subgroup.comap_top]

theorem map_closure_eq_top_of_surjective {f : G →* Q} (hf : Function.Surjective f) {s : Set G}
    (h : Subgroup.closure s = ⊤) : Subgroup.closure (f '' s) = ⊤ := by
  rw [← MonoidHom.map_closure, h, Subgroup.map_top, MonoidHom.range_eq_top.2 hf]

end

section

variable {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

/-- Transport of the standing hypotheses of `GENS` to a quotient `G ⧸ N`. -/
theorem quot_hyps {r d : ℕ} (s : Finset G) (hs : s.card ≤ d)
    (hg : Subgroup.closure (s : Set G) = ⊤) (K : Subgroup G) [hK : K.Normal]
    (hK0 : K ≤ finG0 G) (y : Fin r → G) (h1 : K ⊔ Subgroup.closure (Set.range y) = ⊤)
    (h2 : commutator G ⊔ Subgroup.closure (Set.range y) = ⊤) :
    ∃ s' : Finset (G ⧸ N), s'.card ≤ d ∧ Subgroup.closure (s' : Set (G ⧸ N)) = ⊤ ∧
      (K.map (QuotientGroup.mk' N)).Normal ∧
      K.map (QuotientGroup.mk' N) ≤ finG0 (G ⧸ N) ∧
      K.map (QuotientGroup.mk' N) ⊔
        Subgroup.closure (Set.range (QuotientGroup.mk' N ∘ y)) = ⊤ ∧
      commutator (G ⧸ N) ⊔ Subgroup.closure (Set.range (QuotientGroup.mk' N ∘ y)) = ⊤ := by
  classical
  set f : G →* G ⧸ N := QuotientGroup.mk' N with hf
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective N
  refine ⟨s.image f, Finset.card_image_le.trans hs, ?_, hK.map f hsurj,
    (Subgroup.map_mono hK0).trans (map_finG0_le f hsurj), ?_, ?_⟩
  · rw [Finset.coe_image]
    exact map_closure_eq_top_of_surjective hsurj hg
  · rw [← map_closure_range]; exact map_sup_eq_top_of_surjective hsurj h1
  · rw [← map_closure_range, ← map_commutator_eq hsurj]
    exact map_sup_eq_top_of_surjective hsurj h2

/-- Lifting a generating family of conjugates in `G ⧸ N` to a family generating `G` modulo `N`. -/
theorem exists_lift_quot {r k : ℕ} (L : Subgroup G) (y : Fin r → G) (x : Fin r → Fin k → G)
    (e : Fin r → Fin k → L.map (QuotientGroup.mk' N))
    (h : Subgroup.closure (Set.range (conjFam (QuotientGroup.mk' N ∘ y)
      fun i j => QuotientGroup.mk' N (x i j) * (e i j : G ⧸ N))) = ⊤) :
    ∃ e' : Fin r → Fin k → L,
      N ⊔ Subgroup.closure (Set.range (conjFam y fun i j => x i j * (e' i j : G))) = ⊤ := by
  obtain ⟨e'', he''⟩ := Classical.axiomOfChoice
    (fun p : Fin r × Fin k => Subgroup.mem_map.1 (e p.1 p.2).2)
  have he'L : ∀ i j, e'' (i, j) ∈ L := fun i j => (he'' (i, j)).1
  have he'f : ∀ i j, QuotientGroup.mk' N (e'' (i, j)) = (e i j : G ⧸ N) := fun i j => (he'' (i, j)).2
  refine ⟨fun i j => ⟨e'' (i, j), he'L i j⟩, ?_⟩
  have hfe : QuotientGroup.mk' N ∘ conjFam y (fun i j => x i j * e'' (i, j)) =
      conjFam (QuotientGroup.mk' N ∘ y) fun i j => QuotientGroup.mk' N (x i j) * (e i j : G ⧸ N) := by
    funext ⟨i, j⟩; simp [conjFam, ← he'f]
  have h3 : (Subgroup.closure (Set.range (conjFam y fun i j => x i j * e'' (i, j)))).map
      (QuotientGroup.mk' N) = ⊤ := by
    rw [map_closure_range, hfe]; exact h
  have := sup_ker_eq_top_of_map_eq_top h3
  rwa [QuotientGroup.ker_mk', sup_comm] at this

end

end NikolovSegal.RelComm

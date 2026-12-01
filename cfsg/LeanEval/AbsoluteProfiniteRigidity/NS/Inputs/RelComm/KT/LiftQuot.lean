module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Datum

/-! # Fixed-generator Key Theorem: transfer from a quotient (node `rc-kt-liftquot`)

A solution in `G ⧸ K` lifts to a solution modulo `K` (the analogue of
`KeyThm.KTDatum.lift_of_quotient`; the generators `g` are fixed, so only the `H`-entries are
lifted). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

theorem tc_map {G' : Type u} [Group G'] (f : G →* G') (a b : G) : f (tc a b) = tc (f a) (f b) := by
  simp [tc]

theorem cj_map {G' : Type u} [Group G'] (f : G →* G') (a b : G) : f (cj a b) = cj (f a) (f b) := by
  simp [cj]

theorem cProd_map {G' : Type u} [Group G'] {m : ℕ} (f : G →* G') (v g : Fin m → G) :
    f (cProd v g) = cProd (f ∘ v) (f ∘ g) := by
  simp only [cProd, KeyThm.map_prodFin, tc_map]
  rfl

theorem tailComm_map {G' : Type u} [Group G'] {m : ℕ} (f : G →* G') (g v : Fin m → G)
    (j : Fin m) : f (tailComm g v j) = tailComm (f ∘ g) (f ∘ v) j := by
  simp only [tailComm, map_list_prod, List.map_reverse, List.map_ofFn]
  simp [Function.comp_def, tc_map]

theorem tau_map {G' : Type u} [Group G'] {m : ℕ} (f : G →* G') (g v : Fin m → G) (j : Fin m) :
    f (tau g v j) = tau (f ∘ g) (f ∘ v) j := by
  simp [tau, tailComm_map]

theorem FDatum.val_map {G' : Type u} [Group G'] {B k m : ℕ} (f : G →* G') (g : Fin m → G)
    (v : FDatum G B k m) : f (v.val g) = FDatum.val (f ∘ g) (fun b => f ∘ v b) := by
  simp only [FDatum.val, KeyThm.map_prodFin, cProd_map]
  rfl

theorem FDatum.dir_map {G' : Type u} [Group G'] {B k m : ℕ} (f : G →* G') (g : Fin m → G)
    (v : FDatum G B k m) (b : Fin B) (j : Fin (k * m)) :
    f (FDatum.dir g v b j) = FDatum.dir (f ∘ g) (fun b => f ∘ v b) b j := by
  simp only [FDatum.dir, cj_map, tau_map]
  rfl

theorem FDatum.lift_of_quotient {B k m : ℕ} (g : Fin m → G) (K H : Subgroup G) [K.Normal]
    (hKH : K ≤ H) (h : G) (t : FDatum (G ⧸ K) B k m)
    (ht : t.InH (H.map (QuotientGroup.mk' K))) (hg : t.GenMod (QuotientGroup.mk' K ∘ g) ⊥)
    (hv : t.val (QuotientGroup.mk' K ∘ g) = QuotientGroup.mk' K h) :
    ∃ v : FDatum G B k m, v.InH H ∧ v.GenMod g K ∧ (FDatum.val g v)⁻¹ * h ∈ K := by
  have hlift : ∀ b j, ∃ x ∈ H, QuotientGroup.mk' K x = t b j := by
    intro b j
    obtain ⟨x, hx, e⟩ := ht b j
    exact ⟨x, hx, e⟩
  choose v hvH hve using hlift
  change FDatum G B k m at v
  have hmap : (fun b => QuotientGroup.mk' K ∘ v b) = t := funext fun b => funext (hve b)
  refine ⟨v, hvH, ?_, ?_⟩
  · intro b
    have hg' := hg b
    rw [← hmap] at hg'
    have hr : Set.range (FDatum.dir (QuotientGroup.mk' K ∘ g) (fun b => QuotientGroup.mk' K ∘ v b) b) =
        QuotientGroup.mk' K '' Set.range (FDatum.dir g v b) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun j => (FDatum.dir_map _ _ _ _ _).symm)
    rw [sup_bot_eq, hr, ← MonoidHom.map_closure] at hg'
    have := congrArg (Subgroup.comap (QuotientGroup.mk' K)) hg'
    rw [Subgroup.comap_map_eq, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
    exact this
  · have hv' : QuotientGroup.mk' K (FDatum.val g v) = QuotientGroup.mk' K h := by
      rw [FDatum.val_map, hmap, hv]
    exact QuotientGroup.eq.mp hv'

end NikolovSegal.RelComm

module

public import LeanEval.Ore.Sporadic.ThM.Cent
public import LeanEval.Ore.Sporadic.ThM.Rep

/-!
# Image exclusion (T2): the image of `C_M(g)` in `A9` misses explicitly listed elements of `C_{A9}(ḡ)`
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.Sporadic.Th.Max3.AltQuot

theorem coe_comm_aux {G : Type*} [Group G] (H : Subgroup G) (a b : H) (h : a * b = b * a) :
    (a : G) * b = b * a := by
  simpa using congrArg Subtype.val h

/-- the preimage of an element of `A9` is `w Q`: no element of it centralises `g` if no `w * nf k` does -/
theorem excl_of_nf {g w : J} (hg : g ∈ M) (hw : w ∈ M)
    (hne : ∀ k : Fin 512, w * nfAt k * g ≠ g * (w * nfAt k))
    (h : ↥M) (hh : (kappa (proj h) : Equiv.Perm (Fin 9)) = (kappa (proj ⟨w, hw⟩) : Equiv.Perm (Fin 9))) :
    (h : J) * g ≠ g * h := by
  have h1 : kappa (proj h) = kappa (proj ⟨w, hw⟩) := Subtype.ext hh
  have h2 : proj h = proj ⟨w, hw⟩ := kappa.injective h1
  have h3 : (w : J)⁻¹ * h ∈ Q := by
    have := proj_eq_proj_iff.1 h2.symm
    simpa using this
  obtain ⟨k, hk⟩ := InvRep.exists_nfAt_eq h3
  have h4 : (h : J) = w * nfAt k := by rw [hk]; group
  rw [h4]
  exact hne k

/-- bound on the image of the centraliser: `|C_M(g)| ≤ |C_Q(g)| * (|C_A9(ḡ)| - |E|)` -/
theorem card_cent_le_excl {g : J} (hg : g ∈ M) {n : ℕ} (hn : g ^ n = z)
    (rg : Array V4) (hrg : IsRows rg g) (nQ : ℕ)
    (hQ : (Finset.univ.filter (fun k : Fin 512 =>
      eqRows (mulRows rg (rowsNfAt k)) (mulRows (rowsNfAt k) rg) = true)).card ≤ nQ)
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ alternatingGroup (Fin 9))
    (hκ : (kappa (proj ⟨g, hg⟩) : Equiv.Perm (Fin 9)) = σ) (nA : ℕ)
    (hA : Nat.card (Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))}) ≤ nA)
    (E : List (Equiv.Perm (Fin 9))) (hnd : E.Nodup)
    (hE : ∀ e ∈ E, ∃ he : e ∈ alternatingGroup (Fin 9), e * σ = σ * e)
    (hex : ∀ e ∈ E, ∀ h : ↥M, (kappa (proj h) : Equiv.Perm (Fin 9)) = e → (h : J) * g ≠ g * h) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ nQ * (nA - E.length) := by
  haveI : Finite ↥M := Nat.finite_of_card_ne_zero (by rw [card_M]; decide)
  refine (card_cent_le_range hg hn rg hrg nQ hQ).trans (Nat.mul_le_mul_left _ ?_)
  have hfg : fM ⟨g, hg⟩ = ⟨σ, hσ⟩ := by unfold fM; exact Subtype.ext hκ
  set R := (fM.comp (Subgroup.centralizer ({(⟨g, hg⟩ : ↥M)} : Set ↥M)).subtype).range with hR
  set Cc := Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))} with hCc
  have hRC : (R : Set (alternatingGroup (Fin 9))) ⊆ Cc := by
    rintro _ ⟨c, rfl⟩
    show _ ∈ Subgroup.centralizer _
    rw [Subgroup.mem_centralizer_singleton_iff]
    have := Subgroup.mem_centralizer_singleton_iff.1 c.2
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
    rw [← hfg, ← map_mul, ← map_mul, this]
  set T : Set (alternatingGroup (Fin 9)) := Subtype.val ⁻¹' (E.toFinset : Set (Equiv.Perm (Fin 9))) with hT
  have hTC : T ⊆ Cc := by
    intro a ha
    have ha' : (a : Equiv.Perm (Fin 9)) ∈ E := by simpa [hT] using ha
    obtain ⟨-, hc⟩ := hE _ ha'
    show _ ∈ Subgroup.centralizer _
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Subtype.ext (by simpa using hc)
  have hdisj : Disjoint (R : Set (alternatingGroup (Fin 9))) T := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, rfl⟩ hc
    have hc' : ((fM c.1 : alternatingGroup (Fin 9)) : Equiv.Perm (Fin 9)) ∈ E := by simpa [hT] using hc
    have := hex _ hc' c.1 (show (kappa (proj c.1) : Equiv.Perm (Fin 9)) = ((fM c.1 : alternatingGroup (Fin 9)) : Equiv.Perm (Fin 9)) from rfl)
    apply this
    have h2 := Subgroup.mem_centralizer_singleton_iff.1 c.2
    have h3 := coe_comm_aux M c.1 ⟨g, hg⟩ h2
    exact h3
  have hTcard : T.ncard = E.length := by
    rw [hT, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective]
    · rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
    · intro e he
      have : e ∈ E := by simpa using he
      obtain ⟨hA', -⟩ := hE e this
      exact ⟨⟨e, hA'⟩, rfl⟩
  have hfin : (Set.univ : Set (alternatingGroup (Fin 9))).Finite := Set.finite_univ
  have h1 : (R : Set (alternatingGroup (Fin 9))).ncard + T.ncard = ((R : Set (alternatingGroup (Fin 9))) ∪ T).ncard :=
    (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
  have h2 : ((R : Set (alternatingGroup (Fin 9))) ∪ T).ncard ≤ (Cc : Set (alternatingGroup (Fin 9))).ncard :=
    Set.ncard_le_ncard (Set.union_subset hRC hTC) (Set.toFinite _)
  have h3 : (Cc : Set (alternatingGroup (Fin 9))).ncard = Nat.card Cc := (Nat.card_coe_set_eq (Cc : Set (alternatingGroup (Fin 9)))).symm
  have h4 : (R : Set (alternatingGroup (Fin 9))).ncard = Nat.card R := (Nat.card_coe_set_eq (R : Set (alternatingGroup (Fin 9)))).symm
  omega

end CFSG.LeanEval.Ore.ThM

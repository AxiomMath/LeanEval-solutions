module

public import CFSG.Sporadic.J4.QT2LocFiveProofBase

/-!
# Centraliser of a word element in the normal subgroup `E = 2^11` of `Hj`

For `w` a word in the letters of `Hj`, `wordProd xJ w` acts on `E = {η_c}` by `c ↦ w.foldr act c`.  If this
map is a self-map of `[0,2048)` with exactly `n` fixed points, then `|C(x) ∩ E| = n`.
-/

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2 Matrix

/-- the action of a word element on `E` -/
theorem wordElt_conj (hM : MatFacts) (w : List Int) (hw : ∀ ℓ ∈ w, ℓ ∈ letters) (c : ℕ) :
    wordProd xJ w * eta uJ 11 c * (wordProd xJ w)⁻¹ = eta uJ 11 (w.foldr act c) :=
  word_conj XJ act w (fun ℓ hℓ c => hX_all hM (hw ℓ hℓ) c) c

/-- fixed points of the word action -/
@[expose] def wordFixed (w : List Int) : List Nat :=
  (List.range 2048).filter fun c => w.foldr act c == c

theorem mem_wordFixed {w : List Int} {c : ℕ} : c ∈ wordFixed w ↔ c < 2048 ∧ w.foldr act c = c := by
  simp [wordFixed, List.mem_filter, List.mem_range]

theorem nodup_wordFixed (w : List Int) : (wordFixed w).Nodup := by
  unfold wordFixed
  exact (List.nodup_range).filter _

theorem card_cent_Eg_word (hM : MatFacts) (w : List Int) (hw : ∀ ℓ ∈ w, ℓ ∈ letters)
    (hlt : ∀ c < 2048, w.foldr act c < 2048) {n : ℕ} (hlen : (wordFixed w).length = n) :
    Nat.card ↥(Subgroup.centralizer ({wordProd xJ w} : Set J) ⊓ Eg uJ 11) = n := by
  have hset : ((Subgroup.centralizer ({wordProd xJ w} : Set J) ⊓ Eg uJ 11 : Subgroup J) : Set J) =
      ↑(((wordFixed w).map (eta uJ 11)).toFinset) := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hc, hE⟩
      obtain ⟨c, hcl, rfl⟩ := (mem_Eg_iff (elem_uJ hM)).1 hE
      refine ⟨c, mem_wordFixed.2 ⟨hcl, ?_⟩, rfl⟩
      have h1 := wordElt_conj hM w hw c
      have h2 : wordProd xJ w * eta uJ 11 c * (wordProd xJ w)⁻¹ = eta uJ 11 c := by
        rw [← hc]; group
      rw [h2] at h1
      exact (eta_inj hM _ hcl _ (hlt c hcl) h1).symm
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨hcl, hfix⟩ := mem_wordFixed.1 hc
      refine ⟨?_, eta_mem_Eg 11 le_rfl c⟩
      have h1 := wordElt_conj hM w hw c
      rw [hfix] at h1
      calc eta uJ 11 c * wordProd xJ w = (wordProd xJ w * eta uJ 11 c * (wordProd xJ w)⁻¹) * wordProd xJ w := by
            rw [h1]
        _ = wordProd xJ w * eta uJ 11 c := by group
  have hinj : ((wordFixed w).map (eta uJ 11)).Nodup := by
    rw [List.nodup_map_iff_inj_on (nodup_wordFixed w)]
    intro c hc d hd e
    exact eta_inj hM c (mem_wordFixed.1 hc).1 d (mem_wordFixed.1 hd).1 e
  have : Nat.card ↥(Subgroup.centralizer ({wordProd xJ w} : Set J) ⊓ Eg uJ 11) =
      (↑(((wordFixed w).map (eta uJ 11)).toFinset) : Set J).ncard := by
    rw [← hset]
    exact Nat.card_coe_set_eq _
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hinj, List.length_map, hlen]

end CFSG.LeanEval.Ore.J4Loc

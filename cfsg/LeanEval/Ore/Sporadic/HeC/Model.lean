module

public import CFSG.Sporadic.He.Simple
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Sporadic.HeC.SetsCheck
public import LeanEval.Ore.Sporadic.HeC.Fam

/-!
# He: the permutation model on 2058 points

`J` acts on the 2058 translates `Bset i` of an 85-set of the 8330-point action; `ρ : J →* Perm (Fin 2058)`
is injective (J simple), `Gp = ρ.range`.
-/

public section

namespace CFSG.LeanEval.Ore.HeC

open CFSG.Sporadic.He CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.KS.PEnum CFSG.KD.HeOrb CFSG.KC.HeOrb Equiv

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! ### consequences of the kernel checks -/

theorem sets1 : Fsets.length = 2058 ∧ tA.length = 2058 ∧ tB.length = 2058 ∧
    (∀ t ∈ tA, t < 2058) ∧ (∀ t ∈ tB, t < 2058) ∧
    (∀ s ∈ Fsets, (∀ x ∈ s, x < 8330) ∧ (s.zip s.tail).all (fun uv => decide (uv.1 < uv.2)) = true) := by
  have h := setsOK1_true
  unfold setsOK1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, fun t ht => by simpa using h4 t ht, fun t ht => by simpa using h5 t ht,
    fun s hs => by
      obtain ⟨u, v⟩ := h6 s hs
      exact ⟨fun x hx => by simpa using u x hx, by simpa using v⟩⟩

theorem pairwise_of_zip : ∀ s : List ℕ, (s.zip s.tail).all (fun uv => decide (uv.1 < uv.2)) = true →
    s.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq] at h
    have ih := pairwise_of_zip (b :: t) (by simpa using h.2)
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

theorem imgOK_spec (f : ℕ → ℕ) (t : List ℕ) (h : imgOK f t = true) :
    ∀ i < 2058, isort ((Fsets.getD i []).map f) = Fsets.getD (t.getD i 0) [] := by
  intro i hi
  unfold imgOK at h
  rw [List.all_eq_true] at h
  simpa using h i (List.mem_range.2 hi)

/-! ### the family of sets -/

/-- the members of the `i`-th set -/
@[expose] def Bset (i : Fin 2058) : Finset (Fin 8330) :=
  Finset.univ.filter fun x => x.val ∈ Fsets.getD i.val []

theorem mem_Bset (i : Fin 2058) (x : Fin 8330) : x ∈ Bset i ↔ x.val ∈ Fsets.getD i.val [] := by
  simp [Bset]

theorem Fsets_lt (i : ℕ) : ∀ x ∈ Fsets.getD i [], x < 8330 := by
  intro x hx
  by_cases hi : i < Fsets.length
  · have : Fsets.getD i [] ∈ Fsets := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact (sets1.2.2.2.2.2 _ this).1 x hx
  · rw [List.getD_eq_default _ _ (by omega)] at hx
    simp at hx

theorem Fsets_pw (i : ℕ) : (Fsets.getD i []).Pairwise (· < ·) := by
  by_cases hi : i < Fsets.length
  · have : Fsets.getD i [] ∈ Fsets := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact pairwise_of_zip _ (sets1.2.2.2.2.2 _ this).2
  · rw [List.getD_eq_default _ _ (by omega)]
    exact List.Pairwise.nil

theorem getD_lt (t : List ℕ) (ht : ∀ x ∈ t, x < 2058) (i : ℕ) : t.getD i 0 < 2058 := by
  by_cases hi : i < t.length
  · rw [List.getD_eq_getElem _ _ hi]; exact ht _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; norm_num

theorem Bset_injective : Function.Injective Bset := by
  intro i j h
  have hmem : ∀ x, x ∈ Fsets.getD i.val [] ↔ x ∈ Fsets.getD j.val [] := by
    intro x
    constructor
    · intro hx
      have := (mem_Bset j ⟨x, Fsets_lt _ x hx⟩).1 (h ▸ (mem_Bset i ⟨x, Fsets_lt _ x hx⟩).2 hx)
      exact this
    · intro hx
      exact (mem_Bset i ⟨x, Fsets_lt _ x hx⟩).1 (h.symm ▸ (mem_Bset j ⟨x, Fsets_lt _ x hx⟩).2 hx)
  have hlist : Fsets.getD i.val [] = Fsets.getD j.val [] := by
    have hn1 : (Fsets.getD i.val []).Nodup := (Fsets_pw i.val).imp (fun h => h.ne)
    have hn2 : (Fsets.getD j.val []).Nodup := (Fsets_pw j.val).imp (fun h => h.ne)
    exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1 (not_lt_of_gt h2))
      (Fsets_pw i.val) (Fsets_pw j.val) ((List.perm_ext_iff_of_nodup hn1 hn2).2 hmem)
  have hnd : Fsets.Nodup := fsets_nodup
  have hi : i.val < Fsets.length := by rw [sets1.1]; exact i.isLt
  have hj : j.val < Fsets.length := by rw [sets1.1]; exact j.isLt
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hlist
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hlist)

theorem img_gen (g : J) (f : ℕ → ℕ) (hf : ∀ x : Fin 8330, ((g • x : Fin 8330) : ℕ) = f x.val)
    (t : List ℕ) (ht : imgOK f t = true) (htl : ∀ x ∈ t, x < 2058) (i : Fin 2058) :
    img g (Bset i) = Bset ⟨t.getD i.val 0, getD_lt t htl i.val⟩ := by
  have hs := imgOK_spec f t ht i.val i.isLt
  ext x
  rw [mem_Bset]
  unfold img
  simp only [Finset.mem_image, mem_Bset]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hs, hf y]
    exact (isort_perm _).symm.subset (List.mem_map.2 ⟨y.val, hy, rfl⟩)
  · intro hx
    rw [← hs] at hx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 ((isort_perm _).subset hx)
    refine ⟨⟨y, Fsets_lt _ y hy⟩, hy, Fin.ext ?_⟩
    rw [hf]; exact hyx

theorem a_val (x : Fin 8330) : ((a • x : Fin 8330) : ℕ) = r32 AL x.val := by
  have := idx_a x.val x.isLt
  rw [idx_of_lt a x.isLt] at this
  exact this

theorem b_val (x : Fin 8330) : ((b • x : Fin 8330) : ℕ) = r32 BE x.val := by
  have := idx_b x.val x.isLt
  rw [idx_of_lt b x.isLt] at this
  exact this

theorem img_a (i : Fin 2058) :
    img a (Bset i) = Bset ⟨tA.getD i.val 0, getD_lt tA sets1.2.2.2.1 i.val⟩ :=
  img_gen a (r32 AL) a_val tA setsOKA_true sets1.2.2.2.1 i

theorem img_b (i : Fin 2058) :
    img b (Bset i) = Bset ⟨tB.getD i.val 0, getD_lt tB sets1.2.2.2.2.1 i.val⟩ :=
  img_gen b (r32 BE) b_val tB setsOKB_true sets1.2.2.2.2.1 i

/-! ### the permutation representation -/

theorem hclosed : ∀ (g : J) (i : Fin 2058), ∃ j, img g (Bset i) = Bset j := by
  haveI : Finite J := inferInstance
  exact fam_closed Bset closure_ab (fun i => ⟨_, img_a i⟩) (fun i => ⟨_, img_b i⟩)

noncomputable def ρ : J →* Perm (Fin 2058) := by
  haveI : Finite J := inferInstance
  exact famHom Bset Bset_injective hclosed

theorem ρ_a (i : Fin 2058) : (ρ a i).val = tA.getD i.val 0 := by
  haveI : Finite J := inferInstance
  have := famHom_eq Bset Bset_injective hclosed a i _ (img_a i)
  exact congrArg Fin.val this

theorem ρ_b (i : Fin 2058) : (ρ b i).val = tB.getD i.val 0 := by
  haveI : Finite J := inferInstance
  have := famHom_eq Bset Bset_injective hclosed b i _ (img_b i)
  exact congrArg Fin.val this

theorem a_ne_one : a ≠ 1 := by
  intro h
  have := a_val ⟨1, by norm_num⟩
  rw [h, one_smul] at this
  have h2 : r32 AL 1 ≠ 1 := by decide +kernel
  exact h2 (by simpa using this.symm)

theorem ρ_injective : Function.Injective ρ := by
  haveI : Finite J := inferInstance
  haveI := isSimpleGroup_J
  refine famHom_injective Bset Bset_injective hclosed a_ne_one ⟨⟨1, by norm_num⟩, ?_⟩
  intro h
  have := congrArg Fin.val h
  have e : ((famHom Bset Bset_injective hclosed a ⟨1, by norm_num⟩ : Fin 2058)).val = tA.getD 1 0 :=
    ρ_a ⟨1, by norm_num⟩
  rw [e] at this
  have h2 : tA.getD 1 0 = 887 := by decide +kernel
  rw [h2] at this
  exact absurd this (by norm_num)

/-- the permutation group on 2058 points -/
noncomputable def Gp : Subgroup (Perm (Fin 2058)) := ρ.range

theorem ρ_mem_Gp (g : J) : ρ g ∈ Gp := MonoidHom.mem_range.2 ⟨g, rfl⟩

noncomputable def JequivGp : J ≃* Gp := MonoidHom.ofInjective ρ_injective

theorem card_Gp : Nat.card Gp = 4030387200 := by
  rw [← card_J]
  exact (Nat.card_congr JequivGp.toEquiv).symm

theorem ore_J_of_Gp (h : commutatorSet Gp = Set.univ) : commutatorSet J = Set.univ :=
  commutatorSet_eq_univ_of_mulEquiv JequivGp h

end CFSG.LeanEval.Ore.HeC

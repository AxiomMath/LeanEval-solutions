module

public import LeanEval.Ore.Sporadic.E6Two.SSDef
public import LeanEval.Ore.Sporadic.E6Two.MatGrp
public import LeanEval.Ore.Sporadic.SchreierSims

/-!
# From the checked Schreier–Sims data to the order bound
-/

public section

namespace CFSG.LeanEval.Ore.E6Two

open CFSG.LeanEval.Ore.SS

section Core

variable {k : Type*} [Field k] {Gam : Type*} [Group Gam]
  (mat : Gam →* Module.End k (Fin 27 →₀ k)) (ω : k)

/-- The code `c` represents the group element `g`. -/
@[expose] def PRG (c : ℕ × ℕ) (g : Gam) : Prop := PRM ω c (mat g)

theorem end_ext {g h : Module.End k (Fin 27 →₀ k)} (H : ∀ a b, entry g a b = entry h a b) :
    g = h := by
  apply Finsupp.lhom_ext
  intro a c
  have e : (Finsupp.single a c : Fin 27 →₀ k) = c • Finsupp.single a 1 := by simp
  rw [e, map_smul, map_smul]
  congr 1
  ext d
  exact H d a

theorem PRG_unique (hinj : Function.Injective mat) {c : ℕ × ℕ} {g h : Gam}
    (hg : PRG mat ω c g) (hh : PRG mat ω c h) : g = h :=
  hinj (end_ext fun a b => (hg a b).trans (hh a b).symm)

theorem PRG_mul (h2 : (2 : k) = 0) (hω : ω * ω = ω + 1) {c d : ℕ × ℕ} {g h : Gam}
    (hg : PRG mat ω c g) (hh : PRG mat ω d h) : PRG mat ω (mulC c d) (g * h) := by
  unfold PRG at *
  rw [map_mul]
  exact PRM_mul h2 hω hg hh

theorem idC_bits : ∀ a b : Fin 27, idC.1.testBit (27 * a + b) = decide (a = b) := by
  decide +kernel

theorem PRG_idC (h2 : (2 : k) = 0) : PRG mat ω idC 1 := by
  intro a b
  rw [map_one, entry_one]
  unfold val
  have h0 : idC.2 = 0 := rfl
  rw [h0, idC_bits a b]
  simp [bk, Nat.zero_testBit]

end Core

section Main

variable {k : Type*} [Field k] {Gam : Type*} [Group Gam] [Finite Gam]
  (mat : Gam →* Module.End k (Fin 27 →₀ k)) (ω : k) (G : Subgroup Gam)

open Classical in
/-- The group element (in `G`) represented by the code `c`, if any. -/
noncomputable def dec (c : ℕ × ℕ) : Gam :=
  if h : ∃ g ∈ G, PRG mat ω c g then h.choose else 1

theorem dec_spec {c : ℕ × ℕ} (h : ∃ g ∈ G, PRG mat ω c g) : dec mat ω G c ∈ G ∧ PRG mat ω c (dec mat ω G c) := by
  unfold dec
  rw [dif_pos h]
  exact h.choose_spec

theorem dec_eq (hinj : Function.Injective mat) {c : ℕ × ℕ} {g : Gam} (hg : g ∈ G)
    (h : PRG mat ω c g) : dec mat ω G c = g :=
  PRG_unique mat ω hinj (dec_spec mat ω G ⟨g, hg, h⟩).2 h

variable (D : SSData)

/-- A code is valid if it represents an element of `G`. -/
@[expose] def Valid (c : ℕ × ℕ) : Prop := ∃ g ∈ G, PRG mat ω c g

variable {mat ω G}

theorem valid_mul (h2 : (2 : k) = 0) (hω : ω * ω = ω + 1) {c d : ℕ × ℕ}
    (hc : Valid mat ω G c) (hd : Valid mat ω G d) : Valid mat ω G (mulC c d) := by
  obtain ⟨g, hg, hgc⟩ := hc
  obtain ⟨h, hh, hhd⟩ := hd
  exact ⟨g * h, G.mul_mem hg hh, PRG_mul mat ω h2 hω hgc hhd⟩

theorem valid_idC (h2 : (2 : k) = 0) : Valid mat ω G idC := ⟨1, G.one_mem, PRG_idC mat ω h2⟩

/-- Every entry of the evaluated straight-line program is valid. -/
theorem valid_Eall (h2 : (2 : k) = 0) (hω : ω * ω = ω + 1)
    (hX : ∀ c ∈ D.X.take 24, Valid mat ω G c) : ∀ c ∈ D.Eall, Valid mat ω G c := by
  unfold SSData.Eall
  have key : ∀ (prog : List (ℕ × ℕ)) (L : List (ℕ × ℕ)), (∀ c ∈ L, Valid mat ω G c) →
      ∀ c ∈ prog.foldl (fun L s => L ++ [mulC (L.getD s.1 idC) (L.getD s.2 idC)]) L,
        Valid mat ω G c := by
    intro prog
    induction prog with
    | nil => intro L hL; exact hL
    | cons s prog ih =>
      intro L hL
      apply ih
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hL c hc
      · rw [List.mem_singleton] at hc
        subst hc
        have hget : ∀ j, Valid mat ω G (L.getD j idC) := by
          intro j
          by_cases hj : j < L.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            exact hL _ (List.getElem_mem hj)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            exact valid_idC h2
        exact valid_mul h2 hω (hget _) (hget _)
  refine key D.prog _ ?_
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact valid_idC h2
  · exact hX c hc

/-- Strong generators at level `≥ i`. -/
@[expose] noncomputable def Xs (D : SSData) (mat : Gam →* Module.End k (Fin 27 →₀ k)) (ω : k)
    (G : Subgroup Gam) (i : ℕ) : Set Gam :=
  {x | ∃ k < D.X.length, i ≤ D.lev.getD k 0 ∧ x = dec mat ω G (D.Xg k)}

/-- The transversals as lists of group elements. -/
@[expose] noncomputable def Tl (D : SSData) (mat : Gam →* Module.End k (Fin 27 →₀ k)) (ω : k)
    (G : Subgroup Gam) (i : ℕ) : List Gam := (D.T.getD i []).map (dec mat ω G)

theorem Tl_length (i : ℕ) : (Tl D mat ω G i).length = D.lenT i := by
  simp [Tl, SSData.lenT]

theorem getD_of_lt {α : Type*} (l : List α) (e : ℕ) (d : α) (he : e < l.length) : l.getD e d = l[e] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]; rfl

theorem mem_Tl {i : ℕ} {t : Gam} : t ∈ Tl D mat ω G i ↔ ∃ e < D.lenT i, t = dec mat ω G (D.Tg i e) := by
  unfold Tl SSData.Tg SSData.lenT
  generalize D.T.getD i [] = L
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.1 hc
    exact ⟨e, he, by rw [getD_of_lt L e idC he]⟩
  · rintro ⟨e, he, rfl⟩
    refine List.mem_map.2 ⟨_, ?_, rfl⟩
    rw [getD_of_lt L e idC he]
    exact List.getElem_mem he

end Main

end CFSG.LeanEval.Ore.E6Two

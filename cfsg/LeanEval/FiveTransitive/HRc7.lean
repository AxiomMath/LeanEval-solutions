module

public import LeanEval.FiveTransitive.HRc6

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HRc

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HRc K F I)

/-- Restrict the radical data to a subgroup containing all root groups. -/
@[expose] def restrict (G : Subgroup K) (hx : ∀ i c, D.x i c ∈ G) (hz : ∀ c, D.z c ∈ G) :
    HRc ↥G F I where
  par := D.par
  hpar := D.hpar
  x i := (D.x i).codRestrict G (hx i)
  z := D.z.codRestrict G hz
  hz := fun a b h => D.hz (congrArg Subtype.val h)
  ε := D.ε
  hC := D.hC
  hcomm := fun i j a b => by
    have h := D.hcomm i j a b
    rw [commutatorElement_def] at h
    by_cases hj : j = D.par i
    · rw [if_pos hj] at h ⊢
      apply G.subtype_injective
      exact h
    · rw [if_neg hj] at h ⊢
      apply G.subtype_injective
      exact h
  hzc := fun i a c => Subtype.ext (D.hzc i a c).eq

theorem restrict_E_map (G : Subgroup K) (hx : ∀ i c, D.x i c ∈ G) (hz : ∀ c, D.z c ∈ G) :
    (D.restrict G hx hz).E.map G.subtype = D.E := by
  unfold HRc.E
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨_, hg | hg, rfl⟩
    · obtain ⟨d, rfl⟩ := hg
      exact Or.inl ⟨d, rfl⟩
    · obtain ⟨i, d, rfl⟩ := Set.mem_iUnion.1 hg |>.imp fun i h => h
      exact Or.inr (Set.mem_iUnion.2 ⟨i, ⟨d, rfl⟩⟩)
  · rintro (⟨d, rfl⟩ | hg)
    · exact ⟨_, Or.inl ⟨d, rfl⟩, rfl⟩
    · obtain ⟨i, d, rfl⟩ := Set.mem_iUnion.1 hg |>.imp fun i h => h
      exact ⟨_, Or.inr (Set.mem_iUnion.2 ⟨i, ⟨d, rfl⟩⟩), rfl⟩

theorem restrict_card_E (G : Subgroup K) (hx : ∀ i c, D.x i c ∈ G) (hz : ∀ c, D.z c ∈ G) :
    Nat.card (D.restrict G hx hz).E = Nat.card D.E := by
  rw [← D.restrict_E_map G hx hz]
  exact (Subgroup.card_map_of_injective G.subtype_injective).symm

theorem mem_restrict_E (G : Subgroup K) (hx : ∀ i c, D.x i c ∈ G) (hz : ∀ c, D.z c ∈ G) (g : G) :
    g ∈ (D.restrict G hx hz).E ↔ (g : K) ∈ D.E := by
  rw [← D.restrict_E_map G hx hz]
  constructor
  · intro h; exact ⟨g, h, rfl⟩
  · rintro ⟨g', hg', h⟩
    have : g' = g := Subtype.ext h
    rw [← this]; exact hg'

theorem mem_restrict_Z (G : Subgroup K) (hx : ∀ i c, D.x i c ∈ G) (hz : ∀ c, D.z c ∈ G) (g : G) :
    g ∈ (D.restrict G hx hz).Z ↔ (g : K) ∈ D.Z := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Subtype.ext hc⟩

end HRc

end CFSG.Applications.LeanEval.FiveTransitive

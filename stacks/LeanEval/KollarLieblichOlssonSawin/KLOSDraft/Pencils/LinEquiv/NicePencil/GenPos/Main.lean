module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.ZarBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.SemilinearZariski
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample

set_option maxSynthPendingDepth 3

/-!
# Assembly of `open_genpos` from the leaves of `GenPos/Leaves.lean`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.GenPos



section Topology

variable {X : Scheme.{u}}

/-- `coheight ≥ 2` inside `closure {z}` gives an intermediate point. -/
theorem codimTwoAt_of_two_le_coheight (B : Set X) (z : X)
    (h : ∀ b (hb : b ∈ closure ({z} : Set X)), b ∈ B →
      2 ≤ Order.coheight (⟨b, hb⟩ : closure ({z} : Set X))) : CodimTwoAt B z := by
  rintro b ⟨hb, hbB⟩
  obtain ⟨p, hhead, hp⟩ := Order.exists_series_of_le_coheight (⟨b, hb⟩ : closure ({z} : Set X))
    (n := 2) (by simpa using h b hb hbB)
  have h01 := p.step ⟨0, by omega⟩
  have h12 := p.step ⟨1, by omega⟩
  have e1 : (Fin.castSucc (⟨1, by omega⟩ : Fin p.length) : Fin (p.length + 1)) =
      Fin.succ (⟨0, by omega⟩ : Fin p.length) :=
    Fin.ext rfl
  rw [e1] at h12
  have e0 : p (Fin.castSucc (⟨0, by omega⟩ : Fin p.length)) = ⟨b, hb⟩ := hhead
  rw [e0] at h01
  set w := p (Fin.succ (⟨0, by omega⟩ : Fin p.length)) with hw
  set q := p (Fin.succ (⟨1, by omega⟩ : Fin p.length)) with hq
  have htop : ∀ c : closure ({z} : Set X), c.1 ≤ z := fun c =>
    specializes_iff_mem_closure.2 c.2
  have hwz : w.1 ≤ z := le_trans (le_of_lt (show w.1 < q.1 from h12)) (htop q)
  refine ⟨w.1, hwz, (le_of_lt (show b < w.1 from h01)), ?_, ?_⟩
  · intro hwz'
    have : q.1 ≤ w.1 := by rw [hwz']; exact htop q
    exact (show w.1 < q.1 from h12).not_ge this
  · intro hwb
    have : (⟨b, hb⟩ : closure ({z} : Set X)) = w := Subtype.ext hwb.symm
    exact h01.ne this

end Topology

section Assembly

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- **`open_genpos`** (assembled from the leaves). -/
theorem genpos_main [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk x₀))
    (A' : Finset (CodimOne X)) (hxA : ∀ y ∈ A', x₀ ∉ closure ({y.1} : Set X)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V → ∃ U : Set (V × V), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
        ∀ p ∈ U, HP647.IsPair k (m • A) (p.1 : X.functionField) (p.2 : X.functionField) →
          ∀ y ∈ A', InGeneralPosition
            (algTPencil (HP647.pairField (k := k) (p.1 : X.functionField) (p.2 : X.functionField)))
            (HP647.pairBase (m • A) (p.1 : X.functionField) (p.2 : X.functionField)) y.1 := by
  letI := functionFieldAlgebra f
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.charZero
  haveI : Infinite k := CharZero.infinite k
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hκ : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  have h₁ : ∀ y : A', ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V → ∃ p : V × V, NonVertAt (k := k) (m • A) y.1 p.1 p.2 :=
    fun y => nonVert_exists_y hX d hd1 hdX A hA x₀ hcl y.1 (hxA y.1 y.2)
  choose M1 hM1 hM1' using h₁
  set m₁ : ℕ := Finset.univ.sup M1 with hm₁def
  have h₂ : ∀ y : A', ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V →
        ∃ U : Set (V × V), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
          ∀ p ∈ U, HP647.IsPair k (m • A) (p.1 : X.functionField) (p.2 : X.functionField) →
            CodimTwoAt (HP647.pairBase (m • A) (p.1 : X.functionField) (p.2 : X.functionField))
              y.1.1 :=
    fun y => codimTwo_open hX d hd1 hdX A hA x₀ hcl y.1 (hxA y.1 y.2)
  choose M2 hM2 hM2' using h₂
  set m₂ : ℕ := Finset.univ.sup M2 with hm₂def
  refine ⟨max (max m₁ m₂) 1, le_max_right _ _, fun m hm V hV => ?_⟩
  have hm₁' : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm₂' : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hAm : IsBasisAmple X (m • A) := hA.smul (le_trans (le_max_right _ _) hm)
  haveI : FiniteDimensional k (L k (m • A)) := finiteDimensional_L hX.normal f hX.proj k hκ hAm
  have hVL : ∀ g ∈ V, g ∈ L k (m • A) := fun g hg => ((hV g).1 hg).1
  haveI : FiniteDimensional k V := Submodule.finiteDimensional_of_le hVL
  -- the open sets for each `y ∈ A'`
  have h2 : ∀ y : A', ∃ U : Set (V × V), IsZariskiOpen (k := k) U ∧ U.Nonempty ∧
      ∀ p ∈ U, HP647.IsPair k (m • A) (p.1 : X.functionField) (p.2 : X.functionField) →
        CodimTwoAt (HP647.pairBase (m • A) (p.1 : X.functionField) (p.2 : X.functionField))
          y.1.1 :=
    fun y => hM2' y m (le_trans (Finset.le_sup (Finset.mem_univ y)) hm₂') V hV
  choose U2 hU2 hne2 hp2 using h2
  have hP : ∀ y ∈ (Finset.univ : Finset A'), IsZariskiOpen (k := k)
      ({p : V × V | NonVertAt (k := k) (m • A) y.1 p.1 p.2} ∩ U2 y) := fun y _ =>
    KLOS.IsZariskiOpen.inter
      (nonVert_isZariskiOpen hX (m • A) V hVL inferInstance y.1) (hU2 y)
  have hN : ∀ y ∈ (Finset.univ : Finset A'),
      ({p : V × V | NonVertAt (k := k) (m • A) y.1 p.1 p.2} ∩ U2 y).Nonempty := fun y _ =>
    IsZariskiOpen.nonempty_inter (nonVert_isZariskiOpen hX (m • A) V hVL inferInstance y.1)
      (hU2 y) (by
        obtain ⟨p, hp⟩ := hM1' y m (le_trans (Finset.le_sup (Finset.mem_univ y)) hm₁') V hV
        exact ⟨p, hp⟩) (hne2 y)
  obtain ⟨U, hU, hUne, hUP⟩ := exists_open_forall (k := k) Finset.univ _ hP hN
  refine ⟨U, hU, hUne, fun p hp hpair y hy => ?_⟩
  obtain ⟨hnv, hU2'⟩ := hUP p hp ⟨y, hy⟩ (Finset.mem_univ _)
  refine ⟨fun _ => not_mem_tSupp_of_not_isVertical _ y
    (not_isVertical_of_nonVertAt (m • A) y _ _ hnv), ?_⟩
  exact hp2 ⟨y, hy⟩ p hU2' hpair

end Assembly

end KLOS.NicePencil.GenPos

end

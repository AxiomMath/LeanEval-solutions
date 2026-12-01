module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.KrullLower.Key
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.DimDrop.Main

set_option maxSynthPendingDepth 3

/-!
# Dimension bookkeeping for cutting by sections of ample sheaves
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow

universe u

namespace KLOS.Bertini.Conn

variable {K : Type u} [Field K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) [IsProper g]

theorem cut_succ {r : ℕ} (Z : Y.IdealSheafData) (L : Fin (r + 1) → Y.Modules)
    (s : ∀ i, Γ(L i, ⊤)) :
    cut Z L s = cut (Z ⊔ zeroSchemeOfSection Y (L 0) (s 0)) (fun i => L i.succ)
      (fun i => s i.succ) := by
  simp only [cut, Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
  rw [sup_assoc]
  rfl

theorem cut_zero (Z : Y.IdealSheafData) (L : Fin 0 → Y.Modules) (s : ∀ i, Γ(L i, ⊤)) :
    cut Z L s = Z := by
  simp [cut]

theorem cut_le {r : ℕ} (Z : Y.IdealSheafData) (L : Fin r → Y.Modules) (s : ∀ i, Γ(L i, ⊤)) :
    Z ≤ cut Z L s := le_sup_left

theorem dim_le_of_le {I J : Y.IdealSheafData} (h : I ≤ J) :
    topologicalKrullDim J.subscheme ≤ topologicalKrullDim I.subscheme := by
  have h1 : (J.support : Set Y) ⊆ I.support := Scheme.IdealSheafData.support_antitone h
  rw [IsHomeomorph.topologicalKrullDim_eq _ (idealSheafHomeo J).isHomeomorph,
    IsHomeomorph.topologicalKrullDim_eq _ (idealSheafHomeo I).isHomeomorph]
  exact topologicalKrullDim_le_of_subset h1

theorem nonempty_of_le {I J : Y.IdealSheafData} (h : I ≤ J) (hJ : Nonempty J.subscheme) :
    Nonempty I.subscheme := by
  obtain ⟨x⟩ := hJ
  have hx : (idealSheafHomeo J x : Y) ∈ (I.support : Set Y) :=
    Scheme.IdealSheafData.support_antitone h (idealSheafHomeo J x).2
  exact ⟨(idealSheafHomeo I).symm ⟨_, hx⟩⟩

theorem coe_support_cut : ∀ (r : ℕ) (Z : Y.IdealSheafData) (L : Fin r → Y.Modules)
    (s : ∀ i, Γ(L i, ⊤)), ((cut Z L s).support : Set Y) =
      (Z.support : Set Y) ∩ ⋂ i, ((zeroSchemeOfSection Y (L i) (s i)).support : Set Y) := by
  intro r
  induction r with
  | zero => intro Z L s; rw [cut_zero]; simp
  | succ r ih =>
    intro Z L s
    rw [cut_succ, ih, Scheme.IdealSheafData.support_sup]
    ext y
    simp [Fin.forall_fin_succ, and_assoc]

include g

/-- **Krull's principal ideal theorem (EXTERNAL, dimension theory of finite type `K`-schemes).**
If `Z` is equidimensional of dimension `m`, then every irreducible component of `Z ∩ Z(s)` has
dimension `≥ m - 1`: it is either a whole component of `Z` (contained in `Z(s)`, dimension `m`), or
a component of `D ∩ Z(s)` for a component `D` of `Z` with `s|_D ≠ 0`, hence of codimension `1` in `D`
(Hauptidealsatz, and `dim D = dim C + codim_D C` for varieties). -/
theorem krull_lower (Z : Y.IdealSheafData) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (s : Γ(L, ⊤)) {m : ℕ} (hZ : IsEquidimOfDim Z.subscheme m) :
    ∀ C ∈ irreducibleComponents (Z ⊔ zeroSchemeOfSection Y L s).subscheme,
      ((m - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim C := by
  intro C hC
  have hQ := (IsClosedImmersion.isClosedEmbedding
    (Z ⊔ zeroSchemeOfSection Y L s).subschemeι).isEmbedding
  obtain ⟨h1, h2, h3, h4⟩ := comp_embedding_maximal hQ hC
  have hr : Set.range (Z ⊔ zeroSchemeOfSection Y L s).subschemeι =
      ((Z ⊔ zeroSchemeOfSection Y L s).support : Set Y) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [hr] at h2 h3
  rw [← h4]
  exact key_main g Z L s hZ _ h1 h2 h3

/-- **Cutting by a section of an ample sheaf drops the dimension by at most one (EXTERNAL).**
For `Y` proper over a field, `L` ample and `Z` a closed subscheme: if `Z ∩ Z(s)` is nonempty then
`dim Z ≤ dim (Z ∩ Z(s)) + 1`.  Proof: take a component `D` of `Z` of maximal dimension `e`; if
`e = 0` this is clear; otherwise `D` is proper of positive dimension, `L|_D` is ample, so `s|_D`
has a zero (else `L|_D` would be trivial and ample on a proper positive dimensional scheme), and
`D ∩ Z(s)` is either `D` or has all components of dimension `e - 1` (Krull). -/
theorem dim_le_dim_cut_add_one (Z : Y.IdealSheafData) (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (hL : Scheme.Modules.IsAmple Y L) (s : Γ(L, ⊤))
    (hne : Nonempty (Z ⊔ zeroSchemeOfSection Y L s).subscheme) :
    topologicalKrullDim Z.subscheme ≤
      topologicalKrullDim (Z ⊔ zeroSchemeOfSection Y L s).subscheme + 1 :=
  dim_le_dim_cut_add_one_aux g Z L hL s hne

/-- Iterating `dim_le_dim_cut_add_one`: `dim Z ≤ dim (Z ∩ Z(s₁) ∩ ⋯ ∩ Z(s_r)) + r`. -/
theorem dim_le_dim_cut_add : ∀ (r : ℕ) (Z : Y.IdealSheafData) (L : Fin r → Y.Modules)
    [∀ i, Stacks.Ample.IsInvertibleModule Y (L i)] (_ : ∀ i, Scheme.Modules.IsAmple Y (L i))
    (s : ∀ i, Γ(L i, ⊤)) (_ : Nonempty (cut Z L s).subscheme),
    topologicalKrullDim Z.subscheme ≤ topologicalKrullDim (cut Z L s).subscheme + r := by
  intro r
  induction r with
  | zero =>
    intro Z L _ hL s hne
    rw [cut_zero]
    simp
  | succ r ih =>
    intro Z L _ hL s hne
    rw [cut_succ] at hne ⊢
    have hne' : Nonempty (Z ⊔ zeroSchemeOfSection Y (L 0) (s 0)).subscheme :=
      nonempty_of_le (cut_le _ _ _) hne
    have h1 := dim_le_dim_cut_add_one g (Z := Z) (L 0) (hL 0) (s 0) hne'
    have h2 := ih (Z ⊔ zeroSchemeOfSection Y (L 0) (s 0)) (fun i => L i.succ)
      (fun i => hL i.succ) (fun i => s i.succ) hne
    calc _ ≤ _ := h1
      _ ≤ _ := add_le_add_left h2 1
      _ = _ := by push_cast; exact add_assoc _ _ _

end KLOS.Bertini.Conn

module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.Induction
public import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.ChernRootsTotal
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree

set_option maxSynthPendingDepth 3

/-!
# Whitney: the top Chern class cap of a filtered module is the iterated first Chern cap

If `E` carries a filtration with invertible successive quotients `L 0, …, L (d-1)` (`L 0 = E/F`),
then `c_d(E) ∩ y = c₁(L (d-1)) ∩ ⋯ ∩ c₁(L 0) ∩ y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Chow Stacks.Chow.GenuineChern

universe u

namespace KLOS.CoreProof.ChowBridge

variable (C : ChowSituation.{u}) {T : Scheme.{u}} (q : T ⟶ C.S) [LocallyOfFiniteType q]

theorem castHEq {a b c : ℤ} (h1 : a = b) (h2 : a = c) (x : chowGroup C q a) :
    chowGroupCast C q h1 x ≍ chowGroupCast C q h2 x :=
  (chowGroupCast_heq C q h1 x).trans (chowGroupCast_heq C q h2 x).symm

theorem chernCap_last_heq_iteratedChernCap :
    ∀ (d : ℕ) (E : T.Modules)
      [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E d]
      (L : Fin d → T.Modules)
      [∀ j, SheafOfModules.IsInvertible T.sheaf.obj T.ringCatSheaf.property (L j)]
      (_ : HasQuotients T d E L) (n : ℤ) (y : chowGroup C q n),
      chernCap C d q E n (Fin.last d) y ≍
        iteratedChernCapOnChow C q (List.ofFn fun j => invCap C q (L j)).reverse (n - d)
          (chowGroupCast C q (by simp) y) := by
  intro d
  induction d with
  | zero =>
    intro E _ L _ _ n y
    rw [chernCap_zero]
    refine (chowGroupCast_heq C q _ y).trans ?_
    refine HEq.trans ?_ (iteratedChernCapOnChow_heq_of_eq C q
      (Os := []) (Os' := (List.ofFn fun j => invCap C q (L j)).reverse) (by simp) (n - (0 : ℕ))
      (x := chowGroupCast C q (by simp) y) (y := chowGroupCast C q (by simp) y)
      ((chowGroupCast_heq C q _ y).trans (chowGroupCast_heq C q _ y).symm))
    exact ((chowGroupCast_heq C q _ y).symm).trans (iteratedChernCapOnChow_nil_heq C q _ _).symm
  | succ d ih =>
    intro E _ L _ h n y
    obtain ⟨F, hF, f, g, w, hS, hrec⟩ := h
    have hL0 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (L 0) 1 :=
      @AlgebraicGeometry.VectorBundleKZero.isFiniteLocallyFreeOfRank_one_of_isInvertible
        T (L 0) (‹∀ j, SheafOfModules.IsInvertible T.sheaf.obj T.ringCatSheaf.property (L j)› 0)
    have key := chernCap_last_heq_of_shortExact C q (ShortComplex.mk f g w) hS d (k := n) y
    have hIH := ih F (fun i => L i.succ) hrec (n - ((Fin.last 1 : Fin 2) : ℤ))
      (chernCap C 1 q (L 0) n (Fin.last 1) y)
    have hlist : (List.ofFn fun j => invCap C q (L j)).reverse =
        (List.ofFn fun i : Fin d => invCap C q (L i.succ)).reverse ++ [invCap C q (L 0)] := by
      rw [List.ofFn_succ, List.reverse_cons]
    have hlen : (List.ofFn fun i : Fin d => invCap C q (L i.succ)).reverse.length = d := by simp
    have hy1 : chernCap C 1 q (L 0) n (Fin.last 1) y = (invCap C q (L 0)).capOnChow C q (n - 1)
        (chowGroupCast C q (by omega) y) := by
      exact chernCap_one_eq_invCap C q (L 0) n y
    refine key.trans (hIH.trans ?_)
    -- the right-hand side
    have e := AlgebraicGeometry.iteratedChernCapOnChow_append_singleton C q
      (List.ofFn fun i : Fin d => invCap C q (L i.succ)).reverse (invCap C q (L 0))
      (n - ((d + 1 : ℕ) : ℤ)) (chowGroupCast C q (by simp) y)
      (chowGroupCast C q (by simp; ring) y) (by
        exact (chowGroupCast_heq C q _ y).trans (chowGroupCast_heq C q _ y).symm)
      (chowGroupCast C q (by simp; ring) (chernCap C 1 q (L 0) n (Fin.last 1) y))
      (by
        refine (chowGroupCast_heq C q _ _).trans ?_
        rw [hy1]
        exact capOnChow_heq C q _ (by simp; ring) ((chowGroupCast_heq C q _ y).trans
          (chowGroupCast_heq C q _ y).symm))
    refine (iteratedChernCapOnChow_heq C q _ (d₂ := n - ((d + 1 : ℕ) : ℤ)) (by simp; ring)
      (castHEq C q (by simp) (by simp; ring) (chernCap C 1 q (L 0) n (Fin.last 1) y))).trans ?_
    refine (heq_of_eq e.symm).trans ?_
    exact iteratedChernCapOnChow_heq_of_eq C q hlist.symm _
      ((chowGroupCast_heq C q _ y).trans (chowGroupCast_heq C q _ y).symm)

end KLOS.CoreProof.ChowBridge

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Wire

set_option maxSynthPendingDepth 3

/-!
# Non-linking criterion (book 8.8.2, the ratio argument)

If prime divisors `H_Z, H_W ∈ |ℚL|` cut out by sections `p₁, p₂ ∈ Γ(X, L^d)` are linked on `Z ∪ W`
then the ratio `ρ` of `p₂|_T` and `p₁|_T` has a power in `k[Z]ˣ · Γ_Z` (`Γ_Z` the finitely
generated group of `zSide_group`).  This is the second half of `LP.core`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.SLE

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

theorem ratio_mem_of_linked {n r : ℕ} (h : Hr X k f n r) {L : X.Modules} [IsInvertibleModule X L]
    (hL : IsAmple X L) {H₀ : CodimOne X} (hH₀ : InQL L H₀) (Z W : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW : IsClosed W ∧ IsIrreducible W)
    (hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ)) (hWc : GeomConn f W)
    (HZ HW : CodimOne X) (hHZsa : saOf X HZ H₀)
    (hdSigW : Disjoint (PD HW) (LP.SigmaX W ∪ (Z ∩ W))) (hirr : IsIrreducible (W ∩ PD HW))
    (hdT : Disjoint (PD HZ) (Z ∩ W))
    (Γz : Subgroup Γ(interSch Z W, ⊤)ˣ)
    (hz : ∀ (m : ℕ) (s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)), LP.zeroSet L s₁ ∩ Z = PD HZ ∩ Z →
      LP.zeroSet L s₂ ∩ Z = PD HZ ∩ Z →
      ∃ u ∈ (LP.unitsMap Z W (LP.fstI Z W)).range ⊔ Γz, LP.RatioT L Z W s₁ s₂ u)
    {d : ℕ} (hd : 0 < d) (p1 p2 : Γ(tensorPowModule X L (d : ℤ), ⊤))
    (z1 : LP.zeroSet L p1 = PD HZ) (z2 : LP.zeroSet L p2 = PD HW)
    (ρ : Γ(interSch Z W, ⊤)ˣ) (hρ : LP.RatioT L Z W p1 p2 ρ)
    (hlink : IsLinked (saOf X) Z W HZ HW) :
    ∃ N : ℕ, 0 < N ∧ ρ ^ N ∈ (LP.unitsMap Z W (LP.fstI Z W)).range ⊔ Γz := by
  haveI : IsProper f := h.np.isProper
  obtain ⟨H, hsaH, hZH, hWH⟩ := hlink
  obtain ⟨e, he, s, hs⟩ := (sa_iff_inQL h.np L hL hH₀ H).1 (saOf_trans hsaH hHZsa)
  have hT' : Disjoint (PD HW) (Z ∩ W) := hdSigW.mono_right Set.subset_union_right
  obtain ⟨d1, P1, hp1⟩ := LP.exists_isPow p1 e he
  obtain ⟨d2, P2, hp2⟩ := LP.exists_isPow p2 e he
  obtain ⟨d3, P3, hp3⟩ := LP.exists_isPow s d hd
  have e2 : d1 = d2 := by rw [hp1.degree_eq, hp2.degree_eq]
  subst e2
  have e3 : d1 = d3 := by rw [hp3.degree_eq, hp1.degree_eq]; exact Nat.mul_comm _ _
  subst e3
  have zz1 : LP.zeroSet L P1 = PD HZ := by rw [hp1.zeroSet_eq, z1]
  have zz2 : LP.zeroSet L P2 = PD HW := by rw [hp2.zeroSet_eq, z2]
  have zz3 : LP.zeroSet L P3 = PD H := by rw [hp3.zeroSet_eq]; exact hs
  obtain ⟨u1, hu1, hr13⟩ := hz d1 P1 P3 (by rw [zz1]) (by rw [zz3, hZH])
  obtain ⟨v, hv⟩ := LP.ratio_single_orbit L Z W h hL hZ hW hdim W hW
    (LP.sndI Z W) (snd_comp_eq Z W) HW hirr hdSigW d1 P2 P3
    (by rw [zz2]) (by rw [zz3, hWH])
  have hr12 := hρ.pow hp1 hp2
  have hr13' := hr12.trans hv
  have hp1T : Disjoint (LP.zeroSet L P1) (Z ∩ W) := by rw [zz1]; exact hdT
  have hu := LP.ratio_unique L hZ.1 hW.1 P1 P3 hp1T hr13 hr13'
  refine ⟨e, he, ?_⟩
  have hsnd := LP.range_snd_le_range_fst (f := f) hZ hW hWc
  have h1 := Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_sup_left (hsnd ⟨v, rfl⟩))) hu1
  convert h1 using 1
  rw [hu, inv_mul_cancel_left]

end KLOS.Link.SLE

end

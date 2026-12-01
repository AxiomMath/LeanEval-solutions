module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Wire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.Ex
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.NonLinking

set_option maxSynthPendingDepth 3

/-!
# The contradiction step of P-8.8.2 (Cases A and B)

Given a prime divisor `H_Z` cut out by `s₀`, the `Z`-side group `Γ_Z`, and a unit `ν ∈ N` none of
whose positive powers lies in `k^× · Γ_Z`, linking on `W₂` cannot determine linking on `W₁`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.SLE

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

theorem false_of_choice {n r : ℕ} [CharZero k] (h : Hr X k f n r) {L : X.Modules}
    [IsInvertibleModule X L] (hL : IsAmple X L) {H₀ : CodimOne X} (hH₀ : InQL L H₀)
    (Z W₁ W₂ : Set X)
    (hZ : IsClosed Z ∧ IsIrreducible Z) (hW₁ : IsClosed W₁ ∧ IsIrreducible W₁)
    (hW₂ : IsClosed W₂ ∧ IsIrreducible W₂) (hW₁c : GeomConn f W₁)
    (hW₁d : (2 : WithBot ℕ∞) ≤ topologicalKrullDim W₁)
    (hW₂r : (r : WithBot ℕ∞) ≤ topologicalKrullDim W₂)
    (h₁ : topologicalKrullDim (Z ∩ W₁ : Set X) = (0 : ℕ))
    (h₂ : topologicalKrullDim (Z ∩ W₂ : Set X) = (0 : ℕ)) (hsupp : Z ∩ W₁ = Z ∩ W₂)
    (S : Set X) (hSfin : S.Finite)
    (hlink : ∀ HZ HW : CodimOne X, saOf X HZ H₀ → saOf X HW H₀ → Disjoint (PD HZ) S →
      Disjoint (PD HW) S → IsIrreducible (W₂ ∩ PD HW) → IsLinked (saOf X) Z W₂ HZ HW →
      IsLinked (saOf X) Z W₁ HZ HW)
    (HZ : CodimOne X) (hHZsa : saOf X HZ H₀)
    (hdisjHZ : Disjoint (PD HZ) (S ∪ LP.SigmaX Z ∪ (Z ∩ W₁)))
    {a : ℕ} (ha : 0 < a) (s₀ : Γ(tensorPowModule X L (a : ℤ), ⊤))
    (hs₀ : LP.zeroSet L s₀ = PD HZ)
    (Γz : Subgroup Γ(interSch Z W₁, ⊤)ˣ)
    (hz : ∀ (m : ℕ) (s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)),
      LP.zeroSet L s₁ ∩ Z = PD HZ ∩ Z → LP.zeroSet L s₂ ∩ Z = PD HZ ∩ Z →
      ∃ u ∈ (LP.unitsMap Z W₁ (LP.fstI Z W₁)).range ⊔ Γz, LP.RatioT L Z W₁ s₁ s₂ u)
    (hν : ∃ ν ∈ kerUnits Z W₁ W₂, ∀ j : ℕ, 0 < j →
      ν ^ j ∉ (LP.unitsMap Z W₁ (LP.fstI Z W₁)).range ⊔ Γz) : False := by
  obtain ⟨ν, hνN, hνj⟩ := hν
  have hdT : Disjoint (PD HZ) (Z ∩ W₁) := hdisjHZ.mono_right Set.subset_union_right
  have hdS : Disjoint (PD HZ) S := hdisjHZ.mono_right
    (Set.subset_union_left.trans Set.subset_union_left)
  have hs₀T : Disjoint (LP.zeroSet L s₀) (Z ∩ W₁) := hs₀ ▸ hdT
  obtain ⟨j, d, t, p, HW, hpow, hr1, hr2, hzp, hdHW, hirr1, hirr2⟩ :=
    exists_wLift h L hL Z W₁ W₂ hZ hW₁ hW₂ hW₁d hW₂r h₁ h₂ hsupp S hSfin ha s₀ hs₀T ν hνN
  have hd : d = a * j := hpow.degree_eq
  have hd0 : 0 < d := by rw [hd]; exact Nat.mul_pos ha hpow.pos
  have hzt : LP.zeroSet L t = PD HZ := by rw [hpow.zeroSet_eq, hs₀]
  have hInZ : InQL L HZ := ⟨a, ha, s₀, hs₀⟩
  have hInW : InQL L HW := ⟨d, hd0, p, hzp⟩
  have hsaW : saOf X HW H₀ := (sa_iff_inQL h.np L hL hH₀ HW).2 hInW
  have hdSigW : Disjoint (PD HW) (LP.SigmaX W₁ ∪ (Z ∩ W₁)) :=
    Set.disjoint_left.2 fun x hx hx' => hx'.elim
      (fun h1 => Set.disjoint_left.1 hdHW hx (Or.inl (Or.inl (Or.inr h1))))
      (fun h2 => Set.disjoint_left.1 hdHW hx (Or.inr h2))
  have hdSW : Disjoint (PD HW) S :=
    Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 hdHW hx (Or.inl (Or.inl (Or.inl hx')))
  have hdZ2 : Disjoint (PD HZ) (Z ∩ W₂) := hsupp ▸ hdT
  have hdW1 : Disjoint (PD HW) (Z ∩ W₁) := hdSigW.mono_right Set.subset_union_right
  have hdW2 : Disjoint (PD HW) (Z ∩ W₂) := hsupp ▸ hdW1
  have hqZ : LP.zeroSet L t ∩ Z = PD HZ ∩ Z := by rw [hzt]
  have hqW : LP.zeroSet L p ∩ W₂ = PD HW ∩ W₂ := by rw [hzp]
  have hmemZ := LP.mem_RZ_of_unit_smul L Z W₂ hZ.1 d hd0 t HZ hqZ 1
  have hmemW := LP.mem_RW_of_unit_smul L Z W₂ hW₂.1 d hd0 p HW hqW 1
  have hres : LP.resT L Z W₂ p = LP.resT L Z W₂ t := by
    have := hr2
    unfold LP.RatioT at this
    simpa using this
  have hne : (RZ L Z W₂ HZ ∩ RW L Z W₂ HW).Nonempty := by
    refine ⟨⟨d, LP.resT L Z W₂ t⟩, by simpa [LP.unitsMap] using hmemZ, ?_⟩
    rw [← hres]
    simpa [LP.unitsMap] using hmemW
  have hlk2 := (isLinkedL_iff_sections h L hL Z W₂ hZ hW₂ h₂ HZ HW hInZ hInW hdZ2 hdW2).2 hne
  have hl2 := (isLinked_iff_isLinkedL h.np L hL hH₀ Z W₂ HZ HW hInZ hInW).2 hlk2
  have hl1 := hlink HZ HW hHZsa hsaW hdS hdSW hirr2 hl2
  obtain ⟨N, hN, hmem⟩ := ratio_mem_of_linked h hL hH₀ Z W₁ hZ hW₁ h₁ hW₁c HZ HW hHZsa hdSigW
    hirr1 hdT Γz hz hd0 t p hzt hzp ν hr1 hl1
  exact hνj N hN hmem

end KLOS.Link.SLE

end

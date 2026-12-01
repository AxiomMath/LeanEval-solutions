module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Interface
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Surface
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.HPCof

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Uncountable fields: |X| determines an ample degree function (book 6.0.1 = 6.5.10)

Proof (no Gap G15 needed, since `degreeCompatible_of_pencilFamily` is in transport form): take
`P = HP f H` (book 6.4.7: non-composite algebraic pencils with `ℚ`-Cartier fibres linearly similar
to an ample `H`), which is ample, complete and compatible on `X`; its members are algebraic by
definition, and their images under `φ` are t-pencils on `Y` (transport), hence algebraic by 6.3.5
since `l` is uncountable.  Uncountability of `k` is not needed.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS

theorem exists_degreeCompatible_of_uncountable {X Y : Scheme.{u}} {k l : Type u} [Field k]
    [Field l] {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of l)} (hX : NPVar X k f)
    (hY : NPVar Y l g) [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [IsProper f] [IsProper g] [Uncountable k] [Uncountable l]
    (d : ℕ) (hd1 : 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y) :
    ∃ (LX : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 LX)
      (LY : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 LY),
      Scheme.Modules.IsAmple X LX ∧ Scheme.Modules.IsAmple Y LY ∧
      DegreeCompatible f g d φ LX LY := by
  have halgOf : ∀ (P : Set (Set (Set (CodimOne X)))), (∀ 𝒟 ∈ P, IsAlgTPencil f 𝒟) →
      ∀ 𝒟 ∈ P, IsAlgTPencil g (TPencil.map φ 𝒟) := fun P h 𝒟 h𝒟 =>
    isAlgTPencil_of_uncountable hY _
      ((isTPencil_map_deg φ).mpr (isTPencil_algTPencil hX 𝒟 (h 𝒟 h𝒟)))
  have hdY : topologicalKrullDim Y = (d + 1 : ℕ) := by
    rw [← topologicalKrullDim_eq_of_homeomorph φ]; exact hdX
  by_cases hd2 : 2 ≤ d
  · -- dimension `≥ 3`: linear pencils in `|mH|` for an ample prime `H`; `sim_transport`
    obtain ⟨H, hH⟩ := exists_ample_prime hX d hd1 hdX
    obtain ⟨hcomp, hcompl, -⟩ := hpLin_good hX d hd1 hdX hH
    have halgX : ∀ 𝒟 ∈ HPLin f H, IsAlgTPencil f 𝒟 := fun 𝒟 h => (HPLin.mem_HP hX h).2
    exact degreeCompatible_of_pencilFamily hX hY d hd1 hdX φ (HPLin f H) ⟨hcomp, hcompl⟩
      (fun 𝒟 h𝒟 => HP.cof (HPLin.mem_HP hX h𝒟).1)
      (fun 𝒟 h𝒟 => hpLin_transport_cof hX hY d hd2 hdX φ hH h𝒟 (halgOf _ halgX 𝒟 h𝒟))
  · -- surfaces: pencils in `HP f H` whose base locus misses the (finitely many) points whose
    -- image is a singular point of `Y`
    have hd : d = 1 := by omega
    subst hd
    obtain ⟨H, -, hH⟩ := exists_isAmpleDiv_deg hX
    have halgX : ∀ 𝒟 ∈ HP f H, IsAlgTPencil f 𝒟 := by
      intro 𝒟 h
      obtain ⟨F, h1, -, h3, -⟩ := h
      exact ⟨F, h1, h3⟩
    have hcompHP : IsCompatibleFamily (HP f H) := by
      obtain ⟨L, iL, hL⟩ := HP_proportional hX 1 hd1 hdX H hH
      intro 𝒟 h𝒟 𝒟' h𝒟'
      obtain ⟨p, q, hp, hq, h1⟩ := hL 𝒟 h𝒟
      obtain ⟨p', q', hp', hq', h2⟩ := hL 𝒟' h𝒟'
      refine ⟨p' * q, p * q', Nat.mul_pos hp' hq, Nat.mul_pos hp hq', ?_⟩
      intro c hc B B' hB hB' hdisj
      have e1 := h1 B hB c hc (hdisj.mono_right Set.subset_union_left)
      have e2 := h2 B' hB' c hc (hdisj.mono_right Set.subset_union_right)
      calc ((p' * q : ℕ) : ℕ∞) * tDeg 𝒟 c = p' * ((q : ℕ∞) * tDeg 𝒟 c) := by push_cast; ring
        _ = p' * ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞) := by rw [e1]
        _ = p * ((q' : ℕ∞) * tDeg 𝒟' c) := by rw [e2]; push_cast; ring
        _ = ((p * q' : ℕ) : ℕ∞) * tDeg 𝒟' c := by push_cast; ring
    have hsing := (Surf.finite_nonReg hY (by simpa using hdY)).preimage φ.injective.injOn
    set T : Finset X := hsing.toFinset with hT
    let P' : Set (Set (Set (CodimOne X))) :=
      {𝒟 | 𝒟 ∈ HP f H ∧ ∃ B, IsTPencilWith 𝒟 B ∧ ∀ e ∈ T, e ∉ B}
    have hcompl : IsCompleteFamily P' := by
      intro Z
      obtain ⟨𝒟, h𝒟, B, hB, hGP⟩ := HP_complete hX 1 hd1 hdX H hH (Z ∪ T)
      refine ⟨𝒟, ⟨h𝒟, B, hB, fun e he heB => ?_⟩, B, hB, fun z hz => hGP z (Finset.mem_union_left _ hz)⟩
      have hG := hGP e (Finset.mem_union_right _ he)
      obtain ⟨w, hew, hwe, hw1, -⟩ := hG.2 e ⟨subset_closure rfl, heB⟩
      exact hw1 (hwe.antisymm hew).eq
    have hQX : ∀ 𝒟 ∈ P', IsQCartierPencilCof f 𝒟 := fun 𝒟 h => HP.cof h.1
    have hQY : ∀ 𝒟 ∈ P', IsQCartierPencilCof g (TPencil.map φ 𝒟) := by
      rintro 𝒟 ⟨h𝒟, B, hB, hBT⟩
      refine Surf.isQCartierPencilCof_of_surface hY _ (halgOf _ halgX 𝒟 h𝒟) (φ '' B)
        (isTPencilWith_map φ hB) ?_
      rintro _ ⟨b, hbB, rfl⟩
      by_contra hnr
      exact hBT b (hsing.mem_toFinset.mpr hnr) hbB
    exact degreeCompatible_of_pencilFamily hX hY 1 hd1 hdX φ P'
      ⟨fun 𝒟 h𝒟 𝒟' h𝒟' => hcompHP 𝒟 h𝒟.1 𝒟' h𝒟'.1, hcompl⟩ hQX hQY


end KLOS

end

module

public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords
public import CFSG.LieType.Chevalley.RootCharacterConjugation
public import CFSG.Blueprint.ChevalleyRootArtifact

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

/-- Highest root of `E6` in simple-root coordinates. -/
abbrev e6Theta : Fin 6 → ℤ := ![1, 2, 2, 3, 2, 1]

theorem isRoot_e6Theta : IsRoot TwistTag.E6.tag e6Theta := by
  refine (RootCertificate.isRoot_iff (Tag.rootCertificate_check _)).2 ⟨70, by decide, ?_⟩
  funext i
  fin_cases i <;> decide

theorem cartan_e6Theta (j : Fin 6) :
    ∑ i : Fin 6, TwistTag.E6.tag.cartan j i * e6Theta i = (![0, 1, 0, 0, 0, 0] : Fin 6 → ℤ) j := by
  fin_cases j <;> decide

theorem rootChar_cartanChar_e6Theta {K : Type} [Field K] (c : Fin TwistTag.E6.tag.rank → Kˣ) :
    rootChar (cartanChar c) e6Theta = c ⟨1, by decide⟩ := by
  change ∏ i : Fin 6, (∏ j : Fin 6, c j ^ TwistTag.E6.tag.cartan j i) ^ e6Theta i = _
  have : ∀ i : Fin 6, (∏ j : Fin 6, c j ^ TwistTag.E6.tag.cartan j i) ^ e6Theta i =
      ∏ j : Fin 6, c j ^ (TwistTag.E6.tag.cartan j i * e6Theta i) := fun i => by
    rw [← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun j _ => (zpow_mul _ _ _).symm
  simp only [this]
  rw [Finset.prod_comm]
  have h2 : ∀ j : Fin 6, ∏ i : Fin 6, c j ^ (TwistTag.E6.tag.cartan j i * e6Theta i) =
      c j ^ ((![0, 1, 0, 0, 0, 0] : Fin 6 → ℤ) j) := fun j => by
    rw [Finset.prod_zpow_eq_zpow_sum, ← cartan_e6Theta j]
  simp only [h2, Fin.prod_univ_six]
  simp
  rfl

/-- `w` is `s` on the orbit of node `1` and `1` elsewhere. -/
@[expose] def e6Single {K : Type} [Field K] {σ : K →+* K}
    (s : (orbitField TwistTag.E6 K σ ⟨3, by decide⟩)ˣ) :
    (a : Fin TwistTag.E6.foldedTag.rank) → (orbitField TwistTag.E6 K σ a)ˣ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => s
  | ⟨n + 4, h⟩ => absurd h (by change ¬ n + 4 < 4; omega)

theorem e6tw_torus_scaling {K : Type} [Field K] [Finite K] (σ : K ≃+* K) {q : ℕ} (hq : 2 ≤ q)
    (hK : Nat.card K = q ^ 2) (hσ : ∀ c, σ c = c ^ q) (lam : K) (hlam0 : lam ≠ 0)
    (hlam : σ lam = lam) :
    ∃ g ∈ graphFixedRootGroup TwistTag.E6 K σ.toRingHom, ∀ c : K,
      g * pinnedX TwistTag.E6.tag K (![1, 2, 2, 3, 2, 1] : Fin 6 → ℤ) c * g⁻¹ =
        pinnedX TwistTag.E6.tag K (![1, 2, 2, 3, 2, 1] : Fin 6 → ℤ) (lam * c) := by
  classical
  have hlmem : lam ∈ orbitField TwistTag.E6 K σ.toRingHom ⟨3, by decide⟩ := by
    rw [mem_orbitField, show (TwistTag.E6.orbit ⟨3, by decide⟩).card = 1 by decide, pow_one]
    exact hlam
  let s : (orbitField TwistTag.E6 K σ.toRingHom ⟨3, by decide⟩)ˣ :=
    Units.mk0 ⟨lam, hlmem⟩ fun h => hlam0 (congrArg Subtype.val h)
  let w := e6Single s
  have hg : ((List.finRange TwistTag.E6.foldedTag.rank).map fun a =>
        (orbitH TwistTag.E6 K σ.toRingHom a (w a) : ModGL TwistTag.E6.tag K)).prod ∈
      graphFixedRootGroup TwistTag.E6 K σ.toRingHom := by
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact orbitH_mem_graphFixedRootGroup _ _ _ _
  refine ⟨_, hg, fun c => ?_⟩
  rw [list_prod_orbitH_eq_rootDiagUnit]
  have h := rootDiagUnit_conj_pinnedX (cartanChar (compatDiag TwistTag.E6 σ.toRingHom w))
    isRoot_e6Theta c
  rw [rootChar_cartanChar_e6Theta] at h
  rw [h]
  have e : compatDiag TwistTag.E6 σ.toRingHom w ⟨1, by decide⟩ = orbitFieldUnit TwistTag.E6 σ.toRingHom s := by
    have := compatDiag_orbitMin w ⟨3, by decide⟩
    rwa [show TwistTag.E6.orbitMin ⟨3, by decide⟩ = ⟨1, by decide⟩ by decide] at this
  rw [e]
  rfl

end CFSG.Applications.LeanEval.FiveTransitive

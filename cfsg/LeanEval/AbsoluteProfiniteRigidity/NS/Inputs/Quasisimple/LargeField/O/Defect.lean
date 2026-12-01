module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Layers
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.CoverUtil

/-!
# Central defect: from a cover of `E/Z` to a cover of `E` (node `om_lf_defect`)

If `AutCover (E/Z) M` and the central kernel `Z` is absorbed by `L₀` extra twisted-commutator slots
(for any automorphisms and suitable inner corrections), then `AutCover E (M + L₀)`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open NikolovSegal.Quasisimple.LargeField.A (prodFin_append)

/-- An automorphism of `E` preserving `ker q` descends along a surjection `q`. -/
theorem exists_descend {E Q : Type*} [Group E] [Group Q] (q : E →* Q) (hq : Function.Surjective q)
    (hchar : ∀ β : MulAut E, ∀ g ∈ q.ker, β g ∈ q.ker) (β : MulAut E) :
    ∃ β' : MulAut Q, ∀ x, β' (q x) = q (β x) := by
  have hmap : q.ker.map β.toMonoidHom = q.ker := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hchar β x hx
    · intro hg
      exact ⟨β.symm g, hchar β.symm g hg, by simp⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  refine ⟨e.symm.trans ((QuotientGroup.congr q.ker q.ker β hmap).trans e), fun x => ?_⟩
  have : e.symm (q x) = (x : E ⧸ q.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  simp [this]
  rfl

theorem autCover_of_central_defect {E Q : Type*} [Group E] [Group Q] (q : E →* Q)
    (hq : Function.Surjective q) (hker : q.ker ≤ Subgroup.center E)
    (hchar : ∀ β : MulAut E, ∀ g ∈ q.ker, β g ∈ q.ker) {M L₀ : ℕ} (hQ : AutCover Q M)
    (hSS : ∀ γ : Fin L₀ → MulAut E, ∃ a : Fin L₀ → E, ∀ z ∈ q.ker, ∃ y : Fin L₀ → E,
      z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i)) :
    AutCover E (M + L₀) := by
  intro β
  choose β' hβ' using fun i : Fin M => exists_descend q hq hchar (β (Fin.castAdd L₀ i))
  obtain ⟨ab, hab⟩ := hQ β'
  choose ac hac using fun i => hq (ab i)
  obtain ⟨a', ha'⟩ := hSS (fun j => β (Fin.natAdd M j))
  refine ⟨Fin.append ac a', fun g => ?_⟩
  obtain ⟨xb, hxb⟩ := hab (q g)
  choose xt hxt using fun i => hq (xb i)
  set P : E := prodFin fun i : Fin M => twComm (β (Fin.castAdd L₀ i) * MulAut.conj (ac i)) (xt i)
    with hP
  have hqP : q P = q g := by
    rw [hxb, hP]
    simp only [prodFin, map_list_prod, List.map_ofFn, Function.comp_def]
    congr 1
    congr 1
    funext i
    simp only [twComm, map_mul, map_inv, MulAut.mul_apply, MulAut.conj_apply, hxt, hac]
    rw [← hac i, ← hxt i, hβ' i, hβ' i]
  have hz : P⁻¹ * g ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hqP, inv_mul_cancel]
  obtain ⟨y, hy⟩ := ha' _ hz
  refine ⟨Fin.append xt y, ?_⟩
  have hfun : (fun i : Fin (M + L₀) => twComm (β i * MulAut.conj (Fin.append ac a' i))
      (Fin.append xt y i)) = Fin.append
      (fun i : Fin M => twComm (β (Fin.castAdd L₀ i) * MulAut.conj (ac i)) (xt i))
      (fun j : Fin L₀ => twComm (β (Fin.natAdd M j) * MulAut.conj (a' j)) (y j)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [hfun, prodFin_append, ← hP, ← hy]
  simp

end NikolovSegal.Quasisimple.LargeField.O

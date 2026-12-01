module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.PartnerFpf
public import LeanEval.Ore.Lie.ExcResidue.F4Four.Theta
public import LeanEval.Ore.Lie.ExcResidue.F4Four.Layers

/-!
# F4(4), piece (c) instantiated: the source and its two partners are fixed-point-free

For a source `x = elt w ((e A₃, e A₂), n)` with a `GF4` certificate: `π x` is fixed-point-free on `U⁻`
(and on `U`), the plain partner `π x⁻¹` on `U`, and the θ-partner `π (θ x⁻¹) = ω (π x)⁻¹ ω⁻¹` on `U`
(by `partner_true_fpf`).  `hreal` is the statement of `real_F4four` for `ω = ṅ_{omegaWord}`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue

theorem SrcCert.fpf_partners {l3 : List (Fin 3 × Fin 3 × GF4)} {l2 : List (Fin 2 × Fin 2 × GF4)} {n : ℕ}
    (C : SrcCert l3 l2 n) {K : Type} [Field K] [Finite K] [CharP K 2] (e : GF4 ≃+* K)
    (A3 : Matrix.SpecialLinearGroup (Fin 3) GF4) (A2 : Matrix.SpecialLinearGroup (Fin 2) GF4)
    (hA3 : twProdC GF4 2 l3 = A3) (hA2 : twProdC GF4 1 l2 = A2)
    {π : LSub (Units.map (e : GF4 →+* K).toMonoidHom wG) →* ModGL Tag.F4 K}
    (hπ : TwoHomSpec nodeF4A2 nodeF4A1
      (π.comp (incG1L (Units.map (e : GF4 →+* K).toMonoidHom wG))))
    (hz : π ⟨zD (Units.map (e : GF4 →+* K).toMonoidHom wG), Subgroup.subset_closure (Or.inr rfl)⟩ =
      torusElt Tag.F4 K 2 (Units.map (e : GF4 →+* K).toMonoidHom wG))
    (hπL : ∀ c, π c ∈ parabolicLevi Tag.F4 K J4)
    (hreal : ∀ c : LSub (Units.map (e : GF4 →+* K).toMonoidHom wG),
      ∃ h : theta (c : Amb K) ∈ LSub (Units.map (e : GF4 →+* K).toMonoidHom wG),
        nWord Tag.F4 K omegaWord * π c * (nWord Tag.F4 K omegaWord)⁻¹ = π ⟨theta (c : Amb K), h⟩) :
    let x : LSub (Units.map (e : GF4 →+* K).toMonoidHom wG) :=
      ⟨elt (Units.map (e : GF4 →+* K).toMonoidHom wG)
        ((Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A3,
          Matrix.SpecialLinearGroup.map (e : GF4 →+* K) A2), n), elt_mem _ _⟩
    (∀ y ∈ oppRadical Tag.F4 K J4, π x * y = y * π x → y = 1) ∧
    (∀ y ∈ parabolicRadical Tag.F4 K J4, π x * y = y * π x → y = 1) ∧
    (∀ y ∈ parabolicRadical Tag.F4 K J4, π (x⁻¹) * y = y * π (x⁻¹) → y = 1) ∧
    (∀ (h : theta ((x⁻¹ : LSub (Units.map (e : GF4 →+* K).toMonoidHom wG)) : Amb K) ∈
        LSub (Units.map (e : GF4 →+* K).toMonoidHom wG)),
      ∀ y ∈ parabolicRadical Tag.F4 K J4,
        π ⟨theta ((x⁻¹ : LSub (Units.map (e : GF4 →+* K).toMonoidHom wG)) : Amb K), h⟩ * y =
          y * π ⟨theta ((x⁻¹ : LSub (Units.map (e : GF4 →+* K).toMonoidHom wG)) : Amb K), h⟩ → y = 1) := by
  intro x
  obtain ⟨hrad, hopp⟩ := C.fpf_elt e A3 A2 hA3 hA2 hπ hz hπL
  refine ⟨hopp, hrad, ?_, ?_⟩
  · rw [map_inv]
    exact partner_false_fpf _ (π x) hrad
  · intro h y hy hcomm
    obtain ⟨h', hω⟩ := hreal (x⁻¹)
    have hh : (⟨theta ((x⁻¹ : LSub _) : Amb K), h⟩ : LSub _) = ⟨theta ((x⁻¹ : LSub _) : Amb K), h'⟩ := rfl
    rw [hh, ← hω, map_inv] at hcomm
    exact partner_true_fpf (π x) hopp y hy hcomm

end CFSG.LeanEval.Ore.ExcResidue.F4Four

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.G.IrredLiftAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.SimProofs.Topo
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# Core of `exists_irreducible_lift` (GB): Bertini II on `V = k·t + H⁰(I_W ⊗ N)`

For an invertible module `N`, a closed subscheme `W ⊇ ⋃ closure {c i}` of codimension-one points
`c i` such that the sections of `N` vanishing on `W` generate `N` off `W` and have image dimension
`≥ 2`, and a section `t` of `N` not vanishing at the `c i` and at the finite set `Sg`, we find a
section `t'` with the same zero scheme on every `closure {c i}`, irreducible zero locus and
`Z(t') ∩ Sg = ∅`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample Stacks.Chow KLOS.Bertini Order

universe u

namespace KLOS.GProofs.IrredLift

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem imageDimGE_mono [IrreducibleSpace X] {N : X.Modules} {r : ℕ} {V V' : LinSys f N}
    (hle : V ≤ V') (h : ImageDimGE r V) : ImageDimGE r V' := by
  obtain ⟨t, ht, hgen, U, hU, s, hs, g, hg, hind⟩ := h
  exact ⟨t, hle ht, hgen, U, hU, s, fun i => hle (hs i), g, hg, hind⟩

/-- **Core of (GB).** See the module docstring. -/
theorem core_bertini [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] [CharZero k]
    (N : X.Modules) [IsInvertibleModule X N]
    [FiniteDimensional k (Stacks.Bertini.globalSections k f N)]
    (W : X.IdealSheafData) {ι : Type} [Finite ι] [Nonempty ι] (c : ι → X)
    (hcod : ∀ i, coheight (c i) = 1)
    (hW : ∀ i, W ≤ integralComponentAt (c i))
    (hWs : (W.support : Set X) = ⋃ i, closure {c i})
    (hgen : ∀ x : X, x ∉ (W.support : Set X) → ∃ s ∈ Vvan f W N, x ∉ KLOS.Bertini.zeroLocus N s)
    (hdim : ImageDimGE 2 (Vvan f W N))
    (Sg : Set X) (hSg : Sg.Finite)
    (t : Γ(N, ⊤)) (hct : ∀ i, c i ∉ KLOS.Bertini.zeroLocus N t)
    (hSgt : ∀ x ∈ Sg, x ∉ KLOS.Bertini.zeroLocus N t) :
    ∃ t' : Γ(N, ⊤),
      (∀ i, (zeroSchemeOfSection X N t').comap (integralComponentAt (c i)).subschemeι =
        (zeroSchemeOfSection X N t).comap (integralComponentAt (c i)).subschemeι) ∧
      IsIrreducible (KLOS.Bertini.zeroLocus N t') ∧
      ∀ x ∈ Sg, x ∉ KLOS.Bertini.zeroLocus N t' := by
  classical
  haveI : Infinite k := CharZero.infinite k
  let T : Stacks.Bertini.globalSections k f N := t
  let V : LinSys f N := Submodule.span k {T} ⊔ Vvan f W N
  have hTV : T ∈ V := Submodule.mem_sup_left (Submodule.mem_span_singleton_self T)
  have hVvan : Vvan f W N ≤ V := le_sup_right
  obtain ⟨i0⟩ := ‹Nonempty ι›
  -- mobility
  have hmob : IsMobile V := by
    intro y
    by_cases hy : y.1 ∈ (W.support : Set X)
    · rw [hWs] at hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
      have hyi : y.1 = c i :=
        KLOS.Lsim.eq_of_mem_closure_codimOne (hcod i) y.2 hi
      exact ⟨T, hTV, hyi ▸ hct i⟩
    · obtain ⟨s, hs, hsy⟩ := hgen y.1 hy
      exact ⟨s, hVvan hs, hsy⟩
  have hB := bertini_irreducible f V hmob (imageDimGE_mono hVvan hdim)
  -- T is not in `Vvan`
  have hTnot : T ∉ Vvan f W N := fun h => by
    have hc : c i0 ∈ (W.support : Set X) := by
      rw [hWs]; exact Set.mem_iUnion.2 ⟨i0, subset_closure rfl⟩
    exact hct i0 (support_subset_zeroLocus_of_mem_Vvan N W T h hc)
  let Vv : Submodule k V := (Vvan f W N).comap V.subtype
  have hTVv : (⟨T, hTV⟩ : V) ∉ Vv := hTnot
  obtain ⟨φ, hφT, hφK⟩ := Submodule.exists_le_ker_of_notMem hTVv
  have hφ0 : φ ≠ 0 := fun h => hφT (by simp [h])
  have hC2 := isGeneral_linear_ne_zero φ hφ0
  haveI : Finite Sg := hSg.to_subtype
  have hC3 : IsGeneral (k := k) (V := V) (fun s => ∀ x : Sg, (x : X) ∉ KLOS.Bertini.zeroLocus N (sec s)) :=
    IsGeneral.forall_finite fun x =>
      isGeneral_notMem_zeroLocus N V ⟨T, hTV⟩ x (hSgt x x.2)
  obtain ⟨s, ⟨hs1', hs2'⟩, hs3⟩ := ((hB.and hC2).and hC3).exists
  -- decompose
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 s.2
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hsa : s = a • (⟨T, hTV⟩ : V) + ⟨z, hVvan hz⟩ := Subtype.ext hyz.symm
  have hzV : (⟨z, hVvan hz⟩ : V) ∈ Vv := hz
  have ha : a ≠ 0 := by
    intro ha0
    apply hs2'
    rw [hsa, ha0, zero_smul, zero_add]
    exact hφK hzV
  let u : Stacks.Bertini.globalSections k f N := a⁻¹ • z
  have hu : u ∈ Vvan f W N := Submodule.smul_mem _ _ hz
  have hs_eq : a⁻¹ • (s : Stacks.Bertini.globalSections k f N) = T + u := by
    rw [← hyz]
    simp [u, smul_add, smul_smul, inv_mul_cancel₀ ha]
  have hloc : KLOS.Bertini.zeroLocus N (KLOS.Link.Lift.secA (f := f)
      (a⁻¹ • (s : Stacks.Bertini.globalSections k f N))) = locus s :=
    KLOS.Link.Lift.zeroLocus_smul (f := f) N a⁻¹ (inv_ne_zero ha) s
  refine ⟨KLOS.Link.Lift.secA (f := f) (a⁻¹ • (s : Stacks.Bertini.globalSections k f N)), ?_, ?_, ?_⟩
  · intro i
    haveI hinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N :=
      (inferInstance : IsInvertibleModule X N)
    show (Stacks.Divisors.zeroScheme X N _).comap _ = (Stacks.Divisors.zeroScheme X N t).comap _
    rw [← Stacks.Divisors.zeroScheme_pullback, ← Stacks.Divisors.zeroScheme_pullback]
    have h0 : pullbackGlobalSections (integralComponentAt (c i)).subschemeι N
        (KLOS.Link.Lift.secA (f := f) u) = 0 := by
      rw [Stacks.Divisors.pullbackGlobalSections_eq_zero_iff_le_ker,
        Scheme.IdealSheafData.ker_subschemeι]
      exact ((mem_Vvan_iff_le N W u).1 hu).trans (hW i)
    have : KLOS.Link.Lift.secA (f := f) (a⁻¹ • (s : Stacks.Bertini.globalSections k f N)) =
        t + KLOS.Link.Lift.secA (f := f) u := by rw [hs_eq]; rfl
    rw [this, map_add, h0, add_zero]
  · rw [hloc]; exact hs1'
  · intro x hx
    rw [hloc]
    exact hs3 ⟨x, hx⟩

end KLOS.GProofs.IrredLift

end

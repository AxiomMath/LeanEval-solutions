module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Setup
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

set_option maxSynthPendingDepth 3

/-!
# S4 (4a, algebra of zero schemes)

If `s = a • t` on `U`, `t` nowhere zero on `U` and `s` nowhere zero off `U`, then `Z(s) ⊆ U`
and `Z(s)` is cut out by `a` inside `U`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}}

/-- The zero scheme of a nowhere-vanishing section has unit ideal on an affine open inside the
nonvanishing locus. -/
theorem zeroScheme_ideal_eq_top {N : C.Modules}
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] (t : Γ(N, ⊤))
    (W : C.affineOpens) (hW : (W.1 : Set C) ⊆ Stacks.Ample.nonvanishingLocus N t) :
    (Stacks.Chow.zeroSchemeOfSection C N t).ideal W = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  set Z := Stacks.Chow.zeroSchemeOfSection C N t with hZ
  have hp : (⟨𝔪, h𝔪.isPrime⟩ : PrimeSpectrum Γ(C, W.1)) ∈
      PrimeSpectrum.zeroLocus (Z.ideal W : Set Γ(C, W.1)) := fun f hf => hle hf
  have hx : W.2.fromSpec ⟨𝔪, h𝔪.isPrime⟩ ∈ C.zeroLocus (U := W.1) (Z.ideal W : Set Γ(C, W.1)) ∩ W.1 := by
    rw [← W.2.fromSpec_image_zeroLocus]
    exact ⟨_, hp, rfl⟩
  have hxW : W.2.fromSpec ⟨𝔪, h𝔪.isPrime⟩ ∈ W.1 := hx.2
  have hsupp : W.2.fromSpec ⟨𝔪, h𝔪.isPrime⟩ ∈ Z.supportSet := by
    rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support,
      Scheme.IdealSheafData.mem_support_iff_of_mem (U := W) hxW]
    exact hx.1
  have hnv := hW hxW
  rw [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme] at hnv
  exact hnv hsupp

/-- The ideal of the zero scheme of `s = a • t` on an affine open where `t` does not vanish. -/
theorem zeroScheme_ideal_of_smul {N : C.Modules}
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] (s t : Γ(N, ⊤))
    (W : C.affineOpens) (hW : (W.1 : Set C) ⊆ Stacks.Ample.nonvanishingLocus N t)
    (a : Γ(C, W.1))
    (hst : N.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op s =
      a • N.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op t) :
    (Stacks.Chow.zeroSchemeOfSection C N s).ideal W = Ideal.span {a} := by
  have hs : (Stacks.Chow.zeroSchemeOfSection C N s).ideal W =
      Ideal.span {b : Γ(C, W.1) | ∃ φ : Γ(N, W.1) →ₗ[Γ(C, W.1)] Γ(C, W.1),
        b = φ (N.presheaf.map (homOfLE le_top).op s)} :=
    Stacks.Divisors.zeroScheme_ideal C N s W
  have ht : (Stacks.Chow.zeroSchemeOfSection C N t).ideal W =
      Ideal.span {b : Γ(C, W.1) | ∃ φ : Γ(N, W.1) →ₗ[Γ(C, W.1)] Γ(C, W.1),
        b = φ (N.presheaf.map (homOfLE le_top).op t)} :=
    Stacks.Divisors.zeroScheme_ideal C N t W
  have htop := zeroScheme_ideal_eq_top t W hW
  rw [ht] at htop
  rw [hs]
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨φ, rfl⟩
    rw [hst, map_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (1 : Γ(C, W.1)) ∈ Ideal.span {b : Γ(C, W.1) | ∃ φ : Γ(N, W.1) →ₗ[Γ(C, W.1)] Γ(C, W.1),
        b = φ (N.presheaf.map (homOfLE le_top).op t)} := htop ▸ Submodule.mem_top
    have h2 : a * 1 ∈ Ideal.span {b : Γ(C, W.1) | ∃ φ : Γ(N, W.1) →ₗ[Γ(C, W.1)] Γ(C, W.1),
        b = φ (N.presheaf.map (homOfLE le_top).op s)} := by
      refine Submodule.span_induction (p := fun x _ => a * x ∈ _) ?_ ?_ ?_ ?_ h1
      · rintro _ ⟨φ, rfl⟩
        refine Ideal.subset_span ⟨φ, ?_⟩
        rw [hst, map_smul, smul_eq_mul]
      · simp
      · intro x y _ _ hx hy
        rw [mul_add]; exact Ideal.add_mem _ hx hy
      · intro c x _ hx
        rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
    simpa using h2

/-- The support of the zero scheme of a section nonvanishing off `U` lies in `U`. -/
theorem support_zeroScheme_subset {N : C.Modules}
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] (s : Γ(N, ⊤)) (U : C.Opens)
    (hout : ∀ x, x ∉ U → x ∈ Stacks.Ample.nonvanishingLocus N s) :
    ((Stacks.Chow.zeroSchemeOfSection C N s).support : Set C) ⊆ U := by
  intro x hx
  by_contra hxU
  have := hout x hxU
  rw [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme] at this
  exact this (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.2 hx)

/-- (4a-i) The zero scheme of `s` where `s = a • t` on `U`, `t` nowhere zero on `U`, `s` nowhere
zero off `U`: `Z(s) ⊆ U` and `Z(s) ∩ U = V(a)`. -/
theorem zeroScheme_of_local {N : C.Modules}
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] (s t : Γ(N, ⊤)) (U : C.Opens)
    (a : Γ(C, U))
    (hU : (U : Set C) ⊆ Stacks.Ample.nonvanishingLocus N t)
    (hres : N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s =
      a • N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t)
    (hout : ∀ x, x ∉ U → x ∈ Stacks.Ample.nonvanishingLocus N s) :
    ((Stacks.Chow.zeroSchemeOfSection C N s).support : Set C) ⊆ U ∧
      ∀ (W : C.affineOpens) (hW : W.1 ≤ U),
        (Stacks.Chow.zeroSchemeOfSection C N s).ideal W =
          Ideal.span {C.presheaf.map (homOfLE hW).op a} := by
  refine ⟨support_zeroScheme_subset s U hout, fun W hW => ?_⟩
  refine zeroScheme_ideal_of_smul s t W (fun x hx => hU (hW hx)) _ ?_
  have h1 := congrArg (fun z => N.presheaf.map (homOfLE hW).op z) hres
  have e1 : ∀ z : Γ(N, ⊤), N.presheaf.map (homOfLE hW).op (N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op z) =
      N.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op z := fun z => by
    exact (PresheafOfModules.map_comp_apply N.val (homOfLE (le_top : U ≤ ⊤)).op (homOfLE hW).op z).symm
  have h2 := PresheafOfModules.map_smul N.val (homOfLE hW).op a
    (N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t)
  simp only at h1
  rw [e1] at h1
  exact h1.trans (h2.trans (congrArg _ (e1 t)))

end KLOS.S893

end

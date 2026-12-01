module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Sections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External

set_option maxSynthPendingDepth 3

/-!
# External inputs of cluster L-link (all now proved elsewhere)

Each statement is a genuine mathematical statement from another cluster, stated in the language of
this cluster (`Link/Defs.lean`, `Link/Sections.lean`).  B-lead should reconcile them with the
statements actually produced by the other clusters.

* `sa_iff_inQL`, `exists_ample_inQL`, `saOf_trans`, `saOf_symm` — **cluster L-sim** (book 8.1.1,
  8.5.x): the class of an ample prime divisor `H₀` for `~sa` is `|ℚL|_irr` for `L = 𝒪(mH₀)`.
* `exists_inQL_avoiding`, `exists_saSelf`, `lisci_geomConnected` — **cluster Bertini**
  (book 10.1.16, 10.2.3).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

theorem isPrincipal_zsmul {D : Div X} (h : IsPrincipal X D) (c : ℤ) : IsPrincipal X (c • D) := by
  induction c using Int.induction_on with
  | zero => simpa using IsPrincipal.zero
  | succ n ih => rw [add_smul, one_smul]; exact ih.add h
  | pred n ih => rw [sub_smul, one_smul]; exact ih.sub h

theorem linEquiv_zsmul (c : ℤ) {D D' : Div X} (h : LinEquiv X D D') :
    LinEquiv X (c • D) (c • D') := by
  unfold LinEquiv at h ⊢
  rw [← smul_sub]; exact isPrincipal_zsmul h c

/-- `~sa` is symmetric (cluster L-sim). -/
theorem saOf_symm {x y : CodimOne X} (h : saOf X x y) : saOf X y x :=
  ⟨h.2.1, h.1, let ⟨m₁, m₂, h₁, h₂, he⟩ := h.2.2; ⟨m₂, m₁, h₂, h₁, he.symm⟩⟩

/-- `~sa` is transitive (cluster L-sim). -/
theorem saOf_trans {x y z : CodimOne X} (h : saOf X x y) (h' : saOf X y z) : saOf X x z :=
  ⟨h.1, h'.2.1, by
    obtain ⟨m₁, m₂, h₁, h₂, he⟩ := h.2.2
    obtain ⟨m₃, m₄, h₃, h₄, he'⟩ := h'.2.2
    refine ⟨m₃ * m₁, m₂ * m₄, mul_ne_zero h₃ h₁, mul_ne_zero h₂ h₄, ?_⟩
    have e1 : LinEquiv X ((m₃ * m₁) • primeDiv x) ((m₃ * m₂) • primeDiv y) := by
      rw [mul_smul, mul_smul]; exact linEquiv_zsmul m₃ he
    have e2 : LinEquiv X ((m₂ * m₃) • primeDiv y) ((m₂ * m₄) • primeDiv z) := by
      rw [mul_smul, mul_smul]; exact linEquiv_zsmul m₂ he'
    rw [mul_comm m₂ m₃] at e2
    exact e1.trans e2⟩

-- B-recon: `exists_ample_inQL` moved (and proved) in `Linkage/Link/SimBridge.lean`: importing L-sim's
-- `Recog` here would slow down instance search in `Link/ResidueProofs/*`.

/-- **Existence of an ample prime divisor** (Bertini + projectivity; cluster Bertini / L-sim). -/
theorem exists_saSelf {n r : ℕ} (h : Hr X k f n r) : ∃ H₀ : CodimOne X, saOf X H₀ H₀ := by
  haveI := h.np.isProper
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by have := h.lt; omega⟩
  have hd : 1 ≤ d := by have := h.lt; omega
  obtain ⟨H, hH⟩ := exists_ample_prime h.np d hd h.dim
  exact ⟨H, hH, hH, ⟨1, 1, one_ne_zero, one_ne_zero, LinEquiv.refl _⟩⟩

/-- `W` is geometrically connected: `k[W] = Γ(W, 𝒪_W) = k` (for integral `W` in characteristic
`0` this is equivalent to geometric connectedness). -/
def GeomConn (f : X ⟶ Spec (.of k)) (W : Set X) : Prop :=
  letI := gammaAlg (redSubι W ≫ f)
  Function.Bijective (algebraMap k Γ(redSub W, ⊤))

end Link

end KLOS

end

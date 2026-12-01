module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Conn.Hartshorne

set_option maxSynthPendingDepth 3

/-!
# Topological bookkeeping for connectedness in dimension `c`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Bertini.Conn

theorem IsConnectedInDim.mono {Y : Scheme.{u}} {c c' : ℕ} (h : c' ≤ c)
    (hY : IsConnectedInDim Y c) : IsConnectedInDim Y c' :=
  fun T hT hd => hY T hT (lt_of_lt_of_le hd (by exact_mod_cast h))

theorem IsConnectedInDim.connectedSpace {Y : Scheme.{u}} {c : ℕ}
    (hY : IsConnectedInDim Y c) : ConnectedSpace Y := by
  have h := hY ∅ isClosed_empty (by
    rw [(topologicalKrullDim_eq_bot_iff_isEmpty _).2 (by infer_instance)]
    exact WithBot.bot_lt_coe _)
  rw [Set.compl_empty] at h
  exact (Homeomorph.Set.univ Y).surjective.connectedSpace (Homeomorph.Set.univ Y).continuous

/-- A homeomorphism maps irreducible components to irreducible components. -/
theorem image_mem_irreducibleComponents_homeo {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) {C : Set A} (hC : C ∈ irreducibleComponents A) :
    e '' C ∈ irreducibleComponents B := by
  refine ⟨hC.1.image e e.continuous.continuousOn, fun D hD hle => ?_⟩
  have hD' : IsIrreducible (e ⁻¹' D) := by
    have := hD.image e.symm e.symm.continuous.continuousOn
    rwa [← Homeomorph.preimage_symm] at this
  have h2 := hC.2 hD' (fun x hx => hle ⟨x, hx, rfl⟩)
  intro y hy
  exact ⟨e.symm y, h2 (by simpa using hy), by simp⟩

theorem IsConnectedInDim.of_homeo {A B : Scheme.{u}} (e : A ≃ₜ B) {c : ℕ}
    (h : IsConnectedInDim A c) : IsConnectedInDim B c := by
  intro T hT hd
  have hT' : IsClosed (e.symm '' T) := e.symm.isClosedMap _ hT
  have hdim : topologicalKrullDim (e.symm '' T) = topologicalKrullDim T :=
    (IsHomeomorph.topologicalKrullDim_eq _ (e.symm.image T).symm.isHomeomorph)
  have := h (e.symm '' T) hT' (by rw [hdim]; exact hd)
  have hc : ((e.symm '' T)ᶜ : Set A) = e ⁻¹' Tᶜ := by
    ext x; simp [Set.mem_image]
    constructor
    · intro h1; intro hx; exact h1 _ hx (by simp)
    · intro h1 y hy hxy; apply h1; rw [← hxy]; simpa using hy
  rw [hc] at this
  exact (e.surjective.restrictPreimage Tᶜ).connectedSpace e.continuous.restrictPreimage

/-- `Y` has all irreducible components of dimension `m`. -/
def IsEquidimOfDim (Y : Scheme.{u}) (m : ℕ) : Prop :=
  ∀ C ∈ irreducibleComponents Y, topologicalKrullDim C = m

theorem IsEquidimOfDim.of_homeo {A B : Scheme.{u}} (e : A ≃ₜ B) {m : ℕ}
    (h : IsEquidimOfDim A m) : IsEquidimOfDim B m := by
  intro C hC
  have h1 := image_mem_irreducibleComponents_homeo e.symm hC
  have := h _ h1
  rw [← this]
  exact IsHomeomorph.topologicalKrullDim_eq _ (e.symm.image C).isHomeomorph

/-- The underlying space of the subscheme of an ideal sheaf is its support. -/
def idealSheafHomeo {X : Scheme.{u}} (Z : Scheme.IdealSheafData X) : Z.subscheme ≃ₜ Z.support :=
  (IsClosedImmersion.isClosedEmbedding Z.subschemeι).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (Scheme.IdealSheafData.range_subschemeι Z))

/-- Subschemes with the same support are homeomorphic. -/
def idealSheafHomeoOfSupport {X : Scheme.{u}} {Z₁ Z₂ : Scheme.IdealSheafData X}
    (h : Z₁.support = Z₂.support) : Z₁.subscheme ≃ₜ Z₂.subscheme :=
  (idealSheafHomeo Z₁).trans ((Homeomorph.setCongr (congrArg (fun S : TopologicalSpace.Closeds X => (S : Set X)) h)).trans (idealSheafHomeo Z₂).symm)

/-- An irreducible space of dimension `n` is connected in dimension `n`. -/
theorem isConnectedInDim_of_irreducible (Y : Scheme.{u}) [IrreducibleSpace Y] {n : ℕ}
    (hn : topologicalKrullDim Y = n) : IsConnectedInDim Y n := by
  intro T hT hd
  have hne : (Tᶜ : Set Y).Nonempty := by
    rw [Set.nonempty_compl]
    intro huniv
    subst huniv
    rw [IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Y).isHomeomorph, hn] at hd
    exact lt_irrefl _ hd
  have hopen : IsOpen (Tᶜ : Set Y) := hT.isOpen_compl
  have hirr : IsPreirreducible (Tᶜ : Set Y) :=
    (IrreducibleSpace.isIrreducible_univ Y).2.open_subset hopen (Set.subset_univ _)
  haveI := Subtype.irreducibleSpace (⟨hne, hirr⟩ : IsIrreducible (Tᶜ : Set Y))
  infer_instance

end KLOS.Bertini.Conn

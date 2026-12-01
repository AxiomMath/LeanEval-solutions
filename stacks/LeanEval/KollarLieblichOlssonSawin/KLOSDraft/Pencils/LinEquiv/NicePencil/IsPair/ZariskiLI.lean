module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiIndep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiTuple

set_option maxSynthPendingDepth 3

/-!
# A nonempty Zariski-open set of independent pairs

If a finite-dimensional space `V` contains two independent vectors, then `V × V` contains a nonempty
Zariski-open set of independent pairs `(s, t)`.  (The open set is the preimage of the open set of
independent `dim V`-frames under the affine map `(s, t) ↦ (s, t, b₂, …, b_{N-1})`.)
-/

@[expose] public noncomputable section

namespace KLOS.NicePencil.IsPairProof

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem exists_open_linearIndependent_pair (h : ∃ s t : V, LinearIndependent k ![s, t]) :
    ∃ W : Set (V × V), IsZariskiOpen (k := k) W ∧ W.Nonempty ∧
      ∀ p ∈ W, LinearIndependent k ![p.1, p.2] := by
  classical
  obtain ⟨s₀, t₀, h₀⟩ := h
  have h2 : 2 ≤ Module.finrank k V := by
    have := h₀.fintype_card_le_finrank
    simpa using this
  set N := Module.finrank k V with hN
  have hn : 0 < N := by omega
  let b0 : Module.Basis (Fin N) k V := Module.finBasis k V
  let A : V × V →ₗ[k] (Fin N → V) := LinearMap.pi fun i =>
    if i.val = 0 then LinearMap.fst k V V else if i.val = 1 then LinearMap.snd k V V else 0
  let c0 : Fin N → V := fun i => if 2 ≤ i.val then b0 i else 0
  let Ψ : V × V → Fin N → V := fun x i => A x i + c0 i
  have hΨ : ∀ x : V × V, ∀ i : Fin N, A x + c0 = fun i =>
      if i.val = 0 then x.1 else if i.val = 1 then x.2 else b0 i := by
    intro x i
    funext j
    by_cases h0 : j.val = 0
    · simp [A, c0, h0]
    by_cases h1 : j.val = 1
    · simp [A, c0, h1]
    · have : 2 ≤ j.val := by omega
      simp [A, c0, h0, h1, this]
  refine ⟨{x : V × V | A x + c0 ∈ {y : Fin N → V | LinearIndependent k y}},
    IsZariskiOpen.preimage_affine (isZariskiOpen_linearIndependent hn) A c0, ?_, ?_⟩
  · refine ⟨(b0 ⟨0, hn⟩, b0 ⟨1, by omega⟩), ?_⟩
    show LinearIndependent k (A (b0 ⟨0, hn⟩, b0 ⟨1, by omega⟩) + c0)
    rw [hΨ _ ⟨0, hn⟩]
    convert b0.linearIndependent using 1
    funext j
    by_cases h0 : j.val = 0
    · have : j = ⟨0, hn⟩ := Fin.ext h0
      simp [h0, this]
    by_cases h1 : j.val = 1
    · have : j = ⟨1, by omega⟩ := Fin.ext h1
      simp [h0, h1, this]
    · simp [h0, h1]
  · intro x hx
    have hx' : LinearIndependent k (fun i : Fin N =>
        if i.val = 0 then x.1 else if i.val = 1 then x.2 else b0 i) := by
      have := hx
      simp only [Set.mem_setOf_eq] at this
      rwa [hΨ x ⟨0, hn⟩] at this
    let g : Fin 2 → Fin N := fun i => ⟨i.val, by omega⟩
    have hg : Function.Injective g := fun a b hab => Fin.ext (by simpa [g] using congrArg Fin.val hab)
    have := hx'.comp g hg
    convert this using 1
    funext i
    fin_cases i <;> simp [g]

end KLOS.NicePencil.IsPairProof

end

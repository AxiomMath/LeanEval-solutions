module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Glue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Serre

set_option maxSynthPendingDepth 3

/-!
# Gluing step for the ample criterion

Gluing step in the recognition part (`RecogProofs`) of the ample criterion: given an ample invertible
module `L` on an `NPVar` and a section of `L^m`, one can prescribe the vanishing behaviour at two distinct
closed points `p, q` outside a closed set `D` by passing to a tensor power (see `Lift/Glue`, `Lift/Serre`).

## Main results
* `KLOS.Lsim.subsingleton_sections_of_isEmpty` : modules over an empty scheme have subsingleton sections.
* `KLOS.Lsim.nonvanishing_cast` : transport of a section along `a = b` in tensor powers.
* `KLOS.Lsim.exists_prescribed_tensor` : gluing step in `tensorPowModule` language.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Lsim

open KLOS.Link KLOS.Link.Lift

theorem subsingleton_sections_of_isEmpty {T : Scheme.{u}} [IsEmpty T] (M : T.Modules) :
    Subsingleton Γ(M, ⊤) := by
  have : Subsingleton Γ(T, ⊤) := inferInstance
  refine ⟨fun a b => ?_⟩
  have h : (1 : Γ(T, ⊤)) = 0 := Subsingleton.elim _ _
  calc a = (1 : Γ(T, ⊤)) • a := (one_smul _ _).symm
    _ = (0 : Γ(T, ⊤)) • a := by rw [h]
    _ = (1 : Γ(T, ⊤)) • b := by rw [zero_smul, h, zero_smul]
    _ = b := one_smul _ _


variable {X : Scheme.{u}} in
theorem nonvanishing_cast {a b : ℕ} (h : a = b) (L : X.Modules) [IsInvertibleModule X L]
    (t : Γ(tensorPowModule X L a, ⊤)) :
    ∃ t' : Γ(tensorPowModule X L b, ⊤),
      Stacks.Ample.nonvanishingLocus _ t' = Stacks.Ample.nonvanishingLocus _ t := by
  subst h; exact ⟨t, rfl⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-- Gluing step in `tensorPowModule` language. -/
theorem exists_prescribed_tensor (hX : NPVar X k f) (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsAmple X L) {m : ℕ} (hm : 0 < m) (s : Γ(tensorPowModule X L m, ⊤)) (D : Set X)
    (hD : IsClosed D) (p q : X) (hp : IsClosed ({p} : Set X)) (hq : IsClosed ({q} : Set X))
    (hpq : p ≠ q) (hpD : p ∉ D) (hqD : q ∉ D) :
    ∃ (M : ℕ) (t : Γ(tensorPowModule X L M, ⊤)), 0 < M ∧
      (Stacks.Ample.nonvanishingLocus _ t)ᶜ ∩ D = (Stacks.Ample.nonvanishingLocus _ s)ᶜ ∩ D ∧
      p ∈ Stacks.Ample.nonvanishingLocus _ t ∧ q ∉ Stacks.Ample.nonvanishingLocus _ t := by
  haveI : IsClosedImmersion (redSubι ({q} : Set X)) := isClosedImmersion_redSubι _
  obtain ⟨n₀, hn₀⟩ := serre_generated hX L hL (redSubι ({q} : Set X))
  have hpr : p ∉ Set.range (redSubι ({q} : Set X)) := by
    rw [range_redSubι hq]; simpa using hpq
  obtain ⟨n, hn0, u, hu0, hup⟩ : ∃ n : ℕ, 0 < n ∧ ∃ u : Γ(tensorPowModule X L n, ⊤),
      pullbackGlobalSections (redSubι ({q} : Set X)) (tensorPowModule X L n) u = 0 ∧
        p ∈ Stacks.Ample.nonvanishingLocus _ u := by
    obtain ⟨u, hu0, hup⟩ := hn₀ (n₀ + 1) (Nat.le_succ _) p hpr
    exact ⟨n₀ + 1, Nat.succ_pos _, u, hu0, hup⟩
  obtain ⟨Pg1, -, h1nv, -, -, -⟩ := exists_secPow L hn0 m
  obtain ⟨Pg2, -, h2nv, -, -, -⟩ := exists_secPow L hm n
  obtain ⟨u', hu'⟩ := nonvanishing_cast (Nat.mul_comm n m) L (Pg2 u)
  set W : Set X := {p, q} with hW
  have hWc : IsClosed W := by rw [hW, Set.insert_eq]; exact hp.union hq
  have hMpos : 0 < m * n := Nat.mul_pos hm hn0
  have hDW : Disjoint D W := by
    rw [Set.disjoint_left]
    intro x hx hxW
    rcases hxW with rfl | rfl
    · exact hpD hx
    · exact hqD hx
  haveI : IsEmpty (interSch D W) := by
    refine ⟨fun y => ?_⟩
    have h1 : ιT D W y ∈ Set.range (redSubι D) := ⟨_, rfl⟩
    have h2 : ιT D W y ∈ Set.range (redSubι W) := by
      rw [← snd_comp_eq]; exact ⟨_, rfl⟩
    rw [range_redSubι hD] at h1
    rw [range_redSubι hWc] at h2
    exact Set.disjoint_left.1 hDW h1 h2
  haveI := subsingleton_sections_of_isEmpty
    ((Scheme.Modules.pullback (ιT D W)).obj (tensorPowModule X L (m * n)))
  obtain ⟨M', hM', t, hD', hW'⟩ := exists_glue hX L hL D W hD hWc hMpos
    (pullbackGlobalSections (redSubι D) _ (Pg1 s))
    (pullbackGlobalSections (redSubι W) _ u')
    (@Subsingleton.elim _ (subsingleton_sections_of_isEmpty _) _ _)
  rw [zeroAlong_pullbackGlobalSections, range_redSubι hD, h1nv] at hD'
  rw [zeroAlong_pullbackGlobalSections, range_redSubι hWc, hu', h2nv] at hW'
  have hqu : q ∉ Stacks.Ample.nonvanishingLocus _ u := by
    intro hqu
    have h0 := nonvanishingLocus_pullbackGlobalSections (redSubι ({q} : Set X)) _ u
    rw [hu0] at h0
    obtain ⟨y, hy⟩ : q ∈ Set.range (redSubι ({q} : Set X)) := by rw [range_redSubι hq]; rfl
    have hy2 : y ∈ (redSubι ({q} : Set X)) ⁻¹' Stacks.Ample.nonvanishingLocus (tensorPowModule X L n) u := by
      rw [Set.mem_preimage]
      have hy' : (redSubι ({q} : Set X)) y = q := hy
      rw [hy']; exact hqu
    rw [← h0] at hy2
    simp at hy2
  refine ⟨M', t, hM', ?_, ?_, ?_⟩
  · rw [hD', Set.inter_comm]
  · by_contra hpt
    have : p ∈ W ∩ (Stacks.Ample.nonvanishingLocus _ u)ᶜ := by
      rw [← hW']; exact ⟨hpt, Or.inl rfl⟩
    exact this.2 hup
  · intro hqt
    have : q ∈ W ∩ (Stacks.Ample.nonvanishingLocus _ u)ᶜ := ⟨Or.inr rfl, hqu⟩
    rw [← hW'] at this
    exact this.1 hqt

end KLOS.Lsim

end

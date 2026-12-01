module

public import LeanEval.Ore.Lie.POmegaPlus.Data

/-!
# Unitriangular isometries lie in `Ω`

An isometry of `StatedQuadPlus n K` that is unit upper (resp. lower) triangular in the hyperbolic
order lies in `Ω⁺_{2n}(K)`.  Route: the unitriangular isometries form a finite group `T` normalised
by a regular torus element `h ∈ Ω` with trivial centraliser, so every `u ∈ T` is a commutator
`[x⁻¹, h]` or `[h, y]` of isometries.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

section
variable {n : ℕ} {K : Type} [Field K] [Finite K]

/-- Unitriangular isometries (w.r.t. a strict total order `r`) as a subgroup. -/
@[expose] def triIsoGrp (r : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop)
    (htrans : ∀ a b c, r a b → r b c → r a c) (htot : ∀ a b, a ≠ b → r a b ∨ r b a)
    (hirr : ∀ a, ¬ r a a) : Subgroup (GL (Fin n ⊕ Fin n) K) :=
  subgroupOfMulClosed {A | A ∈ isomSub (StatedQuadPlus n K) ∧
      triRel r (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)}
    ⟨Subgroup.one_mem _, by simp, fun i j h => by
      have : i ≠ j := fun e => by subst e; exact hirr _ h
      simp [Matrix.one_apply, this]⟩
    fun _ ha _ hb => ⟨Subgroup.mul_mem _ ha.1 hb.1, triRel_mul r htrans htot hirr ha.2 hb.2⟩

theorem mem_triIsoGrp {r htrans htot hirr} {A : GL (Fin n ⊕ Fin n) K} :
    A ∈ triIsoGrp (K := K) r htrans htot hirr ↔
      A ∈ isomSub (StatedQuadPlus n K) ∧ triRel r (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :=
  Iff.rfl

theorem regular_torus_tri (hn : 2 ≤ n) (hq : 2 * n + 1 ≤ Nat.card K)
    (r : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop)
    (htrans : ∀ a b c, r a b → r b c → r a c) (htot : ∀ a b, a ≠ b → r a b ∨ r b a)
    (hirr : ∀ a, ¬ r a a) :
    ∃ h : GL (Fin n ⊕ Fin n) K, h ∈ isoGrp (StatedQuadPlus n K) ∧
      (∀ u ∈ triIsoGrp r htrans htot hirr, ∃ x ∈ triIsoGrp r htrans htot hirr,
        u = x⁻¹ * h * x * h⁻¹) ∧
      (∀ v ∈ triIsoGrp r htrans htot hirr, ∃ y ∈ triIsoGrp r htrans htot hirr,
        v = h * y * h⁻¹ * y⁻¹) := by
  obtain ⟨t, ht, _⟩ := exists_regular_torus n hn K hq
  have hI : (torus t : GL (Fin n ⊕ Fin n) K) ∈ isomSub (StatedQuadPlus n K) := by
    rw [← isoGrp_eq_isomSub]; exact torus_isom t
  have hnorm : ∀ u ∈ triIsoGrp (K := K) r htrans htot hirr,
      torus t * u * (torus t)⁻¹ ∈ triIsoGrp (K := K) r htrans htot hirr := fun u hu =>
    ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hI hu.1) (Subgroup.inv_mem _ hI),
      torus_conj_triRel t r u hu.2⟩
  have hcen : ∀ u ∈ triIsoGrp (K := K) r htrans htot hirr, torus t * u = u * torus t → u = 1 :=
    fun u hu hc => torus_centralizer_trivial_isom t ht u hu.1 hu.2.1 hc
  refine ⟨torus t, by rw [isoGrp_eq_isomSub]; exact hI,
    exists_regU _ (torus t) hnorm hcen, exists_regV _ (torus t) hnorm hcen⟩

end

theorem unitriU_mem_omega (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [Finite K]
    (hq : 2 * n + 1 ≤ Nat.card K) (A : GL (Fin n ⊕ Fin n) K)
    (hA : A ∈ isoGrp (StatedQuadPlus n K))
    (hd : ∀ i, (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i i = 1)
    (h0 : ∀ i j, hypPos n j < hypPos n i → (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i j = 0) :
    A ∈ StatedOmega (StatedQuadPlus n K) := by
  have htrans : ∀ a b c : Fin n ⊕ Fin n, hypPos n a < hypPos n b → hypPos n b < hypPos n c →
      hypPos n a < hypPos n c := fun _ _ _ => lt_trans
  have htot : ∀ a b : Fin n ⊕ Fin n, a ≠ b → hypPos n a < hypPos n b ∨ hypPos n b < hypPos n a :=
    fun a b hab => lt_or_gt_of_ne fun h => hab (hypPos_injective n h)
  obtain ⟨h, hh, hU, -⟩ := regular_torus_tri (K := K) hn hq (fun a b => hypPos n a < hypPos n b)
    htrans htot (fun _ => lt_irrefl _)
  rw [isoGrp_eq_isomSub] at hA
  obtain ⟨x, hx, e⟩ := hU A ⟨hA, hd, h0⟩
  rw [statedOmega_eq, e]
  have hx' : x ∈ isoGrp (StatedQuadPlus n K) := by
    rw [isoGrp_eq_isomSub]; exact hx.1
  have := Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ hx') hh
  rwa [commutatorElement_def, inv_inv] at this

theorem unitriV_mem_omega (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [Finite K]
    (hq : 2 * n + 1 ≤ Nat.card K) (A : GL (Fin n ⊕ Fin n) K)
    (hA : A ∈ isoGrp (StatedQuadPlus n K))
    (hd : ∀ i, (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i i = 1)
    (h0 : ∀ i j, hypPos n i < hypPos n j → (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) i j = 0) :
    A ∈ StatedOmega (StatedQuadPlus n K) := by
  have htrans : ∀ a b c : Fin n ⊕ Fin n, hypPos n b < hypPos n a → hypPos n c < hypPos n b →
      hypPos n c < hypPos n a := fun _ _ _ h1 h2 => lt_trans h2 h1
  have htot : ∀ a b : Fin n ⊕ Fin n, a ≠ b → hypPos n b < hypPos n a ∨ hypPos n a < hypPos n b :=
    fun a b hab => (lt_or_gt_of_ne fun h => hab (hypPos_injective n h)).symm
  obtain ⟨h, hh, -, hV⟩ := regular_torus_tri (K := K) hn hq (fun a b => hypPos n b < hypPos n a)
    htrans htot (fun _ => lt_irrefl _)
  rw [isoGrp_eq_isomSub] at hA
  obtain ⟨y, hy, e⟩ := hV A ⟨hA, hd, h0⟩
  rw [statedOmega_eq, e]
  have hy' : y ∈ isoGrp (StatedQuadPlus n K) := by
    rw [isoGrp_eq_isomSub]; exact hy.1
  have := Subgroup.commutator_mem_commutator hh hy'
  rwa [commutatorElement_def] at this

end CFSG.LeanEval.Ore

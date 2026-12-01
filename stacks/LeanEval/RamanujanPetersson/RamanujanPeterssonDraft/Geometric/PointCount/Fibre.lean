module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.PointCount.Basic

set_option maxSynthPendingDepth 3

/-!
# `U(F_{p^N})` as the field-valued points of `U`; fibres over closed points
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

variable {p : ℕ} [Fact p.Prime]

/-- `t ∈ U(F_{p^N})` as a field-valued point of `U` over `F_p`. -/
def jPointToFVP {N : ℕ} (t : JPoint (p := p) N) :
    fieldValuedPoints (jLineHom p) (GaloisField p N) :=
  ⟨Spec.map (CommRingCat.ofHom (jLineEval t)), by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext_zmod _ _)⟩

theorem jPointToFVP_bijective {N : ℕ} : Function.Bijective (jPointToFVP (p := p) (N := N)) := by
  constructor
  · intro t t' h
    have h := congrArg Subtype.val h
    simp only [jPointToFVP] at h
    exact jLineEval_injective (congrArg (fun a => a.hom) (Spec.map_injective h))
  · rintro ⟨g, hg⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective g
    obtain ⟨t, ht⟩ := jLineEval_surjective φ.hom
    refine ⟨t, ?_⟩
    apply Subtype.ext
    simp only [jPointToFVP]
    congr 1
    exact CommRingCat.hom_ext ht

theorem jPointToFVP_fst {N : ℕ} (t : JPoint (p := p) N) :
    (fieldValuedPointsEquiv (jLineHom p) (GaloisField p N) (jPointToFVP t)).1 = jLinePt t := by
  change (Scheme.SpecToEquivOfField _ _ (Spec.map (CommRingCat.ofHom (jLineEval t)))).1 = _
  rw [Scheme.SpecToEquivOfField_apply_fst]
  apply PrimeSpectrum.ext
  change Ideal.comap (jLineEval t) (IsLocalRing.maximalIdeal (GaloisField p N)) = RingHom.ker _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

/-- The fibre of `t ↦ jLineClosed t` over `y` is the set of `F_p`-embeddings `κ(y) → F_{p^N}`. -/
def jPointFibreEquiv (N : ℕ) (y : closedPoints (jLine p)) :
    {t : JPoint (p := p) N // jLineClosed t = y} ≃
      residueEmbeddings (jLineHom p) (GaloisField p N) y.1 :=
  let e : JPoint (p := p) N ≃ Σ x : jLine p, residueEmbeddings (jLineHom p) (GaloisField p N) x :=
    (Equiv.ofBijective _ jPointToFVP_bijective).trans
      (fieldValuedPointsEquiv (jLineHom p) (GaloisField p N))
  have he : ∀ t, (e t).1 = jLinePt t := fun t => jPointToFVP_fst t
  let fib : ∀ (z : jLine p) (c : Σ x : jLine p, residueEmbeddings (jLineHom p) (GaloisField p N) x)
      (_ : c.1 = z), residueEmbeddings (jLineHom p) (GaloisField p N) z :=
    fun z c hc => hc ▸ c.2
  have L1 : ∀ z c hc, (⟨z, fib z c hc⟩ :
      Σ x : jLine p, residueEmbeddings (jLineHom p) (GaloisField p N) x) = c := by
    rintro z ⟨x, r⟩ rfl
    rfl
  have L2 : ∀ z c hc r, c = ⟨z, r⟩ → fib z c hc = r := by
    rintro z ⟨x, r'⟩ hc r h
    cases h
    rfl
  { toFun := fun t => fib y.1 (e t.1) ((he t.1).trans (congrArg Subtype.val t.2))
    invFun := fun r => ⟨e.symm ⟨y.1, r⟩, by
      apply Subtype.ext
      show jLinePt _ = y.1
      rw [← he, e.apply_symm_apply]⟩
    left_inv := fun t => by
      apply Subtype.ext
      show e.symm ⟨y.1, _⟩ = t.1
      rw [Equiv.symm_apply_eq, L1]
    right_inv := fun r => by
      exact L2 _ _ _ _ (e.apply_symm_apply _) }

theorem natCard_jPoint_fibre {N : ℕ} (hN : 1 ≤ N) (y : closedPoints (jLine p)) :
    Nat.card {t : JPoint (p := p) N // jLineClosed t = y} =
      if residueDegree (jLineHom p) y.1 ∣ N then residueDegree (jLineHom p) y.1 else 0 := by
  rw [Nat.card_congr (jPointFibreEquiv N y), natCard_residueEmbeddings,
    GaloisField.finrank p (by omega)]

end RamanujanPetersson

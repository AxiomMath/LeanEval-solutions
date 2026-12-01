module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.PencilDVR
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.Residual
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.ZariskiTop
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.Geometric

set_option maxSynthPendingDepth 3

/-!
# Abhyankar's lemma for a two-dimensional regular local ring (assembly of C1, C2, D, C4)

`S ⊆ K` a two-dimensional regular local subring with `Frac S = K`, `k ⊆ S`, `F ⊂ K` a function field of a
curve over `k`, and `t ∈ F` with `t, t⁻¹ ∉ S` (so `F` has no place inside `S`).  Then `F` is
geometrically rational:

1. (C1) a DVR `W ⊇ S` dominating `S` with `t ∈ W` and `t̄` transcendental over `κ(S)`;
2. (C2) `F ⊆ W`, so the residue map embeds `F ↪ κ(W)`;
3. (D) `κ(W) = L'(s)` ruled over a field `L'` algebraic over `κ(S)`;
4. `t̄ ∉ L'` since `t̄` is transcendental over `κ(S)`;
5. (C4) `F ↪ L'(s)` with image not in `L'` ⇒ geometrically rational.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

open IsLocalRing

theorem isGeomRational_of_two_dim {k : Type u} [Field k] [CharZero k] {K : Type v} [Field K]
    [Algebra k K] (S : Subring K) [IsLocalRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 2) (hfrac : ∀ z : K, ∃ a b : S, b ≠ 0 ∧ z * (b : K) = a)
    (hk : ∀ c : k, algebraMap k K c ∈ S) (F : IntermediateField k K)
    (h1 : Algebra.trdeg k F = 1)
    (halg : ∀ a : F, IsAlgebraic k a → a ∈ Set.range (algebraMap k F))
    (hfg : (⊤ : IntermediateField k F).FG) (t : K) (htF : t ∈ F)
    (ht1 : t ∉ S) (ht2 : t⁻¹ ∉ S) : IsGeomRational.{u, v, v} F := by
  obtain ⟨W, hDVR, hd, ht, htr⟩ := exists_dvr_pencil S hdim hfrac t ht1 ht2
  haveI := hDVR
  have hkW : ∀ c : k, algebraMap k K c ∈ W := fun c => hd.le (hk c)
  have hL : ∀ c : k, residue W ⟨algebraMap k K c, hkW c⟩ ∈ hd.resImage := fun c =>
    ⟨residue S ⟨algebraMap k K c, hk c⟩, by
      simp only [Dominated.resMap, ResidueField.map_residue]; rfl⟩
  have hFW := subfield_le_valuationSubring F h1 W hkW hd.resImage hL t htF ht htr
  obtain ⟨L', s, hle, halgL, hs, hadj⟩ :=
    residueField_ruled S hdim hfrac W hd t ht htr
  letI : Algebra k (ResidueField W) :=
    ((residue W).comp ((algebraMap k K).codRestrict W.toSubring hkW)).toAlgebra
  let φ : F →+* ResidueField W :=
    (residue W).comp (RingHom.codRestrict (F.val : F →+* K) W.toSubring (fun x => hFW x x.2))
  let ι : F →ₐ[k] ResidueField W :=
    { toRingHom := φ
      commutes' := fun c => by
        show residue W ⟨(algebraMap k F c : K), _⟩ = residue W ⟨algebraMap k K c, hkW c⟩
        rfl }
  have hι : ∃ f : F, ι f ∉ L' := by
    refine ⟨⟨t, htF⟩, fun hmem => htr ?_⟩
    exact halgL _ hmem
  have hk' : ∀ c : k, algebraMap k (ResidueField W) c ∈ L' := fun c =>
    hle (hL c)
  exact isGeomRational_of_embedding F h1 halg hfg L' hk' s hs hadj ι hι

end KLOS.Abh

end

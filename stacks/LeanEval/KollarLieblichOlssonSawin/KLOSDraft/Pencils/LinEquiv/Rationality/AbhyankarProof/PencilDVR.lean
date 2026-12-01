module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.PencilDVRAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.PencilLocal
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Polynomial.Basic

set_option maxSynthPendingDepth 3

/-!
# Abhyankar, step 3: a discrete valuation ring over the pencil (nodes C1a, C1b, C1)

`S` is a two-dimensional regular local ring (UFD), `K = Frac S`, `t = a/b` with `a, b ∈ 𝔪_S` coprime.

* The kernel of `S[T] → K, T ↦ t` is `(bT − a)` (Gauss), so `S[t] ≅ S[T]/(bT − a)`; since `a, b ∈ 𝔪`,
  `S[t]/𝔪S[t] ≅ κ(S)[T]`.  Hence `Q = 𝔪 S[t]` is a prime of `S[t]` with `t mod Q` transcendental over
  `κ(S)`.  `(a, b)` is `𝔪`-primary (coprime in a 2-dim regular local ring), so `Q` is a *minimal* prime
  over `b S[t]` (the other primes over `b` contain `Q` strictly), hence of height one (Krull).
  Put `D = S[t]_Q`: a one-dimensional Noetherian local domain with `Frac D = K`, dominating `S`.
* (C1b) A one-dimensional Noetherian local domain `D` is dominated by a DVR of `Frac D`
  (Krull–Akizuki, `krull_akizuki` in `StacksDraft.Ch10.Sec119.Tag00PG`: the integral closure of `D`
  in `K` is Noetherian, of dimension one, integrally closed, hence Dedekind; localise at a maximal
  ideal over `𝔪_D`).
* (C1) Compose.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

open IsLocalRing

variable {K : Type v} [Field K]

/-- **C1a.** The one-dimensional local ring attached to a pencil on a two-dimensional regular local
ring.  `D = S[t]_{𝔪 S[t]}`: a Noetherian local domain of dimension one with fraction field `K`, local
over `S`, in which `t` has transcendental residue over `κ(S)` — expressed as: every polynomial over
`S` having a unit coefficient evaluates at `t` to a unit of `D`. -/
theorem exists_dim_one_local_pencil (S : Subring K) [IsLocalRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 2) (hfrac : ∀ z : K, ∃ a b : S, b ≠ 0 ∧ z * (b : K) = a)
    (t : K) (h1 : t ∉ S) (h2 : t⁻¹ ∉ S) :
    ∃ (D : Type v) (_ : CommRing D) (_ : IsDomain D) (_ : IsLocalRing D) (_ : IsNoetherianRing D)
      (_ : Algebra S D) (_ : Algebra D K) (_ : IsScalarTower S D K) (_ : IsFractionRing D K)
      (_ : IsLocalHom (algebraMap S D)), ringKrullDim D = 1 ∧
      ∃ τ : D, algebraMap D K τ = t ∧
        ∀ P : Polynomial S, (∃ i, IsUnit (P.coeff i)) → IsUnit (Polynomial.aeval τ P) := by
  haveI : IsDomain S := inferInstance
  haveI : UniqueFactorizationMonoid S := PL.uniqueFactorizationMonoid_of_isRegularLocalRing S
  haveI : IsNoetherianRing S := inferInstance
  haveI : IsFractionRing S K :=
    { map_units := fun y => IsUnit.mk0 _ (fun h => nonZeroDivisors.ne_zero y.2 (Subtype.ext h))
      surj := fun z => by
        obtain ⟨a, b, hb, hab⟩ := hfrac z
        exact ⟨(a, ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩), hab⟩
      exists_of_eq := fun {x y} h => ⟨1, by simpa using Subtype.ext h⟩ }
  exact PL.exists_local_pencil hdim t (fun ⟨z, hz⟩ => h1 (hz ▸ z.2)) (fun ⟨z, hz⟩ => h2 (hz ▸ z.2))

/-- **C1b.** A one-dimensional Noetherian local domain is dominated by a discrete valuation ring of
its fraction field (Krull–Akizuki). -/
theorem exists_dvr_dominating_of_dim_one {D : Type v} [CommRing D] [IsDomain D] [IsLocalRing D]
    [IsNoetherianRing D] (hdim : ringKrullDim D = 1) [Algebra D K] [IsFractionRing D K] :
    ∃ W : ValuationSubring K, IsDiscreteValuationRing W ∧
      (algebraMap D K).range ≤ W.toSubring ∧
      ∀ x ∈ maximalIdeal D, algebraMap D K x ∈ W.nonunits :=
  DVR.exists_dvr D hdim

/-- **C1** (glue of C1a and C1b).  For a pencil `t` with a pole pair on a two-dimensional regular local
subring `S ⊆ K`, there is a discrete valuation ring `W` of `K` dominating `S`, containing `t`, in
which the residue of `t` is transcendental over the image of `κ(S)` in `κ(W)`. -/
theorem exists_dvr_pencil (S : Subring K) [IsLocalRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 2) (hfrac : ∀ z : K, ∃ a b : S, b ≠ 0 ∧ z * (b : K) = a)
    (t : K) (h1 : t ∉ S) (h2 : t⁻¹ ∉ S) :
    ∃ (W : ValuationSubring K) (_ : IsDiscreteValuationRing W) (hd : Dominated S W)
      (ht : t ∈ W), Transcendental hd.resImage (residue W ⟨t, ht⟩) := by
  obtain ⟨D, i1, i2, i3, i4, i5, i6, i7, i8, i9, hdim1, τ, hτ, hunit⟩ :=
    exists_dim_one_local_pencil S hdim hfrac t h1 h2
  obtain ⟨W, hDVR, hrange, hnon⟩ := exists_dvr_dominating_of_dim_one hdim1 (K := K)
  have hSD : ∀ z : S, (z : K) = algebraMap D K (algebraMap S D z) := fun z => by
    rw [← IsScalarTower.algebraMap_apply]; rfl
  have hd : Dominated S W :=
    { le := fun z hz => by
        have := hrange ⟨algebraMap S D ⟨z, hz⟩, (hSD ⟨z, hz⟩).symm⟩
        exact this
      nonunit := fun z hz => by
        rw [hSD z]
        apply hnon
        refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => hz ?_
        exact (isUnit_map_iff (algebraMap S D) z).1 hu }
  have htW : t ∈ W := hrange ⟨τ, hτ⟩
  refine ⟨W, hDVR, hd, htW, ?_⟩
  let ψ : D →+* W := (algebraMap D K).codRestrict W.toSubring (fun d => hrange ⟨d, rfl⟩)
  have hψS : ψ.comp (algebraMap S D) = Subring.inclusion hd.le :=
    RingHom.ext fun z => Subtype.ext (hSD z).symm
  have hψτ : ψ τ = ⟨t, htW⟩ := Subtype.ext hτ
  rintro ⟨P, hP0, hPt⟩
  let rr : ResidueField S →+* hd.resImage := hd.resMap.rangeRestrictField
  have hrr : Function.Surjective rr := fun y => by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨Q, hQ⟩ := Polynomial.map_surjective _ hrr P
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hQ
    exact hP0 hQ.symm
  obtain ⟨R, hR⟩ := Polynomial.map_surjective (residue S) (IsLocalRing.residue_surjective) Q
  obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ0 (Polynomial.ext fun n => by simpa using hcon n)
  have hRi : IsUnit (R.coeff i) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    rw [← hR, Polynomial.coeff_map] at hi
    exact hi
  have hu := (hunit R ⟨i, hRi⟩).map ψ
  have h1' : ψ (Polynomial.aeval τ R) =
      Polynomial.eval₂ (Subring.inclusion hd.le) (⟨t, htW⟩ : W) R := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hψS, hψτ]
  rw [h1'] at hu
  have hne : residue W (Polynomial.eval₂ (Subring.inclusion hd.le) (⟨t, htW⟩ : W) R) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu
  apply hne
  rw [Polynomial.hom_eval₂]
  have h2' : (residue W).comp (Subring.inclusion hd.le) =
      ((algebraMap hd.resImage (ResidueField W)).comp rr).comp
        (residue S) := by
    ext z
    show residue W (Subring.inclusion hd.le z) = hd.resMap (residue S z)
    simp only [Dominated.resMap, ResidueField.map_residue]
  rw [h2', ← Polynomial.eval₂_map, ← Polynomial.eval₂_map, hR, hQ]
  rw [Polynomial.aeval_def] at hPt
  exact hPt

end KLOS.Abh

end

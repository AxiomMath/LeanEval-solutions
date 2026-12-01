module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.Spec
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.Rel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.Noeth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DepthGenR
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DimGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DimIneq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.FibreFlat
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.Cut
public import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness

set_option maxSynthPendingDepth 3

/-!
# The generic fibre theorem for `(S₂)`

For `T` a finite type `k[x_ι]`-algebra with `(S₂)`, the fibres over the `k`-points of a nonempty open
of `𝔸^ι_k` have `(S₂)`.

Proof (replaces the route through EGA IV 9.9.2 / 12.1.6, which is not needed):
* `RelBad` primes (`Rel.lean`): `depth T_Q < min (dim D_{Q∩D} + 2, dim T_Q)`.
* `exists_ne_zero_mem_of_avoid_generic` (`Noeth.lean`): every `RelBad` prime lies over `V(d₁)` as soon as
  for each prime `ζ` of `T` over the generic point of `D` there is `g ∉ ζ` with no `RelBad` prime in
  `V(ζ) ∩ D(g)`.
* That is `exists_dim_generization`/`exists_depth_generization` (`DepthGen.lean`, depth of `T` jumps
  by `dim (T/ζ)_Q` on a dense open of `V(ζ)`), `ringKrullDim_loc_le_locQuot` (`DimIneq.lean`) and
  `(S₂)` of `T_ζ`.
* Generic freeness gives flatness of `T_Q` over `D` off `V(f)`, and `skAt_two_of_not_relBad`
  (`FibreFlat.lean`) turns "not `RelBad`" into `(S₂)` of the fibre ring.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace KLOS.Bertini.SmoothCI.S2

/-- Flatness of `T_q` over `D` at the primes of `T` not containing `f`, given generic freeness. -/
theorem flat_atPrime_of_free {D T : Type u} [CommRing D] [CommRing T] [Algebra D T] (f : D)
    (hfree : ∀ (Rf : Type u) [CommRing Rf] [Algebra D Rf] [IsLocalization.Away f Rf]
      (Mf : Type u) [AddCommGroup Mf] [Module D Mf] [Module Rf Mf] [IsScalarTower D Rf Mf]
      (g : T →ₗ[D] Mf) [IsLocalizedModule (Submonoid.powers f) g], Module.Free Rf Mf)
    (q : PrimeSpectrum T) (hq : algebraMap D T f ∉ q.asIdeal) :
    Module.Flat D (Localization.AtPrime q.asIdeal) := by
  classical
  let Rf := Localization (Submonoid.powers f)
  let Tf := Localization (Algebra.algebraMapSubmonoid T (Submonoid.powers f))
  letI : Algebra Rf Tf := localizationAlgebra (Submonoid.powers f) T
  haveI : IsScalarTower D Rf Tf := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, localizationAlgebra, IsLocalization.map_eq]
    exact IsScalarTower.algebraMap_apply D T Tf x
  haveI : IsLocalizedModule (Submonoid.powers f) (IsScalarTower.toAlgHom D T Tf).toLinearMap :=
    (isLocalizedModule_iff_isLocalization (S := Submonoid.powers f) (A := T) (Aₛ := Tf)).mpr
      inferInstance
  have hfr := hfree Rf Tf (IsScalarTower.toAlgHom D T Tf).toLinearMap
  have h1 : Module.Flat D Tf := by
    haveI : Module.Flat Rf Tf := Module.Flat.of_free
    haveI : Module.Flat D Rf := IsLocalization.flat Rf (Submonoid.powers f)
    exact Module.Flat.trans D Rf Tf
  set M := Algebra.algebraMapSubmonoid T (Submonoid.powers f) with hM
  have hdisj : Disjoint (q.asIdeal : Set T) (M : Set T) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, ⟨n, rfl⟩, rfl⟩
    exact hq (q.isPrime.mem_of_pow_mem n (by simpa using hx))
  haveI hQ : (Ideal.map (algebraMap T Tf) q.asIdeal).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M Tf q.asIdeal q.isPrime hdisj.symm
  have hc := IsLocalization.comap_map_of_isPrime_disjoint M Tf q.isPrime hdisj.symm
  let Q : Ideal Tf := Ideal.map (algebraMap T Tf) q.asIdeal
  let SQ := Localization.AtPrime Q
  haveI : Module.Flat Tf SQ := IsLocalization.flat SQ Q.primeCompl
  haveI : Module.Flat D SQ := Module.Flat.trans D Tf SQ
  haveI : IsLocalization.AtPrime SQ (Q.comap (algebraMap T Tf)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M SQ Q
  have hcq : Q.comap (algebraMap T Tf) = q.asIdeal := hc
  let e : Localization.AtPrime q.asIdeal ≃ₐ[T] SQ := by
    have : IsLocalization.AtPrime SQ q.asIdeal := by
      have key : ∀ (p : Ideal T) (hp : p.IsPrime), p = q.asIdeal →
          IsLocalization.AtPrime SQ p → IsLocalization.AtPrime SQ q.asIdeal := by
        rintro p hp rfl h; exact h
      exact key _ inferInstance hcq inferInstance
    exact IsLocalization.algEquiv q.asIdeal.primeCompl _ _
  exact Module.Flat.of_linearEquiv (e.toLinearEquiv.restrictScalars D)

/-- Arithmetic of the depth/dimension jump: a prime `Q ⊇ ζ` on the good open of `V(ζ)` is not
relatively bad. -/
theorem not_lt_min_of_generization {a b e h dT dep : WithBot ℕ∞}
    (hS2 : min 2 b ≤ a) (hdim : dT = b + e) (hdep : a + e ≤ dep) (hDI : h ≤ e) :
    ¬ dep < min (h + 2) dT := by
  rw [not_lt]
  rcases le_total b 2 with hb | hb
  · rw [min_eq_right hb] at hS2
    calc min (h + 2) dT ≤ dT := min_le_right _ _
      _ = b + e := hdim
      _ ≤ a + e := add_le_add_left hS2 e
      _ ≤ dep := hdep
  · rw [min_eq_left hb] at hS2
    calc min (h + 2) dT ≤ h + 2 := min_le_left _ _
      _ ≤ e + 2 := add_le_add_left hDI 2
      _ = 2 + e := add_comm _ _
      _ ≤ a + e := add_le_add_left hS2 e
      _ ≤ dep := hdep

theorem genericFibre_isS2_of_depth : GenericFibre IsS2 := by
  intro k _ _ ι _ T _ _ _ _ _ hT
  classical
  haveI : IsNoetherianRing (MvPolynomial ι k) := inferInstance
  haveI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing (MvPolynomial ι k) T
  haveI : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := MvPolynomial ι k) inferInstance inferInstance
  have hT2 : ∀ q : PrimeSpectrum T, SkAt T 2 q.asIdeal := (isS2_spec_iff_skAt T).mp hT
  obtain ⟨f, hf0, hfree⟩ := Module.exists_ne_zero_free_localizedModule_away
    (R := MvPolynomial ι k) (S := T) (M := T)
  -- the relatively bad primes lie over a proper closed subset of `𝔸^ι`
  obtain ⟨d₁, hd₁0, hd₁⟩ := exists_ne_zero_mem_of_avoid_generic (D := MvPolynomial ι k)
    {Q : PrimeSpectrum T | haveI := Q.isPrime; RelBad (MvPolynomial ι k) T Q.asIdeal} (by
      intro ζ hζ
      haveI := ζ.isPrime
      obtain ⟨g₁, hg₁, hdim⟩ := exists_dim_generization (k := k) ζ.asIdeal
      obtain ⟨g₂, hg₂, hdepth⟩ := exists_depth_generization (k := k) ζ.asIdeal
      obtain ⟨g₃, hg₃0, hDI⟩ := exists_ringKrullDim_loc_le_locQuot (k := k) ζ.asIdeal hζ
      have hg₃ : algebraMap (MvPolynomial ι k) T g₃ ∉ ζ.asIdeal := fun h =>
        hg₃0 (by simpa [hζ] using (show g₃ ∈ ζ.asIdeal.comap (algebraMap (MvPolynomial ι k) T) from h))
      refine ⟨g₁ * g₂ * algebraMap _ T g₃, fun hm => (ζ.isPrime.mem_or_mem hm).elim
        (fun h => (ζ.isPrime.mem_or_mem h).elim hg₁ hg₂) hg₃, ?_⟩
      intro Q hQ hle hg
      haveI := Q.isPrime
      have hg1 : g₁ ∉ Q.asIdeal := fun h => hg (Q.asIdeal.mul_mem_right _ (Q.asIdeal.mul_mem_right _ h))
      have hg2 : g₂ ∉ Q.asIdeal := fun h => hg (Q.asIdeal.mul_mem_right _ (Q.asIdeal.mul_mem_left _ h))
      have hg3 : algebraMap (MvPolynomial ι k) T g₃ ∉ Q.asIdeal := fun h => hg (Q.asIdeal.mul_mem_left _ h)
      have hle' : ζ.asIdeal ≤ Q.asIdeal := hle
      exact not_lt_min_of_generization (hT2 ζ) (hdim Q.asIdeal hle' hg1) (hdepth Q.asIdeal hle' hg2)
        (hDI Q.asIdeal hle' hg3) hQ)
  refine ⟨f * d₁, mul_ne_zero hf0 hd₁0, fun c hc R _ _ φ hφ hsurj hker => ?_⟩
  set mc : Ideal (MvPolynomial ι k) := RingHom.ker (MvPolynomial.eval c) with hmc
  have hmcmax : mc.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨C a, by simp⟩)
  have hkerφ : RingHom.ker φ = Ideal.map (algebraMap (MvPolynomial ι k) T) mc := by
    refine le_antisymm (fun t ht => hker t ht) ?_
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    show φ (algebraMap _ T x) = 0
    rw [hφ]
    have : MvPolynomial.eval c x = 0 := hx
    simp [this]
  rw [RingProp, isS2_spec_iff_skAt]
  intro P
  haveI := P.isPrime
  let q : PrimeSpectrum T := PrimeSpectrum.comap φ P
  have hqc : q.asIdeal.comap (algebraMap (MvPolynomial ι k) T) = mc := by
    refine (hmcmax.eq_of_le (Ideal.comap_ne_top _ q.isPrime.ne_top) ?_).symm
    intro x hx
    show φ (algebraMap _ T x) ∈ P.asIdeal
    rw [hφ]
    have : MvPolynomial.eval c x = 0 := hx
    simp [this]
  rw [map_mul] at hc
  have hfc : eval c f ≠ 0 := left_ne_zero_of_mul hc
  have hdc : eval c d₁ ≠ 0 := right_ne_zero_of_mul hc
  have hflat : Module.Flat (MvPolynomial ι k) (Localization.AtPrime q.asIdeal) := by
    refine flat_atPrime_of_free f ?_ q ?_
    · intro Rf _ _ _ Mf _ _ _ _ g _
      exact hfree Rf Mf g
    · intro h
      have : f ∈ q.asIdeal.comap (algebraMap (MvPolynomial ι k) T) := h
      rw [hqc] at this
      exact hfc this
  have hnot : ¬ RelBad (MvPolynomial ι k) T q.asIdeal := by
    intro hbad
    have := hd₁ q hbad
    have h3 : d₁ ∈ q.asIdeal.comap (algebraMap (MvPolynomial ι k) T) := this
    rw [hqc] at h3
    exact hdc h3
  exact skAt_two_of_not_relBad φ hsurj c hkerφ P.asIdeal hflat hnot

end KLOS.Bertini.SmoothCI.S2

end

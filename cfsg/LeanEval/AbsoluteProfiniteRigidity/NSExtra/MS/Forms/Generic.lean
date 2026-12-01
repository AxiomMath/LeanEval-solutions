module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs

/-!
# Forms families: generic lemmas (Schur's lemma for forms, monotonicity of orbit bounds)

`BLUEPRINT-MSForms.md` §§2–4.
* `semiSim_of_scalarComm`: if `Ŝ` preserves a nondegenerate `ε`-hermitian `B` and has scalar
  commutant, every semilinear conjugation normalising `Ŝ` is a semilinear similitude of `B`
  (the twisted form `φ⁻¹ ∘ B(Aφ·, Aφ·)` is `Ŝ`-invariant and `σ`-sesquilinear, hence
  `B(M·, ·)` with `M` in the commutant, a scalar).  Needs `φ ∘ σ = σ ∘ φ` (automatic over a
  finite field: its automorphism group is cyclic).
* `isSimilitude_of_conj`: if `H` and `gHg⁻¹` both preserve `B` and `H` has scalar commutant,
  then `g` is a similitude of `B` (same argument with `φ = id`).
* monotonicity of the orbit bounds in the group and in the set.

**References.** Schur's lemma for forms: Kleidman–Liebeck §1.8 and Lemma 4.1.x; Aschbacher (1984).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]


/-- Ring endomorphisms of a finite field commute with ring automorphisms. -/
theorem ringHom_comm_equiv_of_finite [Finite K] (σ : K →+* K) (φ : K ≃+* K) (x : K) :
    σ (φ x) = φ (σ x) := by
  obtain ⟨p, hp⟩ : ∃ p, CharP K p := ⟨ringChar K, inferInstance⟩
  haveI := hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  have hσ : Function.Bijective σ := Finite.injective_iff_bijective.mp σ.injective
  let σe : K ≃+* K := RingEquiv.ofBijective σ hσ
  let σa : K ≃ₐ[ZMod p] K := AlgEquiv.ofRingEquiv (f := σe) (fun c => by
    have := RingHom.congr_fun (RingHom.ext_zmod (σ.comp (algebraMap (ZMod p) K))
      (algebraMap (ZMod p) K)) c
    simpa [σe] using this)
  let φa : K ≃ₐ[ZMod p] K := AlgEquiv.ofRingEquiv (f := φ) (fun c => by
    have := RingHom.congr_fun (RingHom.ext_zmod (φ.toRingHom.comp (algebraMap (ZMod p) K))
      (algebraMap (ZMod p) K)) c
    simpa using this)
  have hc : σa * φa = φa * σa := by
    letI := IsCyclic.commGroup (α := K ≃ₐ[ZMod p] K)
    exact mul_comm σa φa
  have := AlgEquiv.congr_fun hc x
  simp only [AlgEquiv.mul_apply] at this
  exact this

/-- A `σ`-semilinear functional is determined by its values on the standard basis. -/
theorem semilin_ext_single {σ : K →+* K} (f g : (ι → K) →ₛₗ[σ] K)
    (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  ext v
  have hv : v = ∑ i, v i • (Pi.single i (1 : K) : ι → K) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, h i]

/-- Riesz–Schur: a `σ`-sesquilinear form `B'` invariant under a group `H ≤ Isom(B)` with scalar
commutant is a scalar multiple of the nondegenerate form `B`. -/
theorem exists_smul_of_invariant {σ : K →+* K} {B B' : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hnd : NondegOn B ⊤) {H : Subgroup (GL ι K)} (hH : H ≤ isomGL B)
    (hsc : IsScalarCommutant H)
    (hinv : ∀ h ∈ H, ∀ u v, B' ((h : Matrix ι ι K) *ᵥ u) ((h : Matrix ι ι K) *ᵥ v) = B' u v) :
    ∃ c : K, ∀ u v, B' u v = c * B u v := by
  classical
  let Φ : (ι → K) →ₗ[K] (ι → K) :=
    { toFun := fun u i => B u (Pi.single i 1)
      map_add' := fun u w => by ext i; simp
      map_smul' := fun a u => by ext i; simp }
  let Ψ : (ι → K) →ₗ[K] (ι → K) :=
    { toFun := fun u i => B' u (Pi.single i 1)
      map_add' := fun u w => by ext i; simp
      map_smul' := fun a u => by ext i; simp }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply hnd u trivial
    intro w _
    have : B u = 0 := semilin_ext_single _ 0 (fun i => by
      have := congr_fun hu i
      simpa [Φ] using this)
    simp [this]
  let M : (ι → K) →ₗ[K] (ι → K) := (LinearEquiv.ofInjectiveEndo Φ hinj).symm.toLinearMap ∘ₗ Ψ
  have hM : ∀ u, B (M u) = B' u := by
    intro u
    apply semilin_ext_single
    intro i
    have : Φ (M u) = Ψ u := by
      simp only [M, LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact (LinearEquiv.ofInjectiveEndo Φ hinj).apply_symm_apply (Ψ u)
    exact congr_fun this i
  have hcomm : LinearMap.toMatrix' M ∈ commutant H := by
    intro h hh
    have hX : ∀ w, LinearMap.toMatrix' M *ᵥ w = M w := fun w => by
      have := LinearMap.congr_fun (Matrix.toLin'_toMatrix' M) w
      simpa using this
    have key : ∀ u, M ((h : Matrix ι ι K) *ᵥ u) = (h : Matrix ι ι K) *ᵥ M u := by
      intro u
      apply sub_eq_zero.mp
      apply hnd _ trivial
      intro w _
      obtain ⟨v, rfl⟩ : ∃ v, (h : Matrix ι ι K) *ᵥ v = w :=
        ⟨((h⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w, by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]; simp⟩
      have e1 : B (M ((h : Matrix ι ι K) *ᵥ u)) ((h : Matrix ι ι K) *ᵥ v) =
          B' ((h : Matrix ι ι K) *ᵥ u) ((h : Matrix ι ι K) *ᵥ v) := by rw [hM]
      have e2 : B ((h : Matrix ι ι K) *ᵥ M u) ((h : Matrix ι ι K) *ᵥ v) = B (M u) v :=
        hH hh _ _
      have e3 : B (M u) v = B' u v := by rw [hM]
      rw [map_sub, LinearMap.sub_apply, e1, e2, e3, hinv h hh, sub_self]
    refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
    simp only [Matrix.toLin'_apply]
    show (LinearMap.toMatrix' M * (h : Matrix ι ι K)) *ᵥ u =
      ((h : Matrix ι ι K) * LinearMap.toMatrix' M) *ᵥ u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, hX, key]
  obtain ⟨c, hc⟩ := hsc _ hcomm
  refine ⟨c, fun u v => ?_⟩
  have hMu : M u = c • u := by
    have := congrArg (fun X => X *ᵥ u) hc
    simpa [Matrix.smul_mulVec] using this
  rw [← hM, hMu]; simp


/-- If `T` is a bijection fixing `0` of a nonzero space with `B (T u) (T v) = 0` for all `u v`,
and `B` is nondegenerate, we get a contradiction. -/
theorem false_of_zero_form {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hnd : NondegOn B ⊤) (hne : Nonempty ι) (T : (ι → K) → (ι → K))
    (hsurj : Function.Surjective T) (hinj : Function.Injective T) (h0 : T 0 = 0)
    (h : ∀ u v, B (T u) (T v) = 0) : False := by
  have h1 : T (fun _ => 1) = 0 := by
    apply hnd _ trivial
    intro w _
    obtain ⟨v, rfl⟩ := hsurj w
    exact h _ v
  have := hinj (h1.trans h0.symm)
  obtain ⟨i⟩ := hne
  have := congr_fun this i
  simp at this

/-- The twisted form `φ⁻¹ ∘ B (A φ ·) (A φ ·)`. -/
noncomputable def twistForm {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (A : Matrix ι ι K)
    (φ : K ≃+* K) (hσ : ∀ x, σ (φ x) = φ (σ x)) : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K :=
  LinearMap.mk₂'ₛₗ (RingHom.id K) σ
    (fun u v => φ.symm (B (A *ᵥ fun i => φ (u i)) (A *ᵥ fun i => φ (v i))))
    (fun u w v => by
      have : (fun i => φ ((u + w) i)) = (fun i => φ (u i)) + fun i => φ (w i) := by
        ext i; simp
      simp only [this, Matrix.mulVec_add, map_add, LinearMap.add_apply])
    (fun c u v => by
      have : (fun i => φ ((c • u) i)) = φ c • fun i => φ (u i) := by
        ext i; simp
      simp only [this, Matrix.mulVec_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
        RingHom.id_apply, RingEquiv.symm_apply_apply])
    (fun u v w => by
      have : (fun i => φ ((v + w) i)) = (fun i => φ (v i)) + fun i => φ (w i) := by
        ext i; simp
      simp only [this, Matrix.mulVec_add, map_add])
    (fun c u v => by
      have : (fun i => φ ((c • v) i)) = φ c • fun i => φ (v i) := by
        ext i; simp
      have h2 : φ.symm (σ (φ c)) = σ c := by
        rw [hσ]; simp
      simp only [this, Matrix.mulVec_smul, LinearMap.map_smulₛₗ, smul_eq_mul, map_mul, h2])

/-- Evaluation formula for `twistForm B A φ hσ`: it is `φ⁻¹ ∘ B (A · φ(u)) (A · φ(v))`. -/
theorem twistForm_apply {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (A : Matrix ι ι K)
    (φ : K ≃+* K) (hσ : ∀ x, σ (φ x) = φ (σ x)) (u v : ι → K) :
    twistForm B A φ hσ u v =
      φ.symm (B (A *ᵥ fun i => φ (u i)) (A *ᵥ fun i => φ (v i))) := rfl

/-- The conjugated form `B (g ·) (g ·)`. -/
noncomputable def conjForm {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (g : Matrix ι ι K) :
    (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K :=
  LinearMap.mk₂'ₛₗ (RingHom.id K) σ (fun u v => B (g *ᵥ u) (g *ᵥ v))
    (fun u w v => by simp [Matrix.mulVec_add])
    (fun c u v => by simp [Matrix.mulVec_smul])
    (fun u v w => by simp [Matrix.mulVec_add])
    (fun c u v => by simp [Matrix.mulVec_smul])

/-- Evaluation formula for `conjForm B g`: `B (g u) (g v)`. -/
theorem conjForm_apply {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (g : Matrix ι ι K)
    (u v : ι → K) : conjForm B g u v = B (g *ᵥ u) (g *ᵥ v) := rfl

/-- `g` is a similitude of `B` with multiplier `c ≠ 0`. -/
def IsSimilitude {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (g : GL ι K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ u v, B ((g : Matrix ι ι K) *ᵥ u) ((g : Matrix ι ι K) *ᵥ v) = c * B u v

/-- **Schur for forms (semilinear version).** -/
theorem semiSim_of_scalarComm [Finite K] {Ŝ : Subgroup (GL ι K)} {σ : K →+* K} {ε : K}
    {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K} (hB : IsEpsHermitian σ ε B) (hnd : NondegOn B ⊤)
    (hle : Ŝ ≤ isomGL B) (hsc : IsScalarCommutant Ŝ) (A : GL ι K) (φ : K ≃+* K)
    (hA : SemiNormalizes Ŝ A φ) : ∃ c : K, c ≠ 0 ∧
      ∀ u v, B ((A : Matrix ι ι K) *ᵥ fun i => φ (u i)) ((A : Matrix ι ι K) *ᵥ fun i => φ (v i)) =
        c * φ (B u v) := by
  have hσ : ∀ x, σ (φ x) = φ (σ x) := ringHom_comm_equiv_of_finite σ φ
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, one_ne_zero, fun u v => ?_⟩
    have hu : u = 0 := Subsingleton.elim _ _
    have hv : v = 0 := Subsingleton.elim _ _
    subst hu hv
    simp [show (fun _ : ι => (0 : K)) = 0 from rfl]
  have hinv : ∀ h ∈ Ŝ, ∀ u v, twistForm B (A : Matrix ι ι K) φ hσ
      ((h : Matrix ι ι K) *ᵥ u) ((h : Matrix ι ι K) *ᵥ v) = twistForm B (A : Matrix ι ι K) φ hσ u v := by
    intro h hh u v
    have hmem : semiConj A φ h ∈ Ŝ := semiConj_mem hA hh
    have key : ∀ w : ι → K, (A : Matrix ι ι K) *ᵥ (fun i => φ (((h : Matrix ι ι K) *ᵥ w) i)) =
        ((semiConj A φ h : GL ι K) : Matrix ι ι K) *ᵥ ((A : Matrix ι ι K) *ᵥ fun i => φ (w i)) := by
      intro w
      have e : (fun i => φ (((h : Matrix ι ι K) *ᵥ w) i)) =
          ((h : Matrix ι ι K).map φ) *ᵥ fun i => φ (w i) := by
        ext i; simp [Matrix.mulVec, dotProduct, map_sum]
      have e2 : ((semiConj A φ h : GL ι K) : Matrix ι ι K) =
          (A : Matrix ι ι K) * (h : Matrix ι ι K).map φ * ((A⁻¹ : GL ι K) : Matrix ι ι K) := rfl
      have hAA : ((A⁻¹ : GL ι K) : Matrix ι ι K) * (A : Matrix ι ι K) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel]; rfl
      rw [e, e2]
      simp only [Matrix.mulVec_mulVec, mul_assoc, hAA, mul_one]
    simp only [twistForm_apply, key]
    rw [hle hmem]
  obtain ⟨c, hc⟩ := exists_smul_of_invariant hnd hle hsc hinv
  let T : (ι → K) → (ι → K) := fun u => (A : Matrix ι ι K) *ᵥ fun i => φ (u i)
  have hTinj : Function.Injective T := by
    intro u w huw
    have := congrArg (fun x => ((A⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x) huw
    simp only [T, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at this
    ext i
    exact φ.injective (congr_fun this i)
  have hTsurj : Function.Surjective T := by
    intro w
    refine ⟨fun i => φ.symm ((((A⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w) i), ?_⟩
    simp [T, Matrix.mulVec_mulVec, ← Units.val_mul]
  have hT0 : T 0 = 0 := by simp [T, show (fun _ : ι => (0 : K)) = 0 from rfl]
  have hc' : ∀ u v, B (T u) (T v) = φ c * φ (B u v) := by
    intro u v
    have := hc u v
    rw [twistForm_apply] at this
    have := congrArg φ this
    simpa using this
  refine ⟨φ c, ?_, hc'⟩
  intro h0
  have : c = 0 := by simpa using h0
  subst this
  exact false_of_zero_form hnd hι T hTsurj hTinj hT0 (fun u v => by simpa using hc' u v)

/-- **Schur for forms (conjugate subgroups).** -/
theorem isSimilitude_of_conj {σ : K →+* K} {ε : K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsEpsHermitian σ ε B) (hnd : NondegOn B ⊤) {H : Subgroup (GL ι K)} (g : GL ι K)
    (hH : H ≤ isomGL B) (hgH : H.map (MulAut.conj g).toMonoidHom ≤ isomGL B)
    (hsc : IsScalarCommutant H) (hne : Nonempty ι) : IsSimilitude B g := by
  have hinv : ∀ h ∈ H, ∀ u v, conjForm B (g : Matrix ι ι K)
      ((h : Matrix ι ι K) *ᵥ u) ((h : Matrix ι ι K) *ᵥ v) = conjForm B (g : Matrix ι ι K) u v := by
    intro h hh u v
    have hmem : g * h * g⁻¹ ∈ isomGL B := hgH ⟨h, hh, rfl⟩
    have := hmem ((g : Matrix ι ι K) *ᵥ u) ((g : Matrix ι ι K) *ᵥ v)
    simp only [conjForm_apply, Matrix.mulVec_mulVec]
    simpa [Matrix.mulVec_mulVec, mul_assoc] using this
  obtain ⟨c, hc⟩ := exists_smul_of_invariant hnd hH hsc hinv
  refine ⟨c, ?_, fun u v => by simpa [conjForm_apply] using hc u v⟩
  intro h0
  subst h0
  refine false_of_zero_form hnd hne (fun u => (g : Matrix ι ι K) *ᵥ u) ?_ ?_ (by simp)
    (fun u v => by simpa [conjForm_apply] using hc u v)
  · intro w
    exact ⟨((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w, by
      simp [Matrix.mulVec_mulVec, ← Units.val_mul]⟩
  · intro u w huw
    have := congrArg (fun x => ((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x) huw
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this

/-- Monotonicity of `SubspaceOrbitBound`: enlarge the group and the bound, shrink the set of subspaces. -/
theorem SubspaceOrbitBound.mono {G G' : Subgroup (GL ι K)} {𝒲 𝒲' : Set (Submodule K (ι → K))}
    {b b' : ℕ} (h : SubspaceOrbitBound G 𝒲 b) (hG : G ≤ G') (h𝒲 : 𝒲' ⊆ 𝒲) (hb : b ≤ b') :
    SubspaceOrbitBound G' 𝒲' b' := by
  obtain ⟨R, hR, h⟩ := h
  exact ⟨R, hR.trans hb, fun W hW => by
    obtain ⟨r, hr, g, hg, e⟩ := h W (h𝒲 hW)
    exact ⟨r, hr, g, hG hg, e⟩⟩

/-- Monotonicity of `AlgOrbitBound`: enlarge the group and the bound, shrink the set of subalgebras. -/
theorem AlgOrbitBound.mono {G G' : Subgroup (GL ι K)} {𝒞 𝒞' : Set (Subalgebra K (Matrix ι ι K))}
    {b b' : ℕ} (h : AlgOrbitBound G 𝒞 b) (hG : G ≤ G') (h𝒞 : 𝒞' ⊆ 𝒞) (hb : b ≤ b') :
    AlgOrbitBound G' 𝒞' b' := by
  obtain ⟨R, hR, h⟩ := h
  exact ⟨R, hR.trans hb, fun C hC => by
    obtain ⟨r, hr, g, hg, e⟩ := h C (h𝒞 hC)
    exact ⟨r, hr, g, hG hg, e⟩⟩

/-- Monotonicity of `SubgroupOrbitBound`: enlarge the group and the bound, shrink the set of subgroups. -/
theorem SubgroupOrbitBound.mono {G G' : Subgroup (GL ι K)} {𝒮 𝒮' : Set (Subgroup (GL ι K))}
    {b b' : ℕ} (h : SubgroupOrbitBound G 𝒮 b) (hG : G ≤ G') (h𝒮 : 𝒮' ⊆ 𝒮) (hb : b ≤ b') :
    SubgroupOrbitBound G' 𝒮' b' := by
  obtain ⟨R, hR, h⟩ := h
  exact ⟨R, hR.trans hb, fun Y hY => by
    obtain ⟨r, hr, g, hg, e⟩ := h Y (h𝒮 hY)
    exact ⟨r, hr, g, hG hg, e⟩⟩

/-- The case 2a family `ctr2a P` is monotone in the subgroup `P`. -/
theorem ctr2a_mono {P P' : Subgroup (GL ι K)} (h : P ≤ P') : ctr2a P ⊆ ctr2a P' := by
  rintro C ⟨H, hH, h1, h2, rfl⟩; exact ⟨H, hH.trans h, h1, h2, rfl⟩

/-- The case 2b family `ctr2b P` is monotone in the subgroup `P`. -/
theorem ctr2b_mono {P P' : Subgroup (GL ι K)} (h : P ≤ P') : ctr2b P ⊆ ctr2b P' := by
  rintro C ⟨H, hH, h1, h2, h3, rfl⟩; exact ⟨H, hH.trans h, h1, h2, h3, rfl⟩

/-- The case 2c family `comm2c P` is monotone in the subgroup `P`. -/
theorem comm2c_mono {P P' : Subgroup (GL ι K)} (h : P ≤ P') : comm2c P ⊆ comm2c P' := by
  rintro C ⟨H, hH, h1, h2, h3, rfl⟩; exact ⟨H, hH.trans h, h1, h2, h3, rfl⟩

end NikolovSegal.MS.Forms

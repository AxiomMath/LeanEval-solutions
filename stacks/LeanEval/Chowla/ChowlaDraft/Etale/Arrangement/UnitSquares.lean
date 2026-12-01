module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Basic
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Pic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Units of `Γ(U)` modulo squares

Pure algebra: the units of the localisation of a UFD at a product of primes.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace ChowlaDraft

section Algebra

variable {P : Type*} [CommRing P] [IsDomain P] [UniqueFactorizationMonoid P] {ι : Type*}

/-- A divisor of `∏ π_k ^ N` (the `π_k` primes or units) is a unit times `∏ π_k ^ b_k`. -/
lemma exists_eq_unit_mul_prod_pow_of_dvd [DecidableEq ι] (s : Finset ι) (π : ι → P)
    (hπ : ∀ k ∈ s, Prime (π k) ∨ IsUnit (π k)) (N : ℕ) (p : P) (hp : p ∣ ∏ k ∈ s, π k ^ N) :
    ∃ (v : Pˣ) (b : ι → ℕ), p = v * ∏ k ∈ s, π k ^ b k := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    simp only [Finset.prod_empty] at hp ⊢
    obtain ⟨v, hv⟩ := isUnit_of_dvd_one hp
    exact ⟨v, 0, by simp [← hv]⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hp
    obtain ⟨p1, p2, h1, h2, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hp
    obtain ⟨v2, b', hb'⟩ := ih (fun k hk => hπ k (Finset.mem_insert_of_mem hk)) p2 h2
    have : ∃ (v1 : Pˣ) (n : ℕ), p1 = v1 * π a ^ n := by
      rcases hπ a (Finset.mem_insert_self _ _) with hpr | hu
      · obtain ⟨n, -, hn⟩ := (dvd_prime_pow hpr N).1 h1
        obtain ⟨v, hv⟩ := hn.symm
        exact ⟨v, n, by rw [mul_comm]; exact hv.symm⟩
      · have : IsUnit p1 := isUnit_of_dvd_unit h1 (hu.pow N)
        obtain ⟨v, hv⟩ := this
        exact ⟨v, 0, by simp [← hv]⟩
    obtain ⟨v1, n, hn⟩ := this
    refine ⟨v1 * v2, fun k => if k = a then n else b' k, ?_⟩
    rw [Finset.prod_insert ha, hn, hb']
    have : ∏ k ∈ s, π k ^ (if k = a then n else b' k) = ∏ k ∈ s, π k ^ b' k :=
      Finset.prod_congr rfl fun k hk => by
        rw [if_neg (by rintro rfl; exact ha hk)]
    rw [this]
    simp only [if_true, Units.val_mul]
    ring

variable {R : Type*} [CommRing R] [Algebra P R]

/-- **Units of a localisation at a product of primes.**  Every unit of `R = P[1/∏ π_k]` is a unit
of `P` times a product of integer powers of the (now invertible) `π_k`. -/
lemma exists_unit_eq_mul_prod_zpow [DecidableEq ι] (s : Finset ι) (π : ι → P)
    (hπ : ∀ k ∈ s, Prime (π k) ∨ IsUnit (π k)) [IsLocalization.Away (∏ k ∈ s, π k) R]
    (w : ι → Rˣ) (hw : ∀ k ∈ s, (w k : R) = algebraMap P R (π k)) (g : Rˣ) :
    ∃ (v : Pˣ) (a : ι → ℤ), g = Units.map (algebraMap P R : P →* R) v * ∏ k ∈ s, w k ^ a k := by
  set ρ := ∏ k ∈ s, π k with hρ
  have hρ0 : ρ ≠ 0 := by
    rw [hρ, Finset.prod_ne_zero_iff]
    intro k hk
    rcases hπ k hk with h | h
    · exact h.ne_zero
    · exact h.ne_zero
  have hρu : IsUnit (algebraMap P R ρ) := IsLocalization.Away.algebraMap_isUnit ρ
  have hinj : Function.Injective (algebraMap P R) := by
    refine IsLocalization.injective R (M := Submonoid.powers ρ) ?_
    exact powers_le_nonZeroDivisors_of_noZeroDivisors hρ0
  -- write `g = x / ρ^n`
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers ρ) (g : R)
  obtain ⟨⟨y, ⟨_, m, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers ρ) ((g⁻¹ : Rˣ) : R)
  simp only at hx hy
  -- `x * y = ρ ^ (n + m)`
  have hxy : x * y = ρ ^ (n + m) := by
    apply hinj
    have h1 : (g : R) * algebraMap P R (ρ ^ n) = algebraMap P R x := hx
    have h2 : ((g⁻¹ : Rˣ) : R) * algebraMap P R (ρ ^ m) = algebraMap P R y := hy
    rw [map_mul, ← h1, ← h2, map_pow, map_pow, pow_add]
    calc (g : R) * algebraMap P R ρ ^ n * (((g⁻¹ : Rˣ) : R) * algebraMap P R ρ ^ m)
        = ((g : R) * ((g⁻¹ : Rˣ) : R)) * (algebraMap P R ρ ^ n * algebraMap P R ρ ^ m) := by ring
      _ = _ := by simp
  have hdvd : x ∣ ∏ k ∈ s, π k ^ (n + m) := by
    rw [Finset.prod_pow, ← hρ, ← hxy]; exact dvd_mul_right _ _
  obtain ⟨v, b, hb⟩ := exists_eq_unit_mul_prod_pow_of_dvd s π hπ (n + m) x hdvd
  refine ⟨v, fun k => (b k : ℤ) - n, ?_⟩
  have hun : IsUnit (algebraMap P R ρ ^ n) := hρu.pow n
  -- compare after multiplying by `ρ ^ n`
  have hwπ : ∀ k ∈ s, ((w k : Rˣ) : R) = algebraMap P R (π k) := hw
  have key : (g : R) * algebraMap P R ρ ^ n =
      ((Units.map (algebraMap P R : P →* R) v * ∏ k ∈ s, w k ^ ((b k : ℤ) - n) : Rˣ) : R) *
        algebraMap P R ρ ^ n := by
    have e1 : (g : R) * algebraMap P R ρ ^ n = algebraMap P R x := by
      rw [← map_pow]; exact hx
    rw [e1, hb, map_mul, map_prod]
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, map_pow]
    have hprod : ((∏ k ∈ s, w k ^ ((b k : ℤ) - n) : Rˣ) : R) * algebraMap P R ρ ^ n =
        ∏ k ∈ s, algebraMap P R (π k) ^ b k := by
      rw [hρ, map_prod, ← Finset.prod_pow, Units.coe_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [← hwπ k hk, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
        ← zpow_add, ← Units.val_pow_eq_pow_val]
      simp
    rw [mul_assoc, hprod]
  exact Units.ext ((hun.mul_left_inj).1 key)

end Algebra

namespace GenPosArrangement

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r)

open Arrangement

/-- The unit `ℓ_i / ℓ_j` of `Γ(U, ⊤)`. -/
noncomputable def unitU (i j : Fin (r + 1)) : Γ(A.U, ⊤)ˣ :=
  Units.map (A.U.presheaf.map (eqToHom (by simp)).op).hom.toMonoidHom
    (Units.map (A.ι.app A.opens).hom.toMonoidHom
      (A.isUnit_ratioOn A.opens j i (A.opens_le_chart j) (A.opens_le_chart i)).unit)

/-- The section `ℓ_k/ℓ_j` of `D₊(ℓ_j)` pulled back to a scheme-open `V ⊂ D₊(ℓ_j)`, as a section of
`V` itself. -/
noncomputable def ratioT (V : (ProjSpace K t).Opens) (j : Fin (r + 1)) (hV : V ≤ A.chart j)
    (k : Fin (r + 1)) : Γ(V.toScheme, ⊤) :=
  V.ι.appLE (A.chart j) ⊤ (fun p _ => hV p.2) (A.ratio k j)

lemma appLE_ratioOn (V : (ProjSpace K t).Opens) (j : Fin (r + 1)) (hV : V ≤ A.chart j)
    (k : Fin (r + 1)) :
    V.ι.appLE V ⊤ (fun p _ => p.2) (A.ratioOn V j hV k) = A.ratioT V j hV k :=
  congr($(Scheme.Hom.map_appLE V.ι (U := V) (V := ⊤) (U' := A.chart j)
      (fun p _ => p.2) (homOfLE hV).op) (A.ratio k j))

lemma coe_unitU (k j : Fin (r + 1)) :
    (A.unitU k j : Γ(A.U, ⊤)) = A.ratioT A.opens j (A.opens_le_chart j) k := by
  rw [← A.appLE_ratioOn A.opens j (A.opens_le_chart j) k]
  rfl

lemma incl_appTop_ratioT (i j : Fin (r + 1)) (hW : A.opensWithout i ≤ A.chart j) (k : Fin (r + 1)) :
    (A.incl i).appTop (A.ratioT (A.opensWithout i) j hW k) =
      A.ratioT A.opens j (A.opens_le_chart j) k := by
  have h := congr($(Scheme.Hom.appLE_comp_appLE (A.incl i) (A.opensWithout i).ι (A.chart j) ⊤ ⊤
    (fun p _ => hW p.2) (fun p _ => trivial)) (A.ratio k j))
  have e : (A.incl i).appLE ⊤ ⊤ (fun p _ => trivial) = (A.incl i).appTop := by
    exact (Scheme.Hom.app_eq_appLE _).symm
  rw [e] at h
  refine h.trans ?_
  unfold ratioT
  have : (A.incl i ≫ (A.opensWithout i).ι) = A.opens.ι := Scheme.homOfLE_ι _ _
  simp only [this]

lemma isUnit_ratioT (V : (ProjSpace K t).Opens) (j : Fin (r + 1)) (hV : V ≤ A.chart j)
    (k : Fin (r + 1)) (hk : V ≤ A.chart k) : IsUnit (A.ratioT V j hV k) := by
  rw [← A.appLE_ratioOn V j hV k]
  exact (A.isUnit_ratioOn V j k hV hk).map _

lemma opensWithout_le_chart (i k : Fin (r + 1)) (hk : k ≠ i) : A.opensWithout i ≤ A.chart k := by
  intro p hp
  exact (A.mem_opensOf_iff p _).1 hp k (by simp [hk])

/-- If the exponent of `ℓ_i/ℓ_j` is even, then `g` has even valuation along
`H_i` (`i ≠ j`): `g = s² h` with `s = z (ℓ_i/ℓ_j)^{a_i/2}` and `h = ∏_{k ≠ i, j} (ℓ_k/ℓ_j)^{a_k}` a
unit of `U_i'`. -/
theorem not_oddAlong_of_even_exponent (i j : Fin (r + 1)) (hij : i ≠ j) (g z : Γ(A.U, ⊤)ˣ)
    (a : Fin (r + 1) → ℤ) (hg : g = z ^ 2 * ∏ k ∈ Finset.univ.erase j, A.unitU k j ^ a k)
    (ha : Even (a i)) : ¬ A.OddAlong g i := by
  classical
  intro hodd
  apply hodd
  obtain ⟨m, hm⟩ := ha
  have hWj : A.opensWithout i ≤ A.chart j := A.opensWithout_le_chart i j hij.symm
  let V : Fin (r + 1) → Γ((A.opensWithout i).toScheme, ⊤)ˣ := fun k =>
    if hk : k ≠ i then
      (A.isUnit_ratioT (A.opensWithout i) j hWj k (A.opensWithout_le_chart i k hk)).unit
    else 1
  have hV : ∀ k ∈ (Finset.univ.erase j).erase i,
      Units.map (A.incl i).appTop.hom.toMonoidHom (V k) = A.unitU k j := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.1 hk).1
    ext
    simp only [V, dif_pos hki, Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec]
    rw [A.coe_unitU]
    exact A.incl_appTop_ratioT i j hWj k
  have hi : i ∈ Finset.univ.erase j := by simp [hij]
  refine ⟨((z * A.unitU i j ^ m : Γ(A.U, ⊤)ˣ) : Γ(A.U, ⊤)),
    (∏ k ∈ (Finset.univ.erase j).erase i, V k ^ a k), ?_⟩
  have key : g = (z * A.unitU i j ^ m) ^ 2 *
      Units.map (A.incl i).appTop.hom.toMonoidHom
        (∏ k ∈ (Finset.univ.erase j).erase i, V k ^ a k) := by
    rw [map_prod, hg, ← Finset.mul_prod_erase _ _ hi]
    have : ∏ k ∈ (Finset.univ.erase j).erase i,
        Units.map (A.incl i).appTop.hom.toMonoidHom (V k ^ a k) =
        ∏ k ∈ (Finset.univ.erase j).erase i, A.unitU k j ^ a k :=
      Finset.prod_congr rfl fun k hk => by rw [map_zpow, hV k hk]
    have e2 : A.unitU i j ^ (m + m) = (A.unitU i j ^ m) ^ 2 := by rw [zpow_add, sq]
    rw [this, hm, e2, mul_pow, mul_assoc]
  have := congrArg (fun x : Γ(A.U, ⊤)ˣ => (x : Γ(A.U, ⊤))) key
  rw [Units.val_mul, Units.val_pow_eq_pow_val] at this
  exact this

open AffineSpace in
/-- The ring of sections of the chart `D₊(ℓ_j)` is a polynomial ring in which the ratios
`ℓ_{ι k}/ℓ_j` (for independent `ι`) are the first coordinates. -/
lemma exists_ringEquiv_chart (j : Fin (r + 1)) {m : ℕ} (hm : m ≤ t) (ι : Fin m → Fin (r + 1))
    (hι : Function.Injective ι) (hne : ∀ k, ι k ≠ j) :
    ∃ σ : MvPolynomial (ULift.{u} (Fin t)) K ≃+* Γ((A.chart j).toScheme, ⊤),
      ∀ k : Fin m, σ (MvPolynomial.X ⟨Fin.castLE hm k⟩) =
        A.ratioT (A.chart j) j le_rfl (ι k) := by
  obtain ⟨ψ, hψ, hcoord⟩ := A.exists_chartIso j hm ι hι hne
  haveI := hψ
  haveI : IsIso ψ.appTop := inferInstanceAs (IsIso (Scheme.Γ.map ψ.op))
  haveI : IsIso (SpecIso (ULift.{u} (Fin t)) (.of K)).inv.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (SpecIso (ULift.{u} (Fin t)) (.of K)).inv.op))
  refine ⟨((Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin t)) K))).symm.commRingCatIsoToRingEquiv.trans
    ((asIso (SpecIso (ULift.{u} (Fin t)) (.of K)).inv.appTop).symm.commRingCatIsoToRingEquiv.trans
      (asIso ψ.appTop).commRingCatIsoToRingEquiv)), fun k => ?_⟩
  have h1 : (asIso (SpecIso (ULift.{u} (Fin t)) (.of K)).inv.appTop).symm.commRingCatIsoToRingEquiv
      ((Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin t)) K))).symm.commRingCatIsoToRingEquiv
        (MvPolynomial.X ⟨Fin.castLE hm k⟩)) = coord _ ⟨Fin.castLE hm k⟩ := by
    have h2 := SpecIso_inv_appTop_coord (n := ULift.{u} (Fin t)) (.of K) ⟨Fin.castLE hm k⟩
    have h3 : (Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin t)) K))).symm.commRingCatIsoToRingEquiv
        (MvPolynomial.X ⟨Fin.castLE hm k⟩) =
        (SpecIso (ULift.{u} (Fin t)) (.of K)).inv.appTop (coord _ ⟨Fin.castLE hm k⟩) := by
      rw [h2]; rfl
    rw [h3]
    exact IsIso.hom_inv_id_apply (SpecIso (ULift.{u} (Fin t)) (.of K)).inv.appTop
      (coord _ ⟨Fin.castLE hm k⟩)
  exact (congrArg ψ.appTop.hom h1).trans (hcoord k)

lemma isDomain_chart (j : Fin (r + 1)) : IsDomain Γ((A.chart j).toScheme, ⊤) := by
  obtain ⟨σ, -⟩ := A.exists_ringEquiv_chart j (m := 0) (Nat.zero_le _) Fin.elim0
    (fun a => a.elim0) (fun a => a.elim0)
  exact σ.symm.injective.isDomain σ.symm.toRingHom

lemma prime_ratioT_chart (ht : 1 ≤ t) (j k : Fin (r + 1)) (hk : k ≠ j) :
    Prime (A.ratioT (A.chart j) j le_rfl k) := by
  obtain ⟨σ, hσ⟩ := A.exists_ringEquiv_chart j (m := 1) ht (fun _ => k)
    (fun a b _ => Subsingleton.elim a b) (fun _ => hk)
  rw [← hσ 0]
  exact (MulEquiv.prime_iff σ.toMulEquiv).2 MvPolynomial.X_prime

lemma isUnit_ratioT_chart (ht : t = 0) (j k : Fin (r + 1)) :
    IsUnit (A.ratioT (A.chart j) j le_rfl k) :=
  A.isUnit_ratioT _ j le_rfl k (fun x _ => A.mem_chart_of_eq_zero ht k x)

lemma exists_sq_unit_chart [IsAlgClosed K] (j : Fin (r + 1)) (c : Γ((A.chart j).toScheme, ⊤)ˣ) :
    ∃ y : Γ((A.chart j).toScheme, ⊤)ˣ, c = y ^ 2 := by
  obtain ⟨σ, -⟩ := A.exists_ringEquiv_chart j (m := 0) (Nat.zero_le _) Fin.elim0
    (fun a => a.elim0) (fun a => a.elim0)
  have hu : IsUnit (σ.symm (c : Γ((A.chart j).toScheme, ⊤))) := c.isUnit.map σ.symm
  obtain ⟨a, ha1, ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
  have ha0 : a ≠ 0 := ha1.ne_zero
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by norm_num)
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply ha0
    rw [← hb]; simp
  refine ⟨Units.map σ.toRingHom.toMonoidHom
    (Units.map (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin t)) K).toMonoidHom
      (Units.mk0 b hb0)), ?_⟩
  ext
  apply σ.symm.injective
  rw [ha, Units.val_pow_eq_pow_val, map_pow, ← hb]
  show _ = (σ.symm (σ (MvPolynomial.C b))) ^ 2
  rw [RingEquiv.symm_apply_apply, map_pow]

/-- Restriction of sections from the chart `D₊(ℓ_j)` to `U`. -/
noncomputable def chartRes (j : Fin (r + 1)) : Γ((A.chart j).toScheme, ⊤) →+* Γ(A.U, ⊤) :=
  ((ProjSpace K t).homOfLE (A.opens_le_chart j)).appTop.hom

lemma chartRes_ratioT (j k : Fin (r + 1)) :
    A.chartRes j (A.ratioT (A.chart j) j le_rfl k) =
      A.ratioT A.opens j (A.opens_le_chart j) k := by
  have h := congr($(Scheme.Hom.appLE_comp_appLE ((ProjSpace K t).homOfLE (A.opens_le_chart j))
    (A.chart j).ι (A.chart j) ⊤ ⊤ (fun p _ => p.2) (fun p _ => trivial)) (A.ratio k j))
  have e : ((ProjSpace K t).homOfLE (A.opens_le_chart j)).appLE ⊤ ⊤ (fun p _ => trivial) =
      ((ProjSpace K t).homOfLE (A.opens_le_chart j)).appTop :=
    (Scheme.Hom.app_eq_appLE _).symm
  rw [e] at h
  refine h.trans ?_
  unfold ratioT
  have : ((ProjSpace K t).homOfLE (A.opens_le_chart j) ≫ (A.chart j).ι) = A.opens.ι :=
    Scheme.homOfLE_ι _ _
  simp only [this]

lemma mem_basicOpen_prod_ratioT (j : Fin (r + 1)) (x : (A.chart j).toScheme) :
    x ∈ (A.chart j).toScheme.basicOpen (∏ k ∈ Finset.univ.erase j, A.ratioT (A.chart j) j le_rfl k) ↔
      x.1 ∈ A.opens := by
  rw [mem_basicOpen_finset_prod]
  have hk : ∀ k, x ∈ (A.chart j).toScheme.basicOpen (A.ratioT (A.chart j) j le_rfl k) ↔
      x.1 ∈ A.chart k := fun k => by
    unfold ratioT
    rw [A.basicOpen_appLE_ratio (A.chart j) j k le_rfl]
    rfl
  simp only [hk]
  change _ ↔ x.1 ∈ A.opensOf _
  rw [A.mem_opensOf_iff]
  refine ⟨fun h k _ => ?_, fun h k _ => h k (Finset.mem_univ _)⟩
  by_cases hkj : k = j
  · subst hkj; exact x.2
  · exact h k (by simp [hkj])

/-- `Γ(U)` is the localisation of `Γ(D₊(ℓ_j))` at `∏_{k ≠ j} ℓ_k/ℓ_j`. -/
theorem isLocalization_away_U (j : Fin (r + 1)) :
    @IsLocalization.Away _ _
      (∏ k ∈ Finset.univ.erase j, A.ratioT (A.chart j) j le_rfl k) Γ(A.U, ⊤) _
      (A.chartRes j).toAlgebra := by
  haveI := A.isAffine_chart j
  set S := (A.chart j).toScheme
  set f := (ProjSpace K t).homOfLE (A.opens_le_chart j) with hf
  set ρ := ∏ k ∈ Finset.univ.erase j, A.ratioT (A.chart j) j le_rfl k with hρ
  have hV : f ''ᵁ ⊤ = S.basicOpen ρ := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    ext x
    change x ∈ Set.range f.base ↔ x ∈ S.basicOpen ρ
    rw [show (x ∈ S.basicOpen ρ) ↔ x.1 ∈ A.opens from A.mem_basicOpen_prod_ratioT j x]
    constructor
    · rintro ⟨y, rfl⟩
      have h : (f y).1 = y.1 := congrArg Subtype.val
        (Scheme.homOfLE_apply' (X := ProjSpace K t) (A.opens_le_chart j) y.1 y.2)
      show (f y).1 ∈ A.opens
      rw [h]; exact y.2
    · intro hx
      refine ⟨⟨x.1, hx⟩, ?_⟩
      rw [hf, Scheme.homOfLE_apply']
      exact Subtype.ext rfl
  have hloc := (isAffineOpen_top S).isLocalization_of_eq_basicOpen ρ (V := f ''ᵁ ⊤)
    (homOfLE le_top) hV
  letI : Algebra Γ(S, ⊤) Γ(S, f ''ᵁ ⊤) := (S.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  letI : Algebra Γ(S, ⊤) Γ(A.U, ⊤) := (A.chartRes j).toAlgebra
  let e : Γ(S, f ''ᵁ ⊤) ≃ₐ[Γ(S, ⊤)] Γ(A.U, ⊤) :=
    AlgEquiv.ofRingEquiv (f := (f.appIso ⊤).commRingCatIsoToRingEquiv) (fun x => by
        have h1 := congr($(Scheme.Hom.map_appLE f (U := f ''ᵁ ⊤) (V := ⊤) (U' := ⊤)
          (Scheme.Hom.preimage_image_eq f ⊤).ge (homOfLE le_top).op) x)
        have e : Scheme.Hom.appLE f ⊤ ⊤ (fun p _ => trivial) = f.appTop :=
          (Scheme.Hom.app_eq_appLE _).symm
        rw [e] at h1
        show (f.appIso ⊤).hom _ = _
        rw [Scheme.Hom.appIso_hom']
        exact h1)
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers ρ) e

/-- Every unit of `Γ(U)` is a square times a product of powers of the
`ℓ_k/ℓ_j`, `k ≠ j` (`Γ(U)` is the localisation of the UFD `Γ(D₊(ℓ_j))` at the primes `ℓ_k/ℓ_j`;
constants are squares as `K` is algebraically closed). -/
theorem exists_eq_sq_mul_prod_unitU [IsAlgClosed K] (j : Fin (r + 1)) (g : Γ(A.U, ⊤)ˣ) :
    ∃ (z : Γ(A.U, ⊤)ˣ) (a : Fin (r + 1) → ℤ),
      g = z ^ 2 * ∏ k ∈ Finset.univ.erase j, A.unitU k j ^ a k := by
  classical
  haveI := A.isDomain_chart j
  haveI := A.uniqueFactorizationMonoid_chart j
  letI : Algebra Γ((A.chart j).toScheme, ⊤) Γ(A.U, ⊤) := (A.chartRes j).toAlgebra
  haveI := A.isLocalization_away_U j
  have hπ : ∀ k ∈ Finset.univ.erase j, Prime (A.ratioT (A.chart j) j le_rfl k) ∨
      IsUnit (A.ratioT (A.chart j) j le_rfl k) := by
    intro k hk
    by_cases ht : t = 0
    · exact Or.inr (A.isUnit_ratioT_chart ht j k)
    · exact Or.inl (A.prime_ratioT_chart (Nat.one_le_iff_ne_zero.2 ht) j k (Finset.mem_erase.1 hk).1)
  have hw : ∀ k ∈ Finset.univ.erase j, ((A.unitU k j : Γ(A.U, ⊤)ˣ) : Γ(A.U, ⊤)) =
      algebraMap Γ((A.chart j).toScheme, ⊤) Γ(A.U, ⊤) (A.ratioT (A.chart j) j le_rfl k) := by
    intro k _
    rw [A.coe_unitU, ← A.chartRes_ratioT]
    rfl
  obtain ⟨v, a, hva⟩ := exists_unit_eq_mul_prod_zpow (Finset.univ.erase j)
    (fun k => A.ratioT (A.chart j) j le_rfl k) hπ (fun k => A.unitU k j) hw g
  obtain ⟨y, rfl⟩ := A.exists_sq_unit_chart j v
  refine ⟨Units.map (algebraMap Γ((A.chart j).toScheme, ⊤) Γ(A.U, ⊤) : _ →* _) y, a, ?_⟩
  rw [hva, map_pow]

/-- **Square classes of `Γ(U)ˣ`.**  A unit `g` of `Γ(U)` which has odd valuation along every `H_i`
is the Kummer unit `∏_{i ≠ i₀} (ℓ_i/ℓ_{i₀})^{e_i}` modulo squares. -/
theorem exists_sq_mul_prod_unitU [IsAlgClosed K] (g : Γ(A.U, ⊤)ˣ) (hg : ∀ i, A.OddAlong g i)
    (i0 : Fin (r + 1)) :
    ∃ u : Γ(A.U, ⊤)ˣ, ∏ k ∈ Finset.univ.erase i0, A.unitU k i0 ^ A.exponent k = g * u ^ 2 := by
  classical
  obtain ⟨z, a, hga⟩ := A.exists_eq_sq_mul_prod_unitU i0 g
  have hodd : ∀ k ∈ Finset.univ.erase i0, Odd (a k) := by
    intro k hk
    have hk0 : k ≠ i0 := (Finset.mem_erase.1 hk).1
    by_contra hne
    exact A.not_oddAlong_of_even_exponent k i0 hk0 g z a hga (Int.not_odd_iff_even.1 hne) (hg k)
  have hev : ∀ k, ∃ m : ℤ, k ∈ Finset.univ.erase i0 → A.exponent k - a k = 2 * m := by
    intro k
    by_cases hk : k ∈ Finset.univ.erase i0
    · obtain ⟨m, hm⟩ := (A.odd_exponent k).sub_odd (hodd k hk)
      exact ⟨m, fun _ => by omega⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose m hm using hev
  refine ⟨z⁻¹ * ∏ k ∈ Finset.univ.erase i0, A.unitU k i0 ^ m k, ?_⟩
  rw [hga, mul_pow, inv_pow, ← Finset.prod_pow]
  have : ∀ k ∈ Finset.univ.erase i0, A.unitU k i0 ^ A.exponent k =
      A.unitU k i0 ^ a k * (A.unitU k i0 ^ m k) ^ 2 := by
    intro k hk
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    have := hm k hk
    push_cast
    omega
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib]
  generalize (∏ k ∈ Finset.univ.erase i0, A.unitU k i0 ^ a k) = x
  generalize (∏ k ∈ Finset.univ.erase i0, (A.unitU k i0 ^ m k) ^ 2) = y
  rw [mul_comm (z ^ 2) x, mul_assoc, mul_inv_cancel_left]

end GenPosArrangement

end ChowlaDraft

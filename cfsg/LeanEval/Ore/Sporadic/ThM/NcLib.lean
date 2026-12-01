module

public import LeanEval.Ore.Sporadic.ThM.Rep

/-!
# Th: non-conjugacy of elements `x, y ∈ M` with `x^n = y^n = z` (the involution `a`)

Any conjugator lies in `C(z) = M`; hence `x ~ y` implies the images in `A9` are conjugate
(`nc_cycle`, different cycle types) and, for the inverse pairs, an `M`-conjugator is `nfAt k * L₀ * x^i`
(`nc_inv_main`: one lift `L₀` of a coset representative and the 512 normal forms).
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.Sporadic.Th.Max3.AltQuot

theorem conj_cent_aux {G : Type*} [Group G] {x y g z : G} {n : ℕ} (hx : x ^ n = z) (hy : y ^ n = z)
    (h : g * x * g⁻¹ = y) : g * z = z * g := by
  have h1 : g * z * g⁻¹ = z := by
    calc g * z * g⁻¹ = g * x ^ n * g⁻¹ := by rw [hx]
      _ = (g * x * g⁻¹) ^ n := by rw [conj_pow]
      _ = z := by rw [h, hy]
  calc g * z = g * z * g⁻¹ * g := by group
    _ = z * g := by rw [h1]

theorem conj_mem_M {x y g : J} {n : ℕ} (hx : x ^ n = z) (hy : y ^ n = z) (h : g * x * g⁻¹ = y) :
    g ∈ M := by
  have h1 := conj_cent_aux hx hy h
  rw [z_eq_a] at h1
  have h2 : g ∈ Subgroup.centralizer ({a} : Set J) :=
    Subgroup.mem_centralizer_singleton_iff.2 h1
  rwa [centralizer_a_eq_M_kernel] at h2

theorem nc_cycle {W1 W2 : List Gen} {n : ℕ} (h1 : wordProd W1 ^ n = z) (h2 : wordProd W2 ^ n = z)
    (hc : ((W1.map (Gen.eval aPerm bPerm)).prod).cycleType ≠
      ((W2.map (Gen.eval aPerm bPerm)).prod).cycleType) :
    ¬ IsConj (wordProd W1) (wordProd W2) := by
  intro hconj
  obtain ⟨g, hg⟩ := isConj_iff.1 hconj
  have hgM := conj_mem_M h1 h2 hg
  let f : ↥M →* alternatingGroup (Fin 9) := (kappa : _ ≃* alternatingGroup (Fin 9)).toMonoidHom.comp proj
  have e : (⟨g, hgM⟩ : ↥M) * ⟨wordProd W1, wordProd_mem_M W1⟩ * (⟨g, hgM⟩ : ↥M)⁻¹ =
      ⟨wordProd W2, wordProd_mem_M W2⟩ := Subtype.ext hg
  have e2 := congrArg (fun t => ((f t : alternatingGroup (Fin 9)) : Equiv.Perm (Fin 9))) e
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] at e2
  have k1 : ((f ⟨wordProd W1, wordProd_mem_M W1⟩ : alternatingGroup (Fin 9)) : Equiv.Perm (Fin 9)) =
      (W1.map (Gen.eval aPerm bPerm)).prod := kappa_proj_wordProd W1
  have k2 : ((f ⟨wordProd W2, wordProd_mem_M W2⟩ : alternatingGroup (Fin 9)) : Equiv.Perm (Fin 9)) =
      (W2.map (Gen.eval aPerm bPerm)).prod := kappa_proj_wordProd W2
  rw [k1, k2] at e2
  have := (Equiv.Perm.cycleType_conj :
    (((f ⟨g, hgM⟩ : alternatingGroup (Fin 9)) : Equiv.Perm (Fin 9)) * (W1.map (Gen.eval aPerm bPerm)).prod *
      (((f ⟨g, hgM⟩ : alternatingGroup (Fin 9)) : Equiv.Perm (Fin 9)))⁻¹).cycleType =
      (W1.map (Gen.eval aPerm bPerm)).prod.cycleType)
  rw [e2] at this
  exact hc this.symm

theorem coset_pow {G : Type*} [Group G] [Finite G] {a b m0 : G} (h0 : m0 * a * m0⁻¹ = b) {n : ℕ}
    (hC : Nat.card (Subgroup.centralizer ({a} : Set G)) ≤ n) (hord : orderOf a = n) {m : G}
    (hm : m * a * m⁻¹ = b) : ∃ i : ℤ, m = m0 * a ^ i := by
  have hu : m0⁻¹ * m ∈ Subgroup.centralizer ({a} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h1 : m * a = b * m := by rw [← hm]; group
    have h2 : m0 * a = b * m0 := by rw [← h0]; group
    calc m0⁻¹ * m * a = m0⁻¹ * (b * m) := by rw [mul_assoc, h1]
      _ = m0⁻¹ * (m0 * a * m0⁻¹) * m := by rw [h0]; group
      _ = a * (m0⁻¹ * m) := by group
  have hle : Subgroup.zpowers a ≤ Subgroup.centralizer ({a} : Set G) := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.mem_centralizer_singleton_iff.2 rfl
  have heq : Subgroup.zpowers a = Subgroup.centralizer ({a} : Set G) := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Nat.card_zpowers, hord]; exact hC
  rw [← heq] at hu
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hu
  exact ⟨i, by rw [hi]; group⟩

theorem nc_inv_abs {G A : Type*} [Group G] [Group A] [Finite A] (M : Subgroup G) (f : ↥M →* A)
    (nf : Fin 512 → G) (hker : ∀ m : ↥M, f m = 1 → ∃ k, nf k = (m : G))
    {x y L : G} (hxM : x ∈ M) (hyM : y ∈ M) (hLM : L ∈ M)
    (hconjM : ∀ g, g * x * g⁻¹ = y → g ∈ M) (n : ℕ) (σ τ m0 : A)
    (hσ : f ⟨x, hxM⟩ = σ) (hτ : f ⟨y, hyM⟩ = τ) (hm0 : f ⟨L, hLM⟩ = m0)
    (h0 : m0 * σ * m0⁻¹ = τ) (hord : orderOf σ = n)
    (hC : Nat.card (Subgroup.centralizer ({σ} : Set A)) ≤ n)
    (hne : ∀ k : Fin 512, nf k * L * x ≠ y * (nf k * L)) : ¬ IsConj x y := by
  intro hconj
  obtain ⟨g, hg⟩ := isConj_iff.1 hconj
  have hgM := hconjM g hg
  set X : ↥M := ⟨x, hxM⟩ with hX
  set Y : ↥M := ⟨y, hyM⟩ with hY
  set Gg : ↥M := ⟨g, hgM⟩ with hGg
  set L' : ↥M := ⟨L, hLM⟩ with hL'
  have e : Gg * X * Gg⁻¹ = Y := Subtype.ext hg
  have e1 : f Gg * σ * (f Gg)⁻¹ = τ := by
    have := congrArg f e
    rw [map_mul, map_mul, map_inv, hσ, hτ] at this
    exact this
  obtain ⟨i, hi⟩ := coset_pow h0 hC hord e1
  have hG2 : f (Gg * (X ^ i)⁻¹) = m0 := by
    rw [map_mul, map_inv, map_zpow, hσ, hi]; group
  have hq : f (Gg * (X ^ i)⁻¹ * L'⁻¹) = 1 := by
    rw [map_mul, hG2, map_inv, hm0]; group
  obtain ⟨k, hk⟩ := hker _ hq
  have hG2J : ((Gg * (X ^ i)⁻¹ : ↥M) : G) = nf k * L := by
    rw [hk]
    have : (L' : G) = L := rfl
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, this]
    group
  have hconj2 : (Gg * (X ^ i)⁻¹) * X = Y * (Gg * (X ^ i)⁻¹) := by
    have eGX : Gg * X = Y * Gg := by rw [← e]; group
    have hc : Commute ((X ^ i)⁻¹) X := ((Commute.refl X).zpow_left i).inv_left
    calc Gg * (X ^ i)⁻¹ * X = Gg * ((X ^ i)⁻¹ * X) := by rw [mul_assoc]
      _ = Gg * (X * (X ^ i)⁻¹) := by rw [hc.eq]
      _ = (Gg * X) * (X ^ i)⁻¹ := by rw [mul_assoc]
      _ = Y * Gg * (X ^ i)⁻¹ := by rw [eGX]
      _ = Y * (Gg * (X ^ i)⁻¹) := by rw [mul_assoc]
  have := congrArg Subtype.val hconj2
  apply hne k
  rw [← hG2J]
  simpa using this

end CFSG.LeanEval.Ore.ThM

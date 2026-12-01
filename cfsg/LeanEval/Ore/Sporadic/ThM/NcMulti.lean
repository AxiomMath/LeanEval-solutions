module

public import LeanEval.Ore.Sporadic.ThM.NcInv

/-!
# Th: non-conjugacy in `M` through several lifts (general even pairs)

`nc_words_cov`: `x = wordProd W1 ≁ y = wordProd W2` provided every even permutation conjugating `σ₁` to `σ₂`
is `(image of a listed lift) · σ₁^i`, and no `nfAt k * L` (`L` a listed lift) conjugates `x` to `y`.
`perm_cov`: the permutations conjugating `σ` to `τ` are `m₀ · c · σ^i` for `c` in a list of coset
representatives of `⟨σ⟩` in the centraliser (by counting).
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.Sporadic.Th.Max3.AltQuot

theorem nc_abs_cov {G A : Type*} [Group G] [Group A] [Finite A] (M : Subgroup G) (f : ↥M →* A)
    (nf : Fin 512 → G) (hker : ∀ m : ↥M, f m = 1 → ∃ k, nf k = (m : G))
    {x y : G} (hxM : x ∈ M) (hyM : y ∈ M) (hconjM : ∀ g, g * x * g⁻¹ = y → g ∈ M)
    (Ls : List G) (σ τ : A) (hσ : f ⟨x, hxM⟩ = σ) (hτ : f ⟨y, hyM⟩ = τ)
    (hcov : ∀ m : A, m * σ * m⁻¹ = τ → ∃ L ∈ Ls, ∃ hL : L ∈ M, ∃ i : ℤ, m = f ⟨L, hL⟩ * σ ^ i)
    (hne : ∀ L ∈ Ls, ∀ k : Fin 512, nf k * L * x ≠ y * (nf k * L)) : ¬ IsConj x y := by
  intro hconj
  obtain ⟨g, hg⟩ := isConj_iff.1 hconj
  have hgM := hconjM g hg
  set X : ↥M := ⟨x, hxM⟩ with hX
  set Y : ↥M := ⟨y, hyM⟩ with hY
  set Gg : ↥M := ⟨g, hgM⟩ with hGg
  have e : Gg * X * Gg⁻¹ = Y := Subtype.ext hg
  have e1 : f Gg * σ * (f Gg)⁻¹ = τ := by
    have := congrArg f e
    rw [map_mul, map_mul, map_inv, hσ, hτ] at this
    exact this
  obtain ⟨L, hLs, hLM, i, hi⟩ := hcov _ e1
  set L' : ↥M := ⟨L, hLM⟩ with hL'
  have hG2 : f (Gg * (X ^ i)⁻¹) = f L' := by
    rw [map_mul, map_inv, map_zpow, hσ, hi]; group
  have hq : f (Gg * (X ^ i)⁻¹ * L'⁻¹) = 1 := by
    rw [map_mul, hG2, map_inv]; group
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
  apply hne L hLs k
  rw [← hG2J]
  simpa using this

theorem nc_words_cov (W1 W2 : List Gen) (n : ℕ) (hx : wordProd W1 ^ n = z) (hy : wordProd W2 ^ n = z)
    (Lws : List (List Gen))
    (hcov : ∀ m : alternatingGroup (Fin 9),
      (m : Equiv.Perm (Fin 9)) * (W1.map (Gen.eval aPerm bPerm)).prod * (m : Equiv.Perm (Fin 9))⁻¹ =
        (W2.map (Gen.eval aPerm bPerm)).prod →
      ∃ Lw ∈ Lws, ∃ i : ℤ, (m : Equiv.Perm (Fin 9)) =
        (Lw.map (Gen.eval aPerm bPerm)).prod * (W1.map (Gen.eval aPerm bPerm)).prod ^ i)
    (hne : ∀ Lw ∈ Lws, ∀ k : Fin 512,
      nfAt k * wordProd Lw * wordProd W1 ≠ wordProd W2 * (nfAt k * wordProd Lw)) :
    ¬ IsConj (wordProd W1) (wordProd W2) := by
  let f : ↥M →* alternatingGroup (Fin 9) :=
    (kappa : _ ≃* alternatingGroup (Fin 9)).toMonoidHom.comp proj
  have hf : ∀ w : List Gen, ((f ⟨wordProd w, wordProd_mem_M w⟩ : alternatingGroup (Fin 9)) :
      Equiv.Perm (Fin 9)) = (w.map (Gen.eval aPerm bPerm)).prod := fun w => kappa_proj_wordProd w
  refine nc_abs_cov M f nfAt ?_ (wordProd_mem_M W1) (wordProd_mem_M W2)
    (fun g hg => conj_mem_M hx hy hg) (Lws.map wordProd)
    (f ⟨wordProd W1, wordProd_mem_M W1⟩) (f ⟨wordProd W2, wordProd_mem_M W2⟩) rfl rfl ?_ ?_
  · intro m hm
    have h1 : proj m = 1 := (kappa.map_eq_one_iff).1 hm
    exact InvRep.exists_nfAt_eq (proj_eq_one_iff.1 h1)
  · intro m hm
    have hm' : (m : Equiv.Perm (Fin 9)) * (W1.map (Gen.eval aPerm bPerm)).prod *
        (m : Equiv.Perm (Fin 9))⁻¹ = (W2.map (Gen.eval aPerm bPerm)).prod := by
      have := congrArg (fun t : alternatingGroup (Fin 9) => (t : Equiv.Perm (Fin 9))) hm
      simpa [hf] using this
    obtain ⟨Lw, hLw, i, hi⟩ := hcov m hm'
    refine ⟨wordProd Lw, List.mem_map.2 ⟨Lw, hLw, rfl⟩, wordProd_mem_M Lw, i, ?_⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_zpow, hf]
    rw [hi]
  · intro L hL k
    obtain ⟨Lw, hLw, rfl⟩ := List.mem_map.1 hL
    exact hne Lw hLw k

/-- the elements `c * σ^i` (`c ∈ cs`, `i < d`) -/
@[expose] def cosetList (σ : Equiv.Perm (Fin 9)) (d : ℕ) (cs : List (Equiv.Perm (Fin 9))) :
    List (Equiv.Perm (Fin 9)) :=
  cs.flatMap fun c => (List.range d).map fun i => c * σ ^ i

theorem perm_cov (σ τ m0 : Equiv.Perm (Fin 9)) (h0 : m0 * σ * m0⁻¹ = τ) (d : ℕ)
    (cs : List (Equiv.Perm (Fin 9))) (hcomm : ∀ c ∈ cs, c * σ = σ * c)
    (hnd : (cosetList σ d cs).Nodup)
    (hcard : Nat.card (Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin 9)))) ≤
      (cosetList σ d cs).length)
    (m : Equiv.Perm (Fin 9)) (hm : m * σ * m⁻¹ = τ) :
    ∃ c ∈ cs, ∃ i : ℕ, m = m0 * c * σ ^ i := by
  classical
  have hu : (m0⁻¹ * m) * σ = σ * (m0⁻¹ * m) := by
    have h1 : m * σ = τ * m := by rw [← hm]; group
    calc m0⁻¹ * m * σ = m0⁻¹ * (m * σ) := by rw [mul_assoc]
      _ = m0⁻¹ * (τ * m) := by rw [h1]
      _ = m0⁻¹ * ((m0 * σ * m0⁻¹) * m) := by rw [h0]
      _ = σ * (m0⁻¹ * m) := by group
  let S : Finset (Equiv.Perm (Fin 9)) := (cosetList σ d cs).toFinset
  let C : Finset (Equiv.Perm (Fin 9)) := Finset.univ.filter fun u => u * σ = σ * u
  have hSC : S ⊆ C := by
    intro u hu'
    simp only [S, cosetList, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_range] at hu'
    obtain ⟨c, hc, i, hi, rfl⟩ := hu'
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    calc c * σ ^ i * σ = c * (σ ^ i * σ) := by rw [mul_assoc]
      _ = c * (σ * σ ^ i) := by rw [← pow_succ, ← pow_succ']
      _ = c * σ * σ ^ i := by rw [mul_assoc]
      _ = σ * c * σ ^ i := by rw [hcomm c hc]
      _ = σ * (c * σ ^ i) := by rw [mul_assoc]
  have hCcard : C.card = Nat.card (Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin 9)))) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext u
    simp [C, Subgroup.mem_centralizer_singleton_iff]
  have hScard : S.card = (cosetList σ d cs).length := List.toFinset_card_of_nodup hnd
  have hSeq : S = C := Finset.eq_of_subset_of_card_le hSC (by rw [hCcard, hScard]; exact hcard)
  have hmem : m0⁻¹ * m ∈ S := by
    rw [hSeq]; simp [C, hu]
  simp only [S, cosetList, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
  obtain ⟨c, hc, i, hi, he⟩ := hmem
  refine ⟨c, hc, i, ?_⟩
  have : m = m0 * (c * σ ^ i) := by rw [he]; group
  rw [this, mul_assoc]

theorem hcov_of (W1 W2 : List Gen) (Lws : List (List Gen)) (m0 : Equiv.Perm (Fin 9)) (d : ℕ)
    (cs : List (Equiv.Perm (Fin 9)))
    (hσ : (W1.map (Gen.eval aPerm bPerm)).prod ∈ alternatingGroup (Fin 9))
    (h0 : m0 * (W1.map (Gen.eval aPerm bPerm)).prod * m0⁻¹ = (W2.map (Gen.eval aPerm bPerm)).prod)
    (hcomm : ∀ c ∈ cs, c * (W1.map (Gen.eval aPerm bPerm)).prod = (W1.map (Gen.eval aPerm bPerm)).prod * c)
    (hnd : (cosetList (W1.map (Gen.eval aPerm bPerm)).prod d cs).Nodup)
    (hcard : Nat.card (Subgroup.centralizer ({(W1.map (Gen.eval aPerm bPerm)).prod} :
      Set (Equiv.Perm (Fin 9)))) ≤ (cosetList (W1.map (Gen.eval aPerm bPerm)).prod d cs).length)
    (hLift : ∀ c ∈ cs, m0 * c ∈ alternatingGroup (Fin 9) →
      ∃ Lw ∈ Lws, (Lw.map (Gen.eval aPerm bPerm)).prod = m0 * c) :
    ∀ m : alternatingGroup (Fin 9),
      (m : Equiv.Perm (Fin 9)) * (W1.map (Gen.eval aPerm bPerm)).prod * (m : Equiv.Perm (Fin 9))⁻¹ =
        (W2.map (Gen.eval aPerm bPerm)).prod →
      ∃ Lw ∈ Lws, ∃ i : ℤ, (m : Equiv.Perm (Fin 9)) =
        (Lw.map (Gen.eval aPerm bPerm)).prod * (W1.map (Gen.eval aPerm bPerm)).prod ^ i := by
  intro m hm
  obtain ⟨c, hc, i, hi⟩ := perm_cov _ _ m0 h0 d cs hcomm hnd hcard m hm
  have hmA : (m : Equiv.Perm (Fin 9)) ∈ alternatingGroup (Fin 9) := m.2
  have hm0c : m0 * c ∈ alternatingGroup (Fin 9) := by
    have : m0 * c = (m : Equiv.Perm (Fin 9)) * ((W1.map (Gen.eval aPerm bPerm)).prod ^ i)⁻¹ := by
      rw [hi]; group
    rw [this]
    exact mul_mem hmA (inv_mem (pow_mem hσ i))
  obtain ⟨Lw, hLw, he⟩ := hLift c hc hm0c
  exact ⟨Lw, hLw, i, by rw [he, zpow_natCast]; exact hi⟩

theorem nc_pair_gen (W1 W2 : List Gen) (n : ℕ) (hx : wordProd W1 ^ n = z) (hy : wordProd W2 ^ n = z)
    (ls1 ls2 : List (List (Fin 9))) (c9 : ℕ)
    (hnd1 : ∀ l ∈ ls1, l.Nodup ∧ 2 ≤ l.length)
    (hd1 : (ls1.map List.formPerm).Pairwise Equiv.Perm.Disjoint)
    (hc1 : Nat.factorial (Fintype.card (Fin 9) - (ls1.map List.length).sum) * (ls1.map List.length).prod *
      ∏ n ∈ (ls1.map List.length).toFinset, Nat.factorial ((ls1.map List.length).count n) = c9)
    (hσe1 : (W1.map (Gen.eval aPerm bPerm)).prod = (ls1.map List.formPerm).prod)
    (hσe2 : (W2.map (Gen.eval aPerm bPerm)).prod = (ls2.map List.formPerm).prod)
    (hσ : (ls1.map List.formPerm).prod ∈ alternatingGroup (Fin 9))
    (m0 : Equiv.Perm (Fin 9))
    (h0 : m0 * (ls1.map List.formPerm).prod * m0⁻¹ = (ls2.map List.formPerm).prod)
    (d : ℕ) (cs : List (Equiv.Perm (Fin 9)))
    (hcomm : (cs.all fun c => decide (c * (ls1.map List.formPerm).prod =
      (ls1.map List.formPerm).prod * c)) = true)
    (hnd : (cosetList (ls1.map List.formPerm).prod d cs).Nodup)
    (hlen : c9 ≤ (cosetList (ls1.map List.formPerm).prod d cs).length)
    (Lws : List (List Gen))
    (hLift : (cs.all fun c => !decide (Equiv.Perm.sign (m0 * c) = 1) ||
      Lws.any fun Lw => decide ((Lw.map (Gen.eval aPerm bPerm)).prod = m0 * c)) = true)
    (hne : ∀ Lw ∈ Lws, ∀ k : Fin 512,
      nfAt k * wordProd Lw * wordProd W1 ≠ wordProd W2 * (nfAt k * wordProd Lw)) :
    ¬ IsConj (wordProd W1) (wordProd W2) := by
  have hcard : Nat.card (Subgroup.centralizer ({(W1.map (Gen.eval aPerm bPerm)).prod} :
      Set (Equiv.Perm (Fin 9)))) ≤ (cosetList (W1.map (Gen.eval aPerm bPerm)).prod d cs).length := by
    rw [hσe1]
    have := card_cent_perm9 ls1 c9 hnd1 hd1 hc1
    rw [this]; exact hlen
  have hcomm' : ∀ c ∈ cs, c * (ls1.map List.formPerm).prod = (ls1.map List.formPerm).prod * c := by
    intro c hc
    simpa using (List.all_eq_true.1 hcomm) c hc
  have hLift' : ∀ c ∈ cs, m0 * c ∈ alternatingGroup (Fin 9) →
      ∃ Lw ∈ Lws, (Lw.map (Gen.eval aPerm bPerm)).prod = m0 * c := by
    intro c hc hmem
    have h := List.all_eq_true.1 hLift c hc
    rw [Equiv.Perm.mem_alternatingGroup] at hmem
    simpa [hmem] using h
  refine nc_words_cov W1 W2 n hx hy Lws
    (hcov_of W1 W2 Lws m0 d cs (by rw [hσe1]; exact hσ) (by rw [hσe1, hσe2]; exact h0)
      (by rw [hσe1]; exact hcomm') (by rw [hσe1]; exact hnd) hcard hLift') hne

end CFSG.LeanEval.Ore.ThM

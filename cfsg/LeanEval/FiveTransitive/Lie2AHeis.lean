module

public import LeanEval.FiveTransitive.Lie2AIndex

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open MulAction

/-- **HEIS, step 3**: the `E`-orbit of `y` has `|E y| * |Z_y| ≥ Q * M`, where `Z_y = Z ∩ K_y`. -/
theorem heis_E_orbit {K Ω : Type} [Group K] [Finite K] [MulAction K Ω]
    (E Z : Subgroup K) (hZE : Z ≤ E) (Q M : ℕ) (hE : Q * M * M ≤ Nat.card E)
    (hEZ : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z)
    (hiso : ∀ Z0 : Subgroup K, Z0 ≤ Z → Z0 ≠ Z → ∀ A : Subgroup K, A ≤ E →
      (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) → Nat.card A ≤ M * Nat.card ↥(A ⊓ Z))
    (y : Ω) (hy : Z ⊓ stabilizer K y ≠ Z) :
    Q * M ≤ Nat.card ↥(Z ⊓ stabilizer K y) * (orbit E y).ncard := by
  classical
  set A : Subgroup K := E ⊓ stabilizer K y with hA
  have hAZ : A ⊓ Z = Z ⊓ stabilizer K y := by
    ext x
    simp only [hA, Subgroup.mem_inf]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨hZE h3, h2⟩, h3⟩
  have hAcard : Nat.card A = Nat.card (stabilizer E y) := by
    have : A = (stabilizer E y).map E.subtype := by
      ext x
      simp only [hA, Subgroup.mem_inf, Subgroup.mem_map, mem_stabilizer_iff, Subgroup.subtype_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
      · rintro ⟨⟨a, ha⟩, h2, rfl⟩; exact ⟨ha, h2⟩
    rw [this, Subgroup.card_map_of_injective E.subtype_injective]
  have hbound : Nat.card A ≤ M * Nat.card ↥(Z ⊓ stabilizer K y) := by
    rw [← hAZ]
    refine hiso (Z ⊓ stabilizer K y) inf_le_left hy A inf_le_left ?_
    intro a ha b hb
    refine ⟨hEZ a ha.1 b hb.1, ?_⟩
    change (a * b * a⁻¹ * b⁻¹) • y = y
    have h1 := mem_stabilizer_iff.mp ha.2
    have h2 := mem_stabilizer_iff.mp hb.2
    have h3 : a⁻¹ • y = y := by rw [inv_smul_eq_iff, h1]
    have h4 : b⁻¹ • y = y := by rw [inv_smul_eq_iff, h2]
    simp [mul_smul, h1, h2, h3, h4]
  have hmul : Nat.card (stabilizer E y) * (orbit E y).ncard = Nat.card E := by
    rw [← index_stabilizer, mul_comm]; exact (Subgroup.index_mul_card _)
  set o := (orbit E y).ncard
  set z := Nat.card ↥(Z ⊓ stabilizer K y)
  rw [← hAcard] at hmul
  have h2 : o * Nat.card A * 1 ≤ o * (M * z) := by
    rw [mul_one]; exact Nat.mul_le_mul_left _ hbound
  have h3 : Q * M * M ≤ M * (z * o) := by
    calc Q * M * M ≤ Nat.card A * o := by rw [← hmul] at hE; exact hE
      _ ≤ _ := by nlinarith [h2]
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · simp [h0]
  · have : (Q * M) * M ≤ (z * o) * M := by nlinarith [h3]
    exact Nat.le_of_mul_le_mul_right this h0

/-- **HEIS (abstract form)**: `K` acts faithfully on the finite set `Ω`; `Z ≤ E ≤ K` with `Z` normal
in `K`, central in `E`, `[E,E] ≤ Z`, `|Z| = Q`, `|E| = Q M²`; isotropic subgroups of `E/Z` (for the
form `[·,·]` modulo a proper subgroup `Z0 < Z`) have order at most `M`; and every proper subgroup
`Z0 < Z` has at least `|Z0|` distinct `K`-conjugates.  Then some `K`-orbit has size `≥ Q M`. -/
theorem heis_orbit_bound {K Ω : Type} [Group K] [Finite K] [MulAction K Ω]
    [Finite Ω] (E Z : Subgroup K) [Z.Normal] (hZE : Z ≤ E) (Q M : ℕ) (hZne : Z ≠ ⊥)
    (hfaith : ∀ z ∈ Z, (∀ y : Ω, z • y = y) → z = 1) (hE : Q * M * M ≤ Nat.card E)
    (hEZ : ∀ a ∈ E, ∀ b ∈ E, a * b * a⁻¹ * b⁻¹ ∈ Z)
    (hcentral : ∀ e ∈ E, ∀ z ∈ Z, e * z * e⁻¹ = z)
    (hiso : ∀ Z0 : Subgroup K, Z0 ≤ Z → Z0 ≠ Z → ∀ A : Subgroup K, A ≤ E →
      (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z0) → Nat.card A ≤ M * Nat.card ↥(A ⊓ Z))
    (hconj : ∀ Z0 : Subgroup K, Z0 ≤ Z → Z0 ≠ Z →
      Nat.card ↥Z0 ≤ Nat.card (Set.range fun k : K => Z0.map (MulAut.conj k).toMonoidHom)) :
    ∃ y : Ω, Q * M ≤ (orbit K y).ncard := by
  classical
  have hfy : ∃ y0 : Ω, Z ⊓ stabilizer K y0 ≠ Z := by
    by_contra hcon
    push Not at hcon
    have : Z = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Subgroup.mem_bot]
      apply hfaith z hz
      intro y
      have h1 : z ∈ Z ⊓ stabilizer K y := by rw [hcon y]; exact hz
      exact mem_stabilizer_iff.mp h1.2
    exact hZne this
  obtain ⟨y0, hy0⟩ := hfy
  set W0 := Z ⊓ stabilizer K y0 with hW0
  -- the subgroups `Z_y` along the orbit
  have hZmap : ∀ k : K, Z.map (MulAut.conj k).toMonoidHom = Z := by
    intro k
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact Subgroup.Normal.conj_mem inferInstance z hz k
    · intro hx
      exact ⟨k⁻¹ * x * k, by simpa using Subgroup.Normal.conj_mem inferInstance x hx k⁻¹, by group⟩
  have hZy : ∀ k : K, Z ⊓ stabilizer K (k • y0) = W0.map (MulAut.conj k).toMonoidHom := by
    intro k
    rw [stabilizer_smul_eq_stabilizer_map_conj, hW0,
      Subgroup.map_inf_eq _ _ (MulAut.conj k).toMonoidHom (MulAut.conj k).injective, hZmap]
  have hne : ∀ k : K, Z ⊓ stabilizer K (k • y0) ≠ Z := by
    intro k h
    apply hy0
    rw [hZy] at h
    have := congrArg (Subgroup.map (MulAut.conj k⁻¹).toMonoidHom) h
    rw [Subgroup.map_map, hZmap] at this
    have e : (MulAut.conj k⁻¹).toMonoidHom.comp (MulAut.conj k).toMonoidHom = MonoidHom.id K := by
      ext x; simp [MulAut.conj_apply]; group
    rw [e, Subgroup.map_id] at this
    exact this
  have hcard : ∀ k : K, Nat.card ↥(Z ⊓ stabilizer K (k • y0)) = Nat.card W0 := by
    intro k
    rw [hZy]
    exact Subgroup.card_map_of_injective (MulAut.conj k).injective
  -- every point of the orbit has big `E`-orbit
  have hEo : ∀ k : K, Q * M ≤ Nat.card W0 * (orbit E (k • y0)).ncard := by
    intro k
    have := heis_E_orbit (Ω := Ω) E Z hZE Q M hE hEZ hiso (k • y0) (hne k)
    rwa [hcard] at this
  -- `Z_y` is constant on `E`-orbits
  have hEinv : ∀ (e : K), e ∈ E → ∀ y : Ω, Z ⊓ stabilizer K (e • y) = Z ⊓ stabilizer K y := by
    intro e he y
    ext x
    simp only [Subgroup.mem_inf, mem_stabilizer_iff]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      have hc := hcentral e he x hx
      have : x • e • y = e • y := h
      calc x • y = (e⁻¹ * x * e) • y := by
            have : e⁻¹ * x * e = x := by
              have := hcentral e⁻¹ (inv_mem he) x hx
              simpa using this
            rw [this]
        _ = y := by rw [mul_smul, mul_smul, this, inv_smul_smul]
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      have hc := hcentral e he x hx
      calc x • e • y = (x * e) • y := by rw [mul_smul]
        _ = (e * x) • y := by
            have : x * e = e * x := by
              have := hc; rw [mul_inv_eq_iff_eq_mul] at this; exact this.symm
            rw [this]
        _ = e • y := by rw [mul_smul, h]
  set T := Set.range fun k : K => W0.map (MulAut.conj k).toMonoidHom with hT
  have hz0 : 0 < Nat.card W0 := Nat.card_pos
  have hTcard : Nat.card W0 ≤ Nat.card T := hconj W0 inf_le_left hy0
  have hTfin : T.Finite := Set.finite_range _
  have hgex : ∀ W ∈ T, ∃ k : K, W = Z ⊓ stabilizer K (k • y0) := by
    rintro W ⟨k, rfl⟩
    exact ⟨k, (hZy k).symm⟩
  choose! kk hkk using hgex
  refine ⟨y0, ?_⟩
  set Tf := hTfin.toFinset with hTf
  let S : Subgroup K → Finset Ω := fun W => (Set.toFinite (orbit E (kk W • y0))).toFinset
  have hdisj : (↑Tf : Set (Subgroup K)).PairwiseDisjoint S := by
    intro W1 h1 W2 h2 hne12
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy1 hy2
    simp only [S, Set.Finite.mem_toFinset, mem_orbit_iff] at hy1 hy2
    obtain ⟨⟨e1, he1⟩, rfl⟩ := hy1
    obtain ⟨⟨e2, he2⟩, h⟩ := hy2
    simp only [hTf, Set.Finite.coe_toFinset] at h1 h2
    have a1 := hEinv e1 he1 (kk W1 • y0)
    have a2 := hEinv e2 he2 (kk W2 • y0)
    change e2 • kk W2 • y0 = e1 • kk W1 • y0 at h
    rw [h] at a2
    apply hne12
    rw [hkk W1 h1, hkk W2 h2, ← a1, ← a2]
  have hsub : Tf.biUnion S ⊆ (Set.toFinite (orbit K y0)).toFinset := by
    intro y hy
    simp only [Finset.mem_biUnion, S, Set.Finite.mem_toFinset, mem_orbit_iff] at hy ⊢
    obtain ⟨W, hW, ⟨e, he⟩, rfl⟩ := hy
    exact ⟨e * kk W, by rw [mul_smul]; rfl⟩
  have h1 : (Tf.biUnion S).card = ∑ W ∈ Tf, (S W).card := Finset.card_biUnion hdisj
  have h2 : ∀ W ∈ Tf, Q * M ≤ Nat.card W0 * (S W).card := by
    intro W hW
    have := hEo (kk W)
    simpa [S, Set.ncard_eq_toFinset_card _ (Set.toFinite _)] using this
  have h3 : Tf.card * (Q * M) ≤ Nat.card W0 * (Tf.biUnion S).card := by
    rw [h1, Finset.mul_sum]
    calc Tf.card * (Q * M) = ∑ _W ∈ Tf, (Q * M) := by simp
      _ ≤ _ := Finset.sum_le_sum h2
  have h4 : Tf.card = Nat.card T := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card T hTfin]
  have h5 : (Tf.biUnion S).card ≤ (orbit K y0).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact Finset.card_le_card hsub
  have h6 : Nat.card W0 * (Q * M) ≤ Nat.card W0 * (orbit K y0).ncard := by
    calc Nat.card W0 * (Q * M) ≤ Tf.card * (Q * M) := by
          rw [h4]; exact Nat.mul_le_mul_right _ hTcard
      _ ≤ Nat.card W0 * (Tf.biUnion S).card := h3
      _ ≤ _ := Nat.mul_le_mul_left _ h5
  exact Nat.le_of_mul_le_mul_left h6 hz0

end CFSG.Applications.LeanEval.FiveTransitive

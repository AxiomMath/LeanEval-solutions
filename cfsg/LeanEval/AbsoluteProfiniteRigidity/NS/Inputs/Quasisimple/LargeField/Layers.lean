module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import Mathlib.Tactic.Group

/-!
# Node `lf-layers`: filtration calculus for `AutCover` (NS2 §3, §6)

`Covers N βs`: every element of the subgroup `N` is a product `∏ [xᵢ, βᵢ]` with `xᵢ ∈ N`
(list form so that concatenation is trivial).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField

universe u
variable {G : Type u} [Group G]

/-- `N ⊆ [N,β₁] ⋯ [N,β_m]` with the `xᵢ` taken in `N`. -/
@[expose] def Covers (N : Subgroup G) (βs : List (MulAut G)) : Prop :=
  ∀ g ∈ N, ∃ xs : List G, xs.length = βs.length ∧ (∀ x ∈ xs, x ∈ N) ∧
    g = (List.zipWith twComm βs xs).prod

/-- One layer: modulo `N'`. -/
@[expose] def LayerCovers (N N' : Subgroup G) (βs : List (MulAut G)) : Prop :=
  ∀ g ∈ N, ∃ xs : List G, xs.length = βs.length ∧ (∀ x ∈ xs, x ∈ N) ∧
    ((List.zipWith twComm βs xs).prod)⁻¹ * g ∈ N'

/-- (`lf-layers-chain`) Chain lemma: `N = N₀ ≥ N₁ ≥ … ≥ N_k = ⊥`, every `βs j` preserves `N j`
(setwise) and covers layer `j` ⇒ the concatenation covers `N`. -/
theorem Covers.of_chain (k : ℕ) (N : ℕ → Subgroup G) (hanti : Antitone N) (hk : N k = ⊥)
    (βs : ℕ → List (MulAut G)) (hinv : ∀ j, ∀ β ∈ βs j, ∀ x ∈ N j, β x ∈ N j)
    (hlayer : ∀ j < k, LayerCovers (N j) (N (j + 1)) (βs j)) :
    Covers (N 0) ((List.range k).flatMap βs) := by
  clear hinv
  induction k generalizing N βs with
  | zero =>
    intro g hg
    have : g = 1 := by simpa [hk] using hg
    exact ⟨[], by simp, by simp, by simp [this]⟩
  | succ k ih =>
    intro g hg
    obtain ⟨xs0, hl0, hx0, hg0⟩ := hlayer 0 (Nat.succ_pos k) g hg
    have hg' : ((List.zipWith twComm (βs 0) xs0).prod)⁻¹ * g ∈ N 1 := hg0
    have ih' := ih (fun j => N (j + 1)) (fun a b hab => hanti (by omega)) hk (fun j => βs (j + 1))
      (fun j hj => hlayer (j + 1) (by omega)) _ hg'
    obtain ⟨xs1, hl1, hx1, he⟩ := ih'
    refine ⟨xs0 ++ xs1, ?_, ?_, ?_⟩
    · simp [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, hl0, hl1, Function.comp_def]
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact hx0 x h
      · exact hanti (Nat.zero_le 1) (hx1 x h)
    · rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.zipWith_append
        (by rw [hl0]), List.prod_append]
      have he' : (List.zipWith twComm (βs 0) xs0).prod⁻¹ * g =
          (List.zipWith twComm (List.flatMap (fun a => βs a.succ) (List.range k)) xs1).prod := he
      rw [← he']
      simp

/-- (`lf-layers-mul`) NS2 Lemma "pr" (elementwise): `[x, αβ] = [x, β] · [β x, α]`. -/
theorem twComm_mul (α β : MulAut G) (x : G) :
    twComm (α * β) x = twComm β x * twComm α (β x) := by
  simp only [twComm, MulAut.mul_apply]
  rw [mul_assoc, mul_inv_cancel_left]

/-- Auxiliary: iterates of an automorphism preserving `N` preserve `N`. -/
theorem pow_mem_of_inv (N : Subgroup G) (β : MulAut G) (hβ : ∀ x ∈ N, β x ∈ N) :
    ∀ (e : ℕ), ∀ x ∈ N, (β ^ e) x ∈ N := by
  intro e
  induction e with
  | zero => intro x hx; simpa using hx
  | succ e ih => intro x hx; rw [pow_succ']; exact hβ _ (ih x hx)

/-- Auxiliary (abelian section): `[x, β^e] ≡ [y, β]` mod `N'` for suitable `y ∈ N`, with the
comparison made in the abelian quotient. -/
theorem exists_pow_comm_eq {N N' : Subgroup G} (hN' : (N'.subgroupOf N).Normal)
    (hab : ∀ x ∈ N, ∀ y ∈ N, x * y * x⁻¹ * y⁻¹ ∈ N') (β : MulAut G)
    (hβ : ∀ x ∈ N, β x ∈ N) (x : G) (hx : x ∈ N) (e : ℕ) :
    ∃ y ∈ N, (twComm (β ^ e) x)⁻¹ * twComm β y ∈ N' := by
  classical
  let Q := N ⧸ N'.subgroupOf N
  let f : G → Q := fun g => if h : g ∈ N then (QuotientGroup.mk ⟨g, h⟩ : Q) else 1
  have f_mk : ∀ g (h : g ∈ N), f g = QuotientGroup.mk ⟨g, h⟩ := fun g h => by simp [f, h]
  have f_mul : ∀ a ∈ N, ∀ b ∈ N, f (a * b) = f a * f b := by
    intro a ha b hb
    rw [f_mk _ (N.mul_mem ha hb), f_mk a ha, f_mk b hb]; rfl
  have f_inv : ∀ a ∈ N, f a⁻¹ = (f a)⁻¹ := by
    intro a ha
    rw [f_mk _ (N.inv_mem ha), f_mk a ha]; rfl
  have f_eq : ∀ a ∈ N, ∀ b ∈ N, f a = f b → a⁻¹ * b ∈ N' := by
    intro a ha b hb h
    rw [f_mk a ha, f_mk b hb, QuotientGroup.eq] at h
    simpa [Subgroup.mem_subgroupOf] using h
  have f_eq' : ∀ a ∈ N, ∀ b ∈ N, a⁻¹ * b ∈ N' → f a = f b := by
    intro a ha b hb h
    rw [f_mk a ha, f_mk b hb, QuotientGroup.eq]
    simpa [Subgroup.mem_subgroupOf] using h
  have f_comm : ∀ a ∈ N, ∀ b ∈ N, f a * f b = f b * f a := by
    intro a ha b hb
    rw [← f_mul a ha b hb, ← f_mul b hb a ha]
    apply f_eq' _ (N.mul_mem ha hb) _ (N.mul_mem hb ha)
    have := hab b⁻¹ (N.inv_mem hb) a⁻¹ (N.inv_mem ha)
    simpa [mul_assoc] using this
  have hpow := pow_mem_of_inv N β hβ
  have key : ∀ e : ℕ, ∃ y ∈ N, f (twComm (β ^ e) x) = f (twComm β y) := by
    intro e
    induction e with
    | zero => exact ⟨1, N.one_mem, by simp [twComm]⟩
    | succ e ih =>
      obtain ⟨y, hy, hye⟩ := ih
      set z := (β ^ e) x with hz
      have hzN : z ∈ N := hpow e x hx
      have hβz : β z ∈ N := hβ z hzN
      have hβy : β y ∈ N := hβ y hy
      have hc : twComm β y ∈ N := N.mul_mem (N.inv_mem hy) hβy
      have hcz : twComm β z ∈ N := N.mul_mem (N.inv_mem hzN) hβz
      have hxe : twComm (β ^ e) x ∈ N := N.mul_mem (N.inv_mem hx) hzN
      refine ⟨y * z, N.mul_mem hy hzN, ?_⟩
      have h1 : twComm β (y * z) = z⁻¹ * twComm β y * β z := by
        simp [twComm, map_mul, mul_assoc]
      have h2 : twComm (β ^ (e + 1)) x = twComm (β ^ e) x * twComm β z := by
        simp only [twComm, pow_succ', MulAut.mul_apply, hz]
        group
      rw [h2, h1, f_mul _ hxe _ hcz, f_mul _ (N.mul_mem (N.inv_mem hzN) hc) _ hβz,
        f_mul _ (N.inv_mem hzN) _ hc, hye]
      have : twComm β z = z⁻¹ * β z := rfl
      rw [this, f_mul _ (N.inv_mem hzN) _ hβz, f_comm _ (N.inv_mem hzN) _ hc]
      rw [mul_assoc]
  obtain ⟨y, hy, hye⟩ := key e
  refine ⟨y, hy, f_eq _ ?_ _ ?_ hye⟩
  · exact N.mul_mem (N.inv_mem hx) (hpow e x hx)
  · exact N.mul_mem (N.inv_mem hy) (hβ y hy)

/-- (`lf-layers-trick`) NS2 Lemma "trick": on an abelian section, covering by `β^e` implies
covering by `β` (`M(g^e-1) ⊆ M(g-1)`).  `N'` normal in `N`, `N/N'` abelian. -/
theorem LayerCovers.of_pow (N N' : Subgroup G) (hN' : (N'.subgroupOf N).Normal)
    (hab : ∀ x ∈ N, ∀ y ∈ N, x * y * x⁻¹ * y⁻¹ ∈ N') (βs : List (MulAut G)) (es : List ℕ)
    (hlen : es.length = βs.length) (hinv : ∀ β ∈ βs, ∀ x ∈ N, β x ∈ N)
    (hinv' : ∀ β ∈ βs, ∀ x ∈ N', β x ∈ N')
    (h : LayerCovers N N' (List.zipWith (fun β e => β ^ e) βs es)) : LayerCovers N N' βs := by
  classical
  have hlen' := hlen
  intro g hg
  have hmem : ∀ (βs : List (MulAut G)) (es : List ℕ), es.length = βs.length →
      (∀ β ∈ βs, ∀ x ∈ N, β x ∈ N) → ∀ xs : List G, xs.length = βs.length → (∀ x ∈ xs, x ∈ N) →
      ∃ ys : List G, ys.length = βs.length ∧ (∀ y ∈ ys, y ∈ N) ∧
        (List.zipWith twComm βs ys).prod ∈ N ∧
        (List.zipWith twComm (List.zipWith (fun β e => β ^ e) βs es) xs).prod ∈ N ∧
        ((List.zipWith twComm (List.zipWith (fun β e => β ^ e) βs es) xs).prod)⁻¹ *
          (List.zipWith twComm βs ys).prod ∈ N' := by
    intro βs
    induction βs with
    | nil =>
      intro es _ _ xs hxs _
      exact ⟨[], by simp, by simp, by simp [N.one_mem], by simp [N.one_mem], by simp [N'.one_mem]⟩
    | cons β βs ih =>
      intro es hes hβ xs hxs hxN
      cases es with
      | nil => simp at hes
      | cons e es =>
        cases xs with
        | nil => simp at hxs
        | cons x xs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hes hxs
          obtain ⟨y, hy, hyc⟩ := exists_pow_comm_eq hN' hab β (hβ β (by simp)) x
            (hxN x (by simp)) e
          obtain ⟨ys, hl, hyN, hm1, hm2, hq⟩ := ih es hes (fun β' hb => hβ β' (by simp [hb])) xs hxs
            (fun x' hx' => hxN x' (by simp [hx']))
          have hc1 : twComm β y ∈ N := N.mul_mem (N.inv_mem hy) (hβ β (by simp) y hy)
          have hc2 : twComm (β ^ e) x ∈ N :=
            N.mul_mem (N.inv_mem (hxN x (by simp))) (pow_mem_of_inv N β (hβ β (by simp)) e x
              (hxN x (by simp)))
          refine ⟨y :: ys, by simp [hl], ?_, ?_, ?_, ?_⟩
          · intro w hw
            rcases List.mem_cons.1 hw with rfl | hw
            · exact hy
            · exact hyN w hw
          · simpa using N.mul_mem hc1 hm1
          · simpa using N.mul_mem hc2 hm2
          · simp only [List.zipWith_cons_cons, List.prod_cons]
            have h3 := hyc
            have hab' : (twComm (β ^ e) x)⁻¹ * twComm β y ∈ N :=
              N.mul_mem (N.inv_mem hc2) hc1
            have hconj : ((List.zipWith twComm (List.zipWith (fun β e => β ^ e) βs es) xs).prod)⁻¹ *
                (((twComm (β ^ e) x)⁻¹ * twComm β y) *
                  (List.zipWith twComm (List.zipWith (fun β e => β ^ e) βs es) xs).prod) ∈ N' := by
              have := hN'.conj_mem ⟨_, hab'⟩ (by simpa [Subgroup.mem_subgroupOf] using h3)
                ⟨_, N.inv_mem hm2⟩
              simpa [Subgroup.mem_subgroupOf, mul_assoc] using this
            have := N'.mul_mem hconj hq
            convert this using 1
            group
  obtain ⟨xs, hl, hxN, hg0⟩ := h g hg
  have hl' : xs.length = βs.length := by simp [hl, hlen]
  obtain ⟨ys, hyl, hyN, hm1, hm2, hq⟩ := hmem βs es hlen hinv xs hl' hxN
  refine ⟨ys, hyl, hyN, ?_⟩
  have := N'.mul_mem (N'.inv_mem hq) hg0
  convert this using 1
  group

/-- (`lf-std`) Reduction to standard automorphisms.  If every automorphism is
`conj g * γ` with `γ ∈ 𝒜`, it is enough to treat `γ ∈ 𝒜` with an *inner* correction `c`
(on the left) : `γ i` ↦ `conj (c i) * γ i`. -/
theorem autCover_of_standard (𝒜 : Set (MulAut G)) (h𝒜 : ∀ β : MulAut G, ∃ g : G, ∃ γ ∈ 𝒜,
    β = MulAut.conj g * γ) (M : ℕ)
    (hstd : ∀ γ : Fin M → MulAut G, (∀ i, γ i ∈ 𝒜) → ∃ c : Fin M → G, ∀ g : G, ∃ x : Fin M → G,
      g = prodFin fun i => twComm (MulAut.conj (c i) * γ i) (x i)) : AutCover G M := by
  intro β
  choose g γ hγ hβ using fun i => h𝒜 (β i)
  obtain ⟨c, hc⟩ := hstd γ hγ
  refine ⟨fun i => (γ i)⁻¹ ((g i)⁻¹ * c i), ?_⟩
  have heq : ∀ i, β i * MulAut.conj ((γ i)⁻¹ ((g i)⁻¹ * c i)) = MulAut.conj (c i) * γ i := by
    intro i
    ext x
    simp [hβ i, map_mul]
    group
  intro g'
  obtain ⟨x, hx⟩ := hc g'
  exact ⟨x, by rw [hx]; simp only [heq]⟩

end NikolovSegal.Quasisimple.LargeField

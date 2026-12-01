module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Local.Adjoint

/-!
# Step D2.3: the paired case

`f` irreducible, `y = f(g)`, `ȳ = (σ f)(g⁻¹)` (so `y`, `ȳ` are mutually adjoint), `α y^N + β ȳ^N = 1`
for some `α, β ∈ F[g]` (i.e. `f` and its reciprocal are coprime), `y^N ȳ^N` kills the nondegenerate
`g`-stable subspace `W₀`, and `W₀` contains a nonzero vector killed by `y`.  Then `W₀` contains a
nonzero nondegenerate `twoGen`.

Blueprint node: step D2, item 3 (paired case `f* ≁ f`) of `BLUEPRINT-ClassNumber.md`.  Main result:
`exists_twoGen_nondeg_paired`.  Reference: G. E. Wall, J. Austral. Math. Soc. 3 (1963); the class
number bound is an input to Nikolov–Segal, Ann. of Math. 165 (2007), arXiv:1102.3037.

Proof sketch.  `W_f = {u ∈ W₀ | y^N u = 0}`, `W_f' = {u ∈ W₀ | ȳ^N u = 0}`: `W₀ = W_f ⊕ W_f'`
(`u = α y^N u + β ȳ^N u`), both are `F[g]`-stable and totally isotropic
(`B(u, u') = B(u, β ȳ^N u') = B(u, ȳ^N β u') = B(y^N u, β u') = 0` for `u, u' ∈ W_f`).
`W_f ≠ 0` (it contains `s₀`); `k` = least with `y^k W_f = 0`, `v ∈ W_f` with `T = y^(k-1) v ≠ 0`,
`T ∈ W_f` and `B(T, ·)` does not vanish on `W₀` hence (isotropy) not on `W_f'`: pick
`w ∈ W_f'` with `B(T, w) ≠ 0`.  `U = F[g] v + F[g] w`.  `ȳ^(k-1) w ≠ 0` (as
`B(T, w) = B(v, ȳ^(k-1) w)`) and `ȳ^k w = 0` (`B(W₀, ȳ^k w) = 0` using minimality of `k`,
isotropy of `W_f'`, nondegeneracy).  Nondegeneracy of `U` by `nondegOn_of_socle` with
`p = f^N f₁^N` where `ȳ = f₁(g)`; so `s ∈ U ∩ rad U`, `s ≠ 0`, killed by `y` or by `ȳ`.
If `y s = 0`: `s = a v + b w`, components in `W_f`, `W_f'` (`W_f ∩ W_f' = 0`) so `b w = 0`
(`y` injective on `W_f'`), `s = a v ∈ ker y ∩ F[g]v = F[g]T` (`exists_eq_of_aeval_eq_zero`),
`T ∈ F[g] s ⊆ rad U` (`exists_eq_of_ne_zero`), so `B(T, w) = 0`, contradiction.
If `ȳ s = 0`: symmetrically `s = b w ∈ ker ȳ ∩ F[g] w = F[g] ȳ^(k-1) w` (apply the generic lemmas
with `T = g⁻¹` and the irreducible polynomial `σ f`; note `F[g] = F[g⁻¹]` by `adjA_eq_adjoin_symm`),
`ȳ^(k-1) w ∈ rad U`, so `B(v, ȳ^(k-1) w) = 0`, contradiction with `B(T, w) ≠ 0`.
-/

@[expose] public section

open Polynomial

namespace NikolovSegal.KeyThm.T1.ClassNum

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable {σ : F →+* F} {ε : F} {B : V →ₗ[F] V →ₛₗ[σ] F}

/-- Paired case of the local lemma: when `f(g)` and its adjoint `(σ f)(g⁻¹)` are coprime (in the
sense of `α y^N + β ȳ^N = 1`), the nondegenerate `g`-stable `W₀` contains a nonzero nondegenerate
`twoGen`. -/
theorem exists_twoGen_nondeg_paired [FiniteDimensional F V] (hB : IsEpsHermitian σ ε B)
    {g : V ≃ₗ[F] V} (hg : IsIsometry B g) {W₀ : Submodule F V} (hgW : ∀ x ∈ W₀, g x ∈ W₀)
    (hW : NondegOn B W₀) {f : F[X]} (hf : Irreducible f)
    (hy : IsAdj B (aeval (g : Module.End F V) f) (aeval (g.symm : Module.End F V) (f.map σ)))
    {N : ℕ} {α β : Module.End F V} (hα : α ∈ adjA g) (hβ : β ∈ adjA g)
    (hαβ : α * aeval (g : Module.End F V) f ^ N +
      β * aeval (g.symm : Module.End F V) (f.map σ) ^ N = 1)
    (hker : ∀ u ∈ W₀, (aeval (g : Module.End F V) f ^ N)
      ((aeval (g.symm : Module.End F V) (f.map σ) ^ N) u) = 0)
    {s₀ : V} (hs₀ : s₀ ∈ W₀) (hs₀ne : s₀ ≠ 0) (hs₀y : aeval (g : Module.End F V) f s₀ = 0) :
    ∃ v ∈ W₀, ∃ w ∈ W₀, twoGen g v w ≠ ⊥ ∧ NondegOn B (twoGen g v w) := by
  classical
  set G : Module.End F V := (g : Module.End F V) with hG
  set Gi : Module.End F V := (g.symm : Module.End F V) with hGi
  set y : Module.End F V := aeval G f with hy_def
  set z : Module.End F V := aeval Gi (f.map σ) with hz_def
  have hyA : y ∈ adjA g := aeval_mem_adjA g f
  have hzA : z ∈ adjA g := (mem_adjA_iff_symm g z).mpr ⟨_, rfl⟩
  have hzy : IsAdj B z y := hy.symm hB
  have comm_apply : ∀ a b : Module.End F V, a ∈ adjA g → b ∈ adjA g → ∀ u, a (b u) = b (a u) := by
    intro a b ha hb u
    have := congrArg (fun T => T u) (adjA_comm g ha hb)
    simpa using this
  have hstab : ∀ a ∈ adjA g, ∀ u ∈ W₀, a u ∈ W₀ := fun a ha u hu => mem_of_mem_adjA g hgW ha hu
  have pow_ker : ∀ (a : Module.End F V) (u : V), a u = 0 → ∀ n, 1 ≤ n → (a ^ n) u = 0 := by
    intro a u h n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ, Module.End.mul_apply, h, map_zero]
  have hN : 1 ≤ N := by
    by_contra h0
    have : N = 0 := by omega
    subst this
    apply hs₀ne
    simpa using hker s₀ hs₀
  have hyNA : y ^ N ∈ adjA g := pow_mem hyA N
  have hzNA : z ^ N ∈ adjA g := pow_mem hzA N
  have split : ∀ u, u = (α * y ^ N) u + (β * z ^ N) u := by
    intro u
    have := congrArg (fun T => T u) hαβ
    simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] at this
    exact this.symm
  have meet : ∀ u, (y ^ N) u = 0 → (z ^ N) u = 0 → u = 0 := by
    intro u h1 h2
    rw [split u, Module.End.mul_apply, Module.End.mul_apply, h1, h2]; simp
  have isoF : ∀ u u', (y ^ N) u = 0 → (y ^ N) u' = 0 → B u u' = 0 := by
    intro u u' h1 h2
    have e : u' = (β * z ^ N) u' := by
      have := split u'
      rwa [Module.End.mul_apply (α) , h2, map_zero, zero_add] at this
    rw [e, Module.End.mul_apply, comm_apply _ _ hβ hzNA, ← (hy.pow N) u, h1]
    simp
  have isoF' : ∀ u u', (z ^ N) u = 0 → (z ^ N) u' = 0 → B u u' = 0 := by
    intro u u' h1 h2
    have e : u' = (α * y ^ N) u' := by
      have := split u'
      rwa [Module.End.mul_apply β, h2, map_zero, add_zero] at this
    rw [e, Module.End.mul_apply, comm_apply _ _ hα hyNA, ← (hzy.pow N) u, h1]
    simp
  have wf_split : ∀ u ∈ W₀, ∃ a b, (a ∈ W₀ ∧ (y ^ N) a = 0) ∧ (b ∈ W₀ ∧ (z ^ N) b = 0) ∧
      u = a + b := by
    intro u hu
    refine ⟨(β * z ^ N) u, (α * y ^ N) u,
      ⟨hstab _ (mul_mem hβ hzNA) u hu, ?_⟩, ⟨hstab _ (mul_mem hα hyNA) u hu, ?_⟩, ?_⟩
    · rw [Module.End.mul_apply, comm_apply _ _ hyNA hβ, hker u hu, map_zero]
    · rw [Module.End.mul_apply, comm_apply _ _ hzNA hα, comm_apply _ _ hzNA hyNA, hker u hu,
        map_zero]
    · rw [add_comm]; exact split u
  -- exponent
  have hex : ∃ n, ∀ u ∈ W₀, (y ^ N) u = 0 → (y ^ n) u = 0 := ⟨N, fun u _ h => h⟩
  obtain ⟨k, hk, hkmin⟩ : ∃ k, (∀ u ∈ W₀, (y ^ N) u = 0 → (y ^ k) u = 0) ∧
      ∀ m < k, ¬ ∀ u ∈ W₀, (y ^ N) u = 0 → (y ^ m) u = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hs₀N : (y ^ N) s₀ = 0 := pow_ker y s₀ hs₀y N hN
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    refine ⟨k - 1, ?_⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; subst h0
      exact hs₀ne (by simpa using hk s₀ hs₀ hs₀N)
    · omega
  have hmin := hkmin k' (by omega)
  push Not at hmin
  obtain ⟨v, hvW, hvN, hvk⟩ := hmin
  have hvk1 : (y ^ (k' + 1)) v = 0 := hk v hvW hvN
  -- T
  have hTW : (y ^ k') v ∈ W₀ := hstab _ (pow_mem hyA _) v hvW
  have hTN : (y ^ N) ((y ^ k') v) = 0 := by
    rw [comm_apply _ _ hyNA (pow_mem hyA _), hvN, map_zero]
  obtain ⟨w, hwW, hwN, hBw⟩ : ∃ w ∈ W₀, (z ^ N) w = 0 ∧ B ((y ^ k') v) w ≠ 0 := by
    have : ∃ c ∈ W₀, B ((y ^ k') v) c ≠ 0 := by
      by_contra h
      push Not at h
      exact hvk (hW _ hTW h)
    obtain ⟨c, hcW, hc⟩ := this
    obtain ⟨a, b, ⟨haW, haN⟩, ⟨hbW, hbN⟩, rfl⟩ := wf_split c hcW
    refine ⟨b, hbW, hbN, ?_⟩
    rw [map_add, isoF _ _ hTN haN, zero_add] at hc
    exact hc
  have hzk : (z ^ k') w ≠ 0 := by
    intro h
    apply hBw
    rw [(hy.pow k') v w, h, map_zero]
  have hzk1 : (z ^ (k' + 1)) w = 0 := by
    have htW : (z ^ (k' + 1)) w ∈ W₀ := hstab _ (pow_mem hzA _) w hwW
    refine NondegOn.right hB hW htW fun c hc => ?_
    obtain ⟨a, b, ⟨haW, haN⟩, ⟨hbW, hbN⟩, rfl⟩ := wf_split c hc
    rw [map_add, LinearMap.add_apply]
    have h1 : B a ((z ^ (k' + 1)) w) = 0 := by
      rw [← (hy.pow (k' + 1)) a w, hk a haW haN]; simp
    have h2 : B b ((z ^ (k' + 1)) w) = 0 := by
      refine isoF' _ _ hbN ?_
      rw [comm_apply _ _ hzNA (pow_mem hzA _), hwN, map_zero]
    rw [h1, h2, add_zero]
  -- the subspace
  have hvU : v ∈ twoGen g v w := mem_twoGen_self_left g v w
  have hwU : w ∈ twoGen g v w :=
    (mem_twoGen_iff g v w w).mpr ⟨0, zero_mem _, 1, one_mem _, by simp⟩
  have hUst : ∀ a ∈ adjA g, ∀ u ∈ twoGen g v w, a u ∈ twoGen g v w :=
    fun a ha u hu => twoGen_stable_adjA g hu ha
  obtain ⟨f₁, hf1eq⟩ := (mem_adjA_iff g z).mp hzA
  have killV : ∀ a ∈ adjA g, (y ^ N) (a v) = 0 := fun a ha => by
    rw [comm_apply _ _ hyNA ha, hvN, map_zero]
  have killW : ∀ a ∈ adjA g, (z ^ N) (a w) = 0 := fun a ha => by
    rw [comm_apply _ _ hzNA ha, hwN, map_zero]
  have hf1 : f₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hf1eq
    have hz0 : z ^ N = 0 := by rw [← hf1eq]; exact zero_pow (by omega)
    apply hs₀ne
    have := split s₀
    rwa [Module.End.mul_apply, hs₀N, map_zero, hz0, Module.End.mul_apply, LinearMap.zero_apply,
      map_zero, add_zero] at this
  have hf2 : Irreducible (f.map σ) := by
    let e : F ≃+* F :=
      { toFun := σ, invFun := σ, left_inv := hB.invol, right_inv := hB.invol,
        map_mul' := σ.map_mul, map_add' := σ.map_add }
    have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv (x := f)).mpr hf
    exact this
  have hpe : aeval G (f ^ N * f₁ ^ N) = y ^ N * z ^ N := by
    rw [map_mul, map_pow, map_pow, hf1eq]
  refine ⟨v, hvW, w, hwW, ?_, nondegOn_of_socle g hB hg hUst
    (p := f ^ N * f₁ ^ N) (mul_ne_zero (pow_ne_zero _ hf.ne_zero) (pow_ne_zero _ hf1)) ?_ ?_⟩
  · intro h
    have : v ∈ (⊥ : Submodule F V) := h ▸ hvU
    rw [Submodule.mem_bot] at this
    apply hvk; rw [this]; simp
  · intro u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_twoGen_iff g v w u).mp hu
    rw [hpe, Module.End.mul_apply, map_add, map_add]
    have h1 : (y ^ N) ((z ^ N) (a v)) = 0 := by
      rw [comm_apply _ _ hzNA ha, comm_apply _ _ hyNA ha, comm_apply _ _ hyNA hzNA, hvN,
        map_zero, map_zero]
    have h2 : (y ^ N) ((z ^ N) (b w)) = 0 := by
      rw [comm_apply _ _ hzNA hb, hwN, map_zero, map_zero]
    rw [h1, h2, add_zero]
  · intro h hh hdvd s hsU hhs hrad
    by_contra hs0
    have hdvd' : h ∣ f ∨ h ∣ f₁ := by
      rcases hh.prime.dvd_or_dvd hdvd with h1 | h1
      · exact Or.inl (hh.prime.dvd_of_dvd_pow h1)
      · exact Or.inr (hh.prime.dvd_of_dvd_pow h1)
    have kill : ∀ q : F[X], h ∣ q → aeval G q s = 0 := by
      rintro q ⟨c, rfl⟩
      rw [mul_comm, aeval_mul_apply, hhs, map_zero]
    obtain ⟨a, ha, b, hb, hs⟩ := (mem_twoGen_iff g v w s).mp hsU
    rcases hdvd' with hd | hd
    · have hys : y s = 0 := kill f hd
      have e1 : y (a v) + y (b w) = 0 := by
        rw [hs, map_add] at hys; exact hys
      have e2 : y (b w) = -(y (a v)) := eq_neg_of_add_eq_zero_right e1
      have kv : (y ^ N) (y (a v)) = 0 := killV (y * a) (mul_mem hyA ha)
      have hyb : y (b w) = 0 :=
        meet _ (by rw [e2, map_neg, kv, neg_zero]) (killW (y * b) (mul_mem hyA hb))
      have bw0 : b w = 0 := meet _ (pow_ker y (b w) hyb N hN) (killW b hb)
      have hs' : s = a v := by rw [hs, bw0, add_zero]
      obtain ⟨p', rfl⟩ := (mem_adjA_iff g a).mp ha
      have hq : aeval G f (aeval G p' v) = 0 := by rw [← hs']; exact hys
      have hkA : aeval G (f ^ (k' + 1)) v = 0 := by rw [map_pow]; exact hvk1
      have hkA' : aeval G (f ^ k') v ≠ 0 := by rw [map_pow]; exact hvk
      obtain ⟨r, hr⟩ := exists_eq_of_aeval_eq_zero G hf hkA hkA' hq
      have hT : aeval G f (aeval G (f ^ k') v) = 0 := by
        rw [← aeval_mul_apply, ← pow_succ', map_pow]; exact hvk1
      have hrne : aeval G r (aeval G (f ^ k') v) ≠ 0 := by rw [← hr, ← hs']; exact hs0
      obtain ⟨r', hr'⟩ := exists_eq_of_ne_zero G hf hT hrne
      obtain ⟨b', hb', hab⟩ := exists_isAdj_mem g hB hg (aeval_mem_adjA g r')
      have hTe : aeval G (f ^ k') v = aeval G r' s := by
        rw [hs', hr]; exact hr'.symm
      apply hBw
      have hT0 : (y ^ k') v = aeval G (f ^ k') v := by rw [map_pow]
      calc B ((y ^ k') v) w = B (aeval G r' s) w := by rw [hT0, hTe]
        _ = B s (b' w) := hab s w
        _ = 0 := hrad _ (hUst b' hb' w hwU)
    · have hzs : z s = 0 := by rw [← hf1eq]; exact kill f₁ hd
      have e1 : z (a v) + z (b w) = 0 := by
        rw [hs, map_add] at hzs; exact hzs
      have e2 : z (a v) = -(z (b w)) := eq_neg_of_add_eq_zero_left e1
      have kw : (z ^ N) (z (b w)) = 0 := killW (z * b) (mul_mem hzA hb)
      have hza : z (a v) = 0 :=
        meet _ (killV (z * a) (mul_mem hzA ha)) (by rw [e2, map_neg, kw, neg_zero])
      have av0 : a v = 0 := meet _ (killV a ha) (pow_ker z (a v) hza N hN)
      have hs' : s = b w := by rw [hs, av0, zero_add]
      obtain ⟨q, rfl⟩ := (mem_adjA_iff_symm g b).mp hb
      have hq : aeval Gi (f.map σ) (aeval Gi q w) = 0 := by rw [← hs']; exact hzs
      have hkB : aeval Gi ((f.map σ) ^ (k' + 1)) w = 0 := by rw [map_pow]; exact hzk1
      have hkB' : aeval Gi ((f.map σ) ^ k') w ≠ 0 := by rw [map_pow]; exact hzk
      obtain ⟨r, hr⟩ := exists_eq_of_aeval_eq_zero Gi hf2 hkB hkB' hq
      have hT : aeval Gi (f.map σ) (aeval Gi ((f.map σ) ^ k') w) = 0 := by
        rw [← aeval_mul_apply, ← pow_succ', map_pow]; exact hzk1
      have hrne : aeval Gi r (aeval Gi ((f.map σ) ^ k') w) ≠ 0 := by rw [← hr, ← hs']; exact hs0
      obtain ⟨r', hr'⟩ := exists_eq_of_ne_zero Gi hf2 hT hrne
      have hmem : aeval Gi r' ∈ adjA g := (mem_adjA_iff_symm g _).mpr ⟨r', rfl⟩
      obtain ⟨b', hb', hab⟩ := exists_isAdj_mem g hB hg hmem
      have hTe : aeval Gi ((f.map σ) ^ k') w = aeval Gi r' s := by
        rw [hs', hr]; exact hr'.symm
      have h0 : B ((z ^ k') w) v = 0 := by
        have hz' : (z ^ k') w = aeval Gi r' s := by rw [← hTe, map_pow]
        rw [hz', hab s v]; exact hrad _ (hUst b' hb' v hvU)
      apply hBw
      rw [(hy.pow k') v w, hB.symm ((z ^ k') w) v, h0, map_zero, mul_zero]

end NikolovSegal.KeyThm.T1.ClassNum

module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Local.Adjoint

/-!
# Step D2.2: the self-dual (local) case

`W₀` is a nonzero `g`-stable subspace with `B` nondegenerate, `y = f(g)` is nilpotent on `W₀`
(`f` irreducible) and its adjoint is `e * y` with `e` a unit of `F[g]`.  Then `W₀` contains a
nonzero nondegenerate `twoGen`.

Blueprint node: step D2, item 2 (self-dual case `f* ~ f`) of `BLUEPRINT-ClassNumber.md`.  Main
result: `exists_twoGen_nondeg_local`.  Reference: G. E. Wall, J. Austral. Math. Soc. 3 (1963); the
resulting class-number bound is an input to Nikolov–Segal, Ann. of Math. 165 (2007),
arXiv:1102.3037.

Proof sketch.  `k` = least with `y^k W₀ = 0` (`k ≥ 1`, `y^(k-1) W₀ ≠ 0`).  Put
`Γ(v, u) = B (y^(k-1) v) u`.
(a) If `Γ(v, c v) ≠ 0` for some `v ∈ W₀`, `c ∈ F[g]` then `U = F[g] v` (`twoGen g v v`) is
nondegenerate: by `nondegOn_of_socle` (with `p = f^k`) it suffices to see that `s ∈ U`, `y s = 0`,
`s ≠ 0`, `B(s, U) = 0` is impossible: by `exists_eq_of_aeval_eq_zero`, `s = r(g) T`, `T = y^(k-1) v`,
by `exists_eq_of_ne_zero` `T = r'(g) s`, so `B(T, c v) = 0`, i.e. `Γ(v, c v) = 0`.
(b) Otherwise `Γ(u, c u) = 0` for all `u ∈ W₀`, `c ∈ F[g]`.  Pick `v` with `T_v = y^(k-1) v ≠ 0`
(`T_v ∈ W₀`), `w ∈ W₀` with `B(T_v, w) ≠ 0` (nondegeneracy of `W₀`).  `y^(k-1) w ≠ 0` since
`B(T_v, w) = B(v, ȳ^(k-1) w) = B(v, e^(k-1) y^(k-1) w)`.  Then `F[g] v ∩ F[g] w = 0`
(else it contains `z ≠ 0` with `y z = 0`, so `z = r T_v = r' T_w`, `T_v ∈ F[g] z ⊆ F[g] w`,
`T_v = a w`, `a w ∈ ker y ∩ F[g]w`, `= r'' T_w`, and `B(T_v, w) = B(r'' T_w, w) =
B(T_w, \\bar r'' w) = Γ(w, \\bar r'' w) = 0`).  Then `U = F[g] v + F[g] w`, and a socle element
`s = a v + b w` (`y s = 0`) has `a v = q₁ T_v`, `b w = q₂ T_w`; if `q₁ T_v ≠ 0` then
`r s = T_v + q' T_w ∈ rad U` for some `r`, and `B(rs, w) = B(T_v, w) + Γ(w, ·w) ≠ 0`; if
`q₁ T_v = 0` then `T_w ∈ rad U` and `B(T_w, c v) = B(w, ȳ^(k-1) c v)` with `c = e'^(k-1)` equals
`B(w, T_v) = ε σ B(T_v, w) ≠ 0`.
-/

@[expose] public section

open Polynomial

namespace NikolovSegal.KeyThm.T1.ClassNum

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable {σ : F →+* F} {ε : F} {B : V →ₗ[F] V →ₛₗ[σ] F}

/-- The second generator `w` lies in `twoGen g v w`. -/
theorem mem_twoGen_self_right [FiniteDimensional F V] (g : V ≃ₗ[F] V) (v w : V) : w ∈ twoGen g v w :=
  (mem_twoGen_iff g v w w).mpr ⟨0, zero_mem _, 1, one_mem _, by simp⟩

/-- If `s` is orthogonal to an `F[g]`-stable subspace `U`, so is `a s` for every `a ∈ F[g]`. -/
theorem rad_apply [FiniteDimensional F V] (hB : IsEpsHermitian σ ε B) {g : V ≃ₗ[F] V}
    (hg : IsIsometry B g) {U : Submodule F V} (hU : ∀ a ∈ adjA g, ∀ u ∈ U, a u ∈ U) {s : V}
    (hs : ∀ u ∈ U, B s u = 0) {a : Module.End F V} (ha : a ∈ adjA g) :
    ∀ u ∈ U, B (a s) u = 0 := by
  intro u hu
  obtain ⟨b, hb, hab⟩ := exists_isAdj_mem g hB hg ha
  rw [hab, hs _ (hU b hb u hu)]

/-- Self-dual (local) case of the local lemma: a nonzero nondegenerate `g`-stable `W₀` on which
`f(g)` is nilpotent with adjoint `e * f(g)` (`e` a unit of `F[g]`) contains a nonzero nondegenerate
`twoGen`. -/
theorem exists_twoGen_nondeg_local [FiniteDimensional F V] (hB : IsEpsHermitian σ ε B)
    {g : V ≃ₗ[F] V} (hg : IsIsometry B g) {W₀ : Submodule F V} (hgW : ∀ x ∈ W₀, g x ∈ W₀)
    (hW : NondegOn B W₀) (hW0 : W₀ ≠ ⊥) {f : F[X]} (hf : Irreducible f)
    {e e' : Module.End F V} (he : e ∈ adjA g) (he' : e' ∈ adjA g) (hee' : e * e' = 1)
    (hadj : IsAdj B (aeval (g : Module.End F V) f) (e * aeval (g : Module.End F V) f))
    (hnil : ∃ n, ∀ u ∈ W₀, (aeval (g : Module.End F V) f ^ n) u = 0) :
    ∃ v ∈ W₀, ∃ w ∈ W₀, twoGen g v w ≠ ⊥ ∧ NondegOn B (twoGen g v w) := by
  classical
  set G : Module.End F V := (g : Module.End F V) with hG
  set y : Module.End F V := aeval G f with hy
  have hyA : y ∈ adjA g := aeval_mem_adjA g f
  have hstab : ∀ a ∈ adjA g, ∀ u ∈ W₀, a u ∈ W₀ := fun a ha u hu => mem_of_mem_adjA g hgW ha hu
  obtain ⟨n, hn⟩ := hnil
  obtain ⟨k, hk, hkmin⟩ : ∃ k, (∀ u ∈ W₀, (y ^ k) u = 0) ∧ ∀ m < k, ¬ ∀ u ∈ W₀, (y ^ m) u = 0 :=
    ⟨Nat.find (⟨n, hn⟩ : ∃ m, ∀ u ∈ W₀, (y ^ m) u = 0), Nat.find_spec (⟨n, hn⟩ : ∃ m, ∀ u ∈ W₀, (y ^ m) u = 0),
      fun m hm => Nat.find_min (⟨n, hn⟩ : ∃ m, ∀ u ∈ W₀, (y ^ m) u = 0) hm⟩
  cases k with
  | zero =>
    exfalso; apply hW0; rw [eq_bot_iff]; intro u hu
    have := hk u hu; simpa using this
  | succ k' =>
  obtain ⟨v0, hv0, hTv0⟩ : ∃ v0 ∈ W₀, (y ^ k') v0 ≠ 0 := by
    by_contra h; push Not at h; exact hkmin k' (Nat.lt_succ_self _) h
  have hkill : ∀ x ∈ W₀, ∀ a ∈ adjA g, (y ^ (k' + 1)) (a x) = 0 := by
    intro x hx a ha
    rw [← Module.End.mul_apply, adjA_comm g (pow_mem hyA _) ha, Module.End.mul_apply, hk x hx,
      map_zero]
  have hycomm : ∀ x ∈ W₀, y ((y ^ k') x) = 0 := by
    intro x hx
    have : (y * y ^ k') x = 0 := by rw [← pow_succ']; exact hk x hx
    exact this
  have hcyc : ∀ x ∈ W₀, (y ^ k') x ≠ 0 → ∀ a ∈ adjA g, y (a x) = 0 →
      ∃ r : F[X], a x = aeval G r ((y ^ k') x) := by
    intro x hx hne a ha hya
    obtain ⟨q, rfl⟩ := (mem_adjA_iff g a).mp ha
    obtain ⟨r, hr⟩ := exists_eq_of_aeval_eq_zero G hf (v := x) (k := k')
      (by rw [map_pow]; exact hk x hx) (by rw [map_pow]; exact hne) hya
    exact ⟨r, by rw [hr, map_pow]⟩
  have hsimple : ∀ x ∈ W₀, ∀ r : F[X], aeval G r ((y ^ k') x) ≠ 0 →
      ∃ r' : F[X], aeval G r' (aeval G r ((y ^ k') x)) = (y ^ k') x := by
    intro x hx r hr
    exact exists_eq_of_ne_zero G hf (T₀ := (y ^ k') x) (hycomm x hx) hr
  have hnon : ∀ {v w : V}, v ∈ W₀ → w ∈ W₀ →
      ∀ u ∈ twoGen g v w, (y ^ (k' + 1)) u = 0 := by
    intro v w hv hw u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_twoGen_iff g v w u).mp hu
    rw [map_add, hkill v hv a ha, hkill w hw b hb, add_zero]
  have hdvd : ∀ h : F[X], Irreducible h → h ∣ f ^ (k' + 1) → ∀ s, aeval G h s = 0 → y s = 0 := by
    intro h hh hd s hs
    obtain ⟨q, hq⟩ := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hh).dvd_of_dvd_pow hd
    rw [mul_comm] at hq
    show aeval G f s = 0
    rw [hq, aeval_mul_apply, hs, map_zero]
  by_cases hGam : ∃ v ∈ W₀, ∃ c ∈ adjA g, B ((y ^ k') v) (c v) ≠ 0
  · obtain ⟨v, hv, c, hc, hne⟩ := hGam
    have hTv : (y ^ k') v ≠ 0 := fun h => hne (by rw [h]; simp)
    have hv0 : v ≠ 0 := fun h => hTv (by rw [h]; simp)
    refine ⟨v, hv, v, hv, ?_, ?_⟩
    · intro h; apply hv0
      have := mem_twoGen_self_left g v v; rw [h] at this; simpa using this
    · have hU : ∀ a ∈ adjA g, ∀ u ∈ twoGen g v v, a u ∈ twoGen g v v :=
        fun a ha u hu => twoGen_stable_adjA g hu ha
      refine nondegOn_of_socle g hB hg hU (p := f ^ (k' + 1)) (pow_ne_zero _ hf.ne_zero) ?_ ?_
      · intro u hu
        rw [map_pow]
        exact hnon hv hv u hu
      · intro h hh hd s hs hsy hrad
        by_contra hs0
        have hyq := hdvd h hh hd s hsy
        obtain ⟨a, ha, b, hb, hs'⟩ := (mem_twoGen_iff g v v s).mp hs
        have hs'' : s = (a + b) v := by rw [hs', LinearMap.add_apply]
        obtain ⟨r, hr⟩ := hcyc v hv hTv (a + b) (add_mem ha hb) (by rw [← hs'']; exact hyq)
        have hsr : s = aeval G r ((y ^ k') v) := hs''.trans hr
        obtain ⟨r', hr'⟩ := hsimple v hv r (hsr ▸ hs0)
        have hT : (y ^ k') v = aeval G r' s := by rw [hsr]; exact hr'.symm
        have hcv : c v ∈ twoGen g v v :=
          (mem_twoGen_iff g v v _).mpr ⟨c, hc, 0, zero_mem _, by simp⟩
        apply hne
        rw [hT]
        exact rad_apply hB hg hU hrad (aeval_mem_adjA g r') _ hcv
  · push Not at hGam
    obtain ⟨v, hv, hTv⟩ := (⟨v0, hv0, hTv0⟩ : ∃ v ∈ W₀, (y ^ k') v ≠ 0)
    have hTvW : (y ^ k') v ∈ W₀ := hstab _ (pow_mem hyA _) v hv
    obtain ⟨w, hw, hBw⟩ : ∃ w ∈ W₀, B ((y ^ k') v) w ≠ 0 := by
      by_contra h; push Not at h; exact hTv (hW _ hTvW h)
    have hadjk : IsAdj B (y ^ k') (e ^ k' * y ^ k') := by
      have := hadj.pow k'
      have hc : Commute e y := adjA_comm g he hyA
      rw [hc.mul_pow] at this
      exact this
    have hTw : (y ^ k') w ≠ 0 := fun h => hBw (by
      rw [hadjk v w, Module.End.mul_apply, h, map_zero, map_zero])
    have hBwv : B w ((y ^ k') v) ≠ 0 := fun h => hBw (by rw [hB.symm w, h]; simp)
    have hdirect : ∀ a ∈ adjA g, ∀ b ∈ adjA g, a v = b w → a v = 0 := by
      intro a ha b hb hab
      by_contra hz
      have hex2 : ∃ m, (y ^ m) (a v) = 0 := ⟨k' + 1, hkill v hv a ha⟩
      obtain ⟨m, hm, hmmin⟩ : ∃ m, (y ^ m) (a v) = 0 ∧ ∀ j < m, (y ^ j) (a v) ≠ 0 :=
        ⟨Nat.find hex2, Nat.find_spec hex2, fun j hj => Nat.find_min hex2 hj⟩
      cases m with
      | zero => exact hz (by simpa using hm)
      | succ m =>
        have hz' : (y ^ m) (a v) ≠ 0 := hmmin m (Nat.lt_succ_self m)
        have hyz' : y ((y ^ m) (a v)) = 0 := by
          have : (y * y ^ m) (a v) = 0 := by rw [← pow_succ']; exact hm
          exact this
        have ha' : y ^ m * a ∈ adjA g := mul_mem (pow_mem hyA _) ha
        have hb' : y ^ m * b ∈ adjA g := mul_mem (pow_mem hyA _) hb
        have e1 : (y ^ m) (a v) = (y ^ m * a) v := rfl
        have e2 : (y ^ m) (a v) = (y ^ m * b) w := by rw [hab]; rfl
        obtain ⟨r, hr⟩ := hcyc v hv hTv (y ^ m * a) ha' (by rw [← e1]; exact hyz')
        have hne : aeval G r ((y ^ k') v) ≠ 0 := by rw [← hr, ← e1]; exact hz'
        obtain ⟨r', hr'⟩ := hsimple v hv r hne
        have hTc : (y ^ k') v = (aeval G r' * (y ^ m * b)) w := by
          rw [← hr', ← hr, ← e1, e2]; rfl
        have hcA : aeval G r' * (y ^ m * b) ∈ adjA g := mul_mem (aeval_mem_adjA g r') hb'
        obtain ⟨r2, hr2⟩ := hcyc w hw hTw _ hcA (by rw [← hTc]; exact hycomm v hv)
        obtain ⟨q, hq, hqa⟩ := exists_isAdj_mem g hB hg (aeval_mem_adjA g r2)
        apply hBw
        rw [hTc, hr2, hqa, hGam w hw q hq]
    have hcW : ∀ u ∈ twoGen g v w, ∀ a ∈ adjA g, a u ∈ twoGen g v w :=
      fun u hu a ha => twoGen_stable_adjA g hu ha
    have hv_in : v ∈ twoGen g v w := mem_twoGen_self_left g v w
    refine ⟨v, hv, w, hw, ?_, ?_⟩
    · intro h; apply hTv
      have := hv_in; rw [h] at this
      have hv0 : v = 0 := by simpa using this
      rw [hv0]; simp
    refine nondegOn_of_socle g hB hg (fun a ha u hu => twoGen_stable_adjA g hu ha)
      (p := f ^ (k' + 1)) (pow_ne_zero _ hf.ne_zero) ?_ ?_
    · intro u hu
      rw [map_pow]
      exact hnon hv hw u hu
    · intro h hh hd s hs hsy hrad
      by_contra hs0
      have hyq := hdvd h hh hd s hsy
      obtain ⟨a, ha', b, hb, hs'⟩ := (mem_twoGen_iff g v w s).mp hs
      have hsum : (y * a) v = (-(y * b)) w := by
        have : y (a v) + y (b w) = 0 := by rw [← map_add, ← hs']; exact hyq
        rw [LinearMap.neg_apply]
        exact eq_neg_of_add_eq_zero_left this
      have hz1 := hdirect (y * a) (mul_mem hyA ha') (-(y * b))
        (neg_mem (mul_mem hyA hb)) hsum
      have hya : y (a v) = 0 := hz1
      have hyb : y (b w) = 0 := by
        have : y (a v) + y (b w) = 0 := by rw [← map_add, ← hs']; exact hyq
        rwa [hya, zero_add] at this
      obtain ⟨r1, hr1⟩ := hcyc v hv hTv a ha' hya
      obtain ⟨r2, hr2⟩ := hcyc w hw hTw b hb hyb
      have hsr : s = aeval G r1 ((y ^ k') v) + aeval G r2 ((y ^ k') w) := by
        rw [hs', hr1, hr2]
      by_cases h1 : aeval G r1 ((y ^ k') v) = 0
      · have hne2 : aeval G r2 ((y ^ k') w) ≠ 0 := by
          intro h2; apply hs0; rw [hsr, h1, h2, add_zero]
        obtain ⟨r'', hr''⟩ := hsimple w hw r2 hne2
        have hTws : (y ^ k') w = aeval G r'' s := by rw [hsr, h1, zero_add]; exact hr''.symm
        have hE : e ^ k' * e' ^ k' = 1 := by
          rw [← Commute.mul_pow (adjA_comm g he he'), hee', one_pow]
        have hop : e ^ k' * y ^ k' * e' ^ k' = y ^ k' := by
          rw [adjA_comm g (pow_mem he _) (pow_mem hyA _), mul_assoc, hE, mul_one]
        have hcv : (e' ^ k') v ∈ twoGen g v w :=
          (mem_twoGen_iff g v w _).mpr ⟨_, pow_mem he' _, 0, zero_mem _, by rw [LinearMap.zero_apply, add_zero]⟩
        have := rad_apply hB hg (fun a ha u hu => twoGen_stable_adjA g hu ha) hrad
          (aeval_mem_adjA g r'') _ hcv
        rw [← hTws, hadjk w, Module.End.mul_apply] at this
        have h3 : (e ^ k') ((y ^ k') ((e' ^ k') v)) = (y ^ k') v := by
          have := congrArg (fun T : Module.End F V => T v) hop
          simpa using this
        rw [h3] at this
        exact hBwv this
      · obtain ⟨r', hr'⟩ := hsimple v hv r1 h1
        have hs2 : aeval G r' s = (y ^ k') v + aeval G (r' * r2) ((y ^ k') w) := by
          rw [hsr, map_add, hr', aeval_mul_apply]
        have := rad_apply hB hg (fun a ha u hu => twoGen_stable_adjA g hu ha) hrad
          (aeval_mem_adjA g r') w (mem_twoGen_self_right g v w)
        rw [hs2] at this
        obtain ⟨q, hq, hqa⟩ := exists_isAdj_mem g hB hg (aeval_mem_adjA g (r' * r2))
        simp only [map_add, LinearMap.add_apply] at this
        rw [hqa, hGam w hw q hq, add_zero] at this
        exact hBw this

end NikolovSegal.KeyThm.T1.ClassNum

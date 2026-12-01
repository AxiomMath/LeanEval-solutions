module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Genmin

set_option maxSynthPendingDepth 3

/-!
# Book 6.4.10 from the leaves (`Lift6410/Leaves.lean`)

`liftDeg_cycleDegree_of_leaves` is the statement of `KLOS.liftDeg_cycleDegree`, with the positivity
`cycleDegree_pos` (F5) as an extra hypothesis (it lives in `Nodes.lean`, which imports this file).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

theorem mul_finsum_mem_real {ι : Type*} (S : Set ι) (a : ι → ℝ) (c : ℝ) :
    c * ∑ᶠ w ∈ S, a w = ∑ᶠ w ∈ S, c * a w := by
  show c * (∑ᶠ w, ∑ᶠ (_ : w ∈ S), a w) = ∑ᶠ w, ∑ᶠ (_ : w ∈ S), c * a w
  rw [mul_finsum]
  refine finsum_congr fun w => ?_
  by_cases h : w ∈ S <;> simp [h]

/-- Book 6.4.10 from the leaves; `hpos` is `cycleDegree_pos` (F5). -/
theorem liftDeg_cycleDegree_of_leaves (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (hpos : ∀ z : X, 1 ≤ height z → 0 < cycleDegree k f L z)
    (𝒟 : Set (Set (CodimOne X))) (hQ : IsQCartierPencilCof f 𝒟) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpq : ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
      (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f L c).toNat : ℕ) : ℕ∞))
    (r : ℕ) (hr2 : 2 ≤ r) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (c : ℝ), 0 < c → ∀ g : X → ℝ,
      (∀ w, height w = ((r - 1 : ℕ) : ℕ∞) → g w = c * cycleDegree k f L w) →
      ∀ z : X, height z = r → InGeneralPosition 𝒟 B z →
        liftDeg 𝒟 g z = c * μ * cycleDegree k f L z := by
  obtain ⟨e, he1, ⟨E, hE⟩, hL1⟩ := exists_residueDeg hX d hdX L hL 𝒟 hQ B hB
  obtain ⟨N, m, hm, hL2⟩ := cartier_restriction hX d hdX L hL 𝒟 hQ B hB
  obtain ⟨Ex3, hEx3, hL3⟩ := interComps_height hX d hdX 𝒟 hQ B hB
  have hef : ∀ D : 𝒟, (1 : ℝ) ≤ (e D : ℝ) := fun D => by exact_mod_cast he1 D
  have hEinf : ∃ E' : ℝ, {D : 𝒟 | (e D : ℝ) ≤ E'}.Infinite :=
    ⟨E, hE.mono fun D hD => by exact_mod_cast hD⟩
  obtain ⟨r0, hr01, hgr0, -⟩ := genmin_scale (e := fun D : 𝒟 => (e D : ℝ))
    (g := fun D : 𝒟 => (e D : ℝ)) hef hEinf 1 one_pos (by simp)
  have hr0pos : 0 < r0 := lt_of_lt_of_le one_pos hr01
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨(p : ℝ) / q * r0, mul_pos (div_pos hpR hqR) hr0pos, ?_⟩
  intro c hc g hg z hz hGP
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hs : 1 ≤ s := by omega
  have hz' : height z = ((s + 1 : ℕ) : ℕ∞) := hz
  have hg' : ∀ w, height w = (s : ℕ∞) → g w = c * cycleDegree k f L w := by
    intro w hw; exact hg w (by simpa using hw)
  have hcdz : 0 < cycleDegree k f L z :=
    hpos z (by rw [hz']; exact_mod_cast (by omega : 1 ≤ s + 1))
  have hcdzR : (0 : ℝ) < (cycleDegree k f L z : ℝ) := by exact_mod_cast hcdz
  -- the key proportionality
  have key : ∃ Ex : Set 𝒟, Ex.Finite ∧ ∀ D : 𝒟, D ∉ Ex →
      Phi k f L D.1 z * q = p * (e D : ℝ) * (cycleDegree k f L z : ℝ) := by
    obtain ⟨n, ι, hι, cc, mm, hn, hcurv, hcyc⟩ :=
      cycle_curves hX L hL 𝒟 hQ B hB s hs z hz' (hGP.1 (by rw [hz']; exact_mod_cast Nat.succ_pos s)) hGP.2
    have hTfin : ∀ i, tDeg 𝒟 (cc i) ≠ ⊤ := by
      intro i h
      have := hpq (cc i) (hcurv i).1 (hcurv i).2.1
      rw [h, ENat.mul_top (by exact_mod_cast hq.ne')] at this
      exact ENat.coe_ne_top _ this.symm
    have hGPi : ∀ i, InGeneralPosition 𝒟 B (cc i) := fun i => (hcurv i).2.2
    have hh : ∀ i, height (cc i) = ((0 + 1 : ℕ) : ℕ∞) := fun i => by
      have := (hcurv i).1
      simpa [IsCurvePt] using this
    have h2 := fun i => hL2 0 (cc i) (hh i) (hGPi i)
    have h1 := fun i => hL1 (cc i) (hcurv i).1 (hcurv i).2.1 (hTfin i)
    choose Ex2 hEx2f hEx2 using h2
    choose Ex1 hEx1f hEx1 using h1
    obtain ⟨Exz, hExzf, hExz⟩ := hL2 s z hz' hGP
    refine ⟨Exz ∪ (⋃ i, Ex2 i) ∪ (⋃ i, Ex1 i), (hExzf.union (Set.finite_iUnion hEx2f)).union
      (Set.finite_iUnion hEx1f), ?_⟩
    intro D hD
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hD
    obtain ⟨⟨hDz, hD2⟩, hD1⟩ := hD
    have ha := hExz D hDz
    have hb := hcyc (N D)
    have hcycL : (n : ℤ) ^ s * cycleDegree k f L z =
        ∑ i, (mm i : ℤ) * cycleDegree k f L (cc i) := by
      have := hcyc (InvMod.mk L)
      rw [mixedDeg_self L z s hz'] at this
      rw [Finset.sum_congr rfl (fun i _ => by rw [mixedDeg_self L (cc i) 0 (hh i)])] at this
      exact this
    have hqT : ∀ i, (q : ℝ) * ((tDeg 𝒟 (cc i)).toNat : ℝ) =
        p * (cycleDegree k f L (cc i) : ℝ) := by
      intro i
      have h := hpq (cc i) (hcurv i).1 (hcurv i).2.1
      rw [← ENat.coe_toNat (hTfin i)] at h
      have h' : q * (tDeg 𝒟 (cc i)).toNat = p * (cycleDegree k f L (cc i)).toNat := by
        exact_mod_cast h
      have hpos' := hpos (cc i) (by
        have := (hcurv i).1
        rw [show height (cc i) = 1 from this])
      have h3 : (((cycleDegree k f L (cc i)).toNat : ℤ) : ℝ) = (cycleDegree k f L (cc i) : ℝ) := by
        rw [Int.toNat_of_nonneg hpos'.le]
      have h'' : (q : ℝ) * ((tDeg 𝒟 (cc i)).toNat : ℝ) =
          p * (((cycleDegree k f L (cc i)).toNat : ℤ) : ℝ) := by exact_mod_cast h'
      rw [h'', h3]
    have A : (n : ℝ) ^ s * ((m D : ℝ) * Phi k f L D.1 z) =
        ∑ i, (mm i : ℝ) * ((m D : ℝ) * ((e D : ℝ) * ((tDeg 𝒟 (cc i)).toNat : ℝ))) := by
      rw [ha]
      have := congrArg (Int.cast : ℤ → ℝ) hb
      push_cast at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hEx1 i D (hD1 i), ← hEx2 i D (hD2 i)]
    have S1 : (n : ℝ) ^ s * ((m D : ℝ) * Phi k f L D.1 z) =
        (m D : ℝ) * (e D : ℝ) * ∑ i, (mm i : ℝ) * ((tDeg 𝒟 (cc i)).toNat : ℝ) := by
      rw [A, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have S2 : (q : ℝ) * ∑ i, (mm i : ℝ) * ((tDeg 𝒟 (cc i)).toNat : ℝ) =
        p * ∑ i, (mm i : ℝ) * (cycleDegree k f L (cc i) : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc (q : ℝ) * ((mm i : ℝ) * ((tDeg 𝒟 (cc i)).toNat : ℝ))
          = (mm i : ℝ) * ((q : ℝ) * ((tDeg 𝒟 (cc i)).toNat : ℝ)) := by ring
        _ = _ := by rw [hqT i]; ring
    have B' : (n : ℝ) ^ s * (cycleDegree k f L z : ℝ) =
        ∑ i, (mm i : ℝ) * (cycleDegree k f L (cc i) : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) hcycL
      push_cast at this
      exact this
    have hne : (n : ℝ) ^ s * (m D : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      have : (0 : ℝ) < m D := by exact_mod_cast hm D
      positivity
    apply mul_left_cancel₀ hne
    calc (n : ℝ) ^ s * (m D : ℝ) * (Phi k f L D.1 z * q)
        = q * ((n : ℝ) ^ s * ((m D : ℝ) * Phi k f L D.1 z)) := by ring
      _ = q * ((m D : ℝ) * (e D : ℝ) * ∑ i, (mm i : ℝ) * ((tDeg 𝒟 (cc i)).toNat : ℝ)) := by
          rw [S1]
      _ = (m D : ℝ) * (e D : ℝ) * ((q : ℝ) * ∑ i, (mm i : ℝ) * ((tDeg 𝒟 (cc i)).toNat : ℝ)) := by
          ring
      _ = (m D : ℝ) * (e D : ℝ) * (p * ∑ i, (mm i : ℝ) * (cycleDegree k f L (cc i) : ℝ)) := by
          rw [S2]
      _ = (m D : ℝ) * (e D : ℝ) * (p * ((n : ℝ) ^ s * (cycleDegree k f L z : ℝ))) := by
          rw [B']
      _ = _ := by ring
  obtain ⟨Exk, hExkf, hExk⟩ := key
  set K : ℝ := c * p / q * (cycleDegree k f L z : ℝ) with hKdef
  have hK : 0 < K := by positivity
  have hvals : ∀ D : 𝒟, D ∉ Exk ∪ Ex3 →
      ∑ᶠ w ∈ interComps D.1 z, g w = K * (e D : ℝ) := by
    intro D hD
    simp only [Set.mem_union, not_or] at hD
    obtain ⟨hD1, hD2⟩ := hD
    have h1 : ∑ᶠ w ∈ interComps D.1 z, g w =
        ∑ᶠ w ∈ interComps D.1 z, c * (cycleDegree k f L w : ℝ) :=
      finsum_mem_congr rfl fun w hw => hg' w (hL3 D hD2 s z hs hz' hGP w hw)
    rw [h1, ← mul_finsum_mem_real]
    have hPhi : Phi k f L D.1 z = p * (e D : ℝ) * (cycleDegree k f L z : ℝ) / q := by
      rw [eq_div_iff hqR.ne']; exact hExk D hD1
    show c * Phi k f L D.1 z = _
    rw [hPhi, hKdef]; ring
  obtain ⟨r', hr'1, hgr', hlift⟩ := genmin_scale (e := fun D : 𝒟 => (e D : ℝ))
    (g := fun D : 𝒟 => ∑ᶠ w ∈ interComps D.1 z, g w) hef hEinf K hK
    ((hExkf.union hEx3).subset fun D hD => by
      by_contra h; exact hD (hvals D h))
  have hrr : r' = r0 := by
    have : (r0 : EReal) = r' := hgr0.symm.trans hgr'
    exact_mod_cast this.symm
  unfold liftDeg
  rw [hlift, hrr, hKdef]
  ring

end KLOS.Lift6410

end

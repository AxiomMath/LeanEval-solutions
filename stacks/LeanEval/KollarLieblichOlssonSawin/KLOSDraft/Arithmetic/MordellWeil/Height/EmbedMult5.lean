module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult3

set_option maxSynthPendingDepth 3

/-!
# Piece (b): multiplication maps are eventually surjective (node `HT-3`)

Assembly of `EmbedMult1` (algebra), `EmbedMult2` (graded ring of sections) and `EmbedMult3`
(sheaf-level step).
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace KLOS.MordellWeil.Height.EmbedMult

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

theorem sheaf_step (f : X ⟶ Spec (.of k)) [IsProper f] (hL : Stacks.Ample.IsAmple X L) (c : ℕ)
    (hc : Stacks.AmpleEventualGeneration.IsFinGen (Stacks.Ample.tensorPowModule X L (c : ℤ))) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → piece L (n + c) ≤ Prod (piece L n) (piece L c) := by
  obtain ⟨I, _, σ, n₀, h⟩ := exists_sum_smul f L hL c hc
  refine ⟨n₀, fun n hn x hx => ?_⟩
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := h n hn t
  rw [map_sum]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [of_smul]
  exact mul_mem_Prod (of_mem_piece L n _) (of_mem_piece L c _)

/-- **Eventual global generation** of the powers of an ample `L`. -/
theorem exists_isFinGen_pow (hL : Stacks.Ample.IsAmple X L) :
    ∃ N : ℕ, ∀ a, N ≤ a → Stacks.AmpleEventualGeneration.IsFinGen
      (Stacks.Ample.tensorPowModule X L (a : ℤ)) := by
  obtain ⟨N, hN⟩ := Stacks.AmpleLocalGeneration.isEventuallyFinGenPowers_of_isAmple L hL
  refine ⟨N.toNat, fun a ha => hN a ?_⟩
  omega

/-- **Base-point-freeness of the high powers**: for `a ≫ 0` the sections of `L^{⊗ a}` have no common
zero (every point is in the nonvanishing locus of some global section). -/
theorem exists_basepointfree (hL : Stacks.Ample.IsAmple X L) :
    ∃ N : ℕ, ∀ a, N ≤ a → ∀ x : X, ∃ s : Γ(Stacks.Ample.tensorPowModule X L (a : ℤ), ⊤),
      x ∈ Stacks.Ample.nonvanishingLocus _ s := by
  obtain ⟨N, hN⟩ := exists_isFinGen_pow L hL
  refine ⟨N, fun a ha x => ?_⟩
  obtain ⟨m, t, ht⟩ := Stacks.StalkwiseGeneration.exists_generatesStalks_of_isFinGen (hN a ha)
  obtain ⟨i, hi⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top _ t x
    ((Stacks.StalkwiseGeneration.generatesStalks_iff_span_eq_top t).1 ht x)
  exact ⟨t i, (Stacks.NonvanishingOpen.mem_nonvanishingOpen _ _ _ x).1 hi⟩

theorem piece_mul_mem' : ∀ i j (x y : GR L), x ∈ piece L i → y ∈ piece L j → x * y ∈ piece L (i + j) :=
  fun i j x y hx hy => piece_mul_mem L i j x y hx hy

/-- **Piece (b), multiplication.** -/
theorem exists_piece_mul_le (f : X ⟶ Spec (.of k)) [IsProper f] (hL : Stacks.Ample.IsAmple X L) :
    ∃ N : ℕ, ∀ a b : ℕ, N ≤ a → N ≤ b → piece L (a + b) ≤ Prod (piece L a) (piece L b) := by
  obtain ⟨N₀, hN₀⟩ := exists_isFinGen_pow L hL
  set c := N₀ + 1 with hc
  obtain ⟨n₁, h1⟩ := sheaf_step L f hL c (hN₀ c (by omega))
  obtain ⟨n₂, h2⟩ := sheaf_step L f hL (c + 1) (hN₀ (c + 1) (by omega))
  refine exists_prod_eq_of_two (piece L) (piece_mul_mem' L) (c := c) (n₀ := max n₁ n₂) (by omega)
    (fun n hn => ?_) (fun n hn => ?_)
  · rw [Nat.add_comm c n, Prod_comm]
    exact h1 n (le_trans (le_max_left _ _) hn)
  · rw [Nat.add_comm (c + 1) n, Prod_comm]
    exact h2 n (le_trans (le_max_right _ _) hn)

/-- **Piece (b), multiplication.**  For an ample invertible sheaf `L` on a proper `k`-scheme there is
`N` such that for all `a, b ≥ N` every section of `L^{⊗ (a+b)}` is a finite sum of products
`s · t`, `s ∈ Γ(L^{⊗ a})`, `t ∈ Γ(L^{⊗ b})`: i.e. `Γ(L^a) ⊗ Γ(L^b) → Γ(L^{a+b})` is surjective. -/
theorem exists_mul_surjective (f : X ⟶ Spec (.of k)) [IsProper f] (hL : Stacks.Ample.IsAmple X L) :
    ∃ N : ℕ, ∀ a b : ℕ, N ≤ a → N ≤ b → ∀ t : Sec L (a + b),
      t ∈ AddSubgroup.closure {u : Sec L (a + b) | ∃ (s : Sec L a) (s' : Sec L b), u = smul L s s'} := by
  obtain ⟨N, hN⟩ := exists_piece_mul_le L f hL
  refine ⟨N, fun a b ha hb t => ?_⟩
  rw [← of_mem_map_closure_iff]
  exact hN a b ha hb (of_mem_piece L (a + b) t)

/-- **Piece (b), polynomial form.**  There is `N` such that for every `a ≥ N`, every family
`s : σ → Γ(L^{⊗ a})` generating `Γ(L^{⊗ a})` additively, every `n ≥ 1` and every section `t` of
`L^{⊗ (n a)}` there is an integral polynomial `P`, homogeneous of degree `n`, with
`t = P(s)` in the graded ring `⨁ₙ Γ(L^n)`.  (For a `k`-basis `s₀,…,s_r` of `Γ(L^a)` take the
family `(c, i) ↦ c • sᵢ`.) -/
theorem exists_polynomial_form (f : X ⟶ Spec (.of k)) [IsProper f] (hL : Stacks.Ample.IsAmple X L) :
    ∃ N : ℕ, ∀ a, N ≤ a → ∀ {σ : Type u} (s : σ → Sec L a),
      AddSubgroup.closure (Set.range s) = ⊤ → ∀ n, 1 ≤ n → ∀ t : Sec L (n * a),
        ∃ P : MvPolynomial σ ℤ, P.IsHomogeneous n ∧
          DirectSum.of (fun n : ℕ => Sec L n) (n * a) t =
            MvPolynomial.aeval (fun i => DirectSum.of (fun n : ℕ => Sec L n) a (s i)) P := by
  obtain ⟨N, hN⟩ := exists_piece_mul_le L f hL
  refine ⟨N, fun a ha σ s hs n hn t => ?_⟩
  have hs' : AddSubgroup.closure (Set.range fun i => DirectSum.of (fun n : ℕ => Sec L n) a (s i)) =
      piece L a := by
    have himg : Set.range (fun i => DirectSum.of (fun n : ℕ => Sec L n) a (s i)) =
        (DirectSum.of (fun n : ℕ => Sec L n) a) '' Set.range s :=
      Set.range_comp (DirectSum.of (fun n : ℕ => Sec L n) a) s
    rw [himg, ← AddMonoidHom.map_closure, hs]
    exact (AddMonoidHom.range_eq_map _).symm
  obtain ⟨P, hP, hPe⟩ := exists_homogeneous_poly (piece L) (piece_mul_mem' L)
    (fun i => DirectSum.of (fun n : ℕ => Sec L n) a (s i)) a hs' (fun m hm => by
      rw [Nat.succ_mul]
      exact hN (m * a) a (le_trans ha (Nat.le_mul_of_pos_left a hm)) ha) n hn _ (of_mem_piece L (n * a) t)
  exact ⟨P, hP, hPe.symm⟩

end KLOS.MordellWeil.Height.EmbedMult

end

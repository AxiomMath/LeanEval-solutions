module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Places
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Dominance
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.DenseCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.DenseLoc

set_option maxSynthPendingDepth 3

/-!
# Algebraic core of `horizontal_dense` (cluster P-core)

Let `ι : A ↪ K` be a finitely generated `k`-subalgebra of a field `K` (the coordinate ring of an
affine open `U` of `X`, `K = K(X)`), `𝔮 ⊂ A` a prime (the generic point `y` of a horizontal prime
divisor `D`) with `F ⊆ A_𝔮` (i.e. `F ⊆ 𝒪_{X,y}`), `F` a function field of one variable over `k`.
Then for all but finitely many places `V` of `F` there is a prime `𝔭 ⊇ 𝔮` of `A` (a point of
`D ∩ U`) with `F ∩ A_𝔭 ⊆ V` (the point lies in the fibre over `V`).

Proof. Let `S₀ ⊂ F` be the Dedekind model (`exists_dedekind_model`), `L = A_𝔮 ⊇ F`. `S₀ ⊂ L` and
`C = A[S₀] ⊂ L` is finitely generated over `k`; `B = C/(C ∩ 𝔪_L)` is a domain, finitely generated
over `S₀` and `S₀ ↪ B` (`F ∩ 𝔪_L = 0`). By `exists_ne_zero_forall_prime_comap` there is
`e ≠ 0` in `S₀` such that every prime of `S₀` avoiding `e` lifts to `B`. Exclude the finitely many
places where `e` or a generator of `S₀` is not a unit/does not lie in `V`. For another place
`V ⊇ S₀`, `V = (S₀)_{𝔭_V}`, `e ∉ 𝔭_V`; take `Q ⊂ B` over `𝔭_V`, and `𝔭 = ` preimage of `Q` in `A`.
If `a ∈ F ∩ A_𝔭` were not in `V` then `a⁻¹ = α/b` with `α ∈ 𝔭_V`, `b ∉ 𝔭_V` and
`b · t = a · α · t = s α` in `C`, contradicting primality of the preimage of `Q`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.FibresB

theorem finite_exceptional_places {k K A : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (ι : A →ₐ[k] K)
    (hι : Function.Injective ι) (F : IntermediateField k K) (hF : Algebra.trdeg k F = 1)
    [Algebra.EssFiniteType k F] (𝔮 : Ideal A) [𝔮.IsPrime]
    (hFA : ∀ a ∈ F, ∃ s t : A, t ∉ 𝔮 ∧ a * ι t = ι s) :
    {V : ValuationSubring F | (∀ c : k, algebraMap k F c ∈ V) ∧ V ≠ ⊤ ∧
      ∀ 𝔭 : Ideal A, 𝔭.IsPrime → 𝔮 ≤ 𝔭 →
        ∃ a : F, (∃ s t : A, t ∉ 𝔭 ∧ (a : K) * ι t = ι s) ∧ a ∉ V}.Finite := by
  classical
  obtain ⟨S₀, ⟨G, hG⟩, -, -, hunit, hstr⟩ := exists_dedekind_model F hF
  -- the subalgebra `C = A[S₀]` of `K`, contained in `A_𝔮`
  let C : Subalgebra k K := (⊤ : Subalgebra k A).map ι ⊔ S₀.map F.val
  have hCfg : C.FG := ((Algebra.FiniteType.out).map ι).sup (Subalgebra.FG.map _ ⟨G, hG⟩)
  have hCloc : C ≤ Dense.locSub ι 𝔮 := by
    refine sup_le ?_ ?_
    · rintro _ ⟨a, -, rfl⟩
      exact ⟨a, 1, Dense.one_notMem' 𝔮, by simp⟩
    · rintro _ ⟨x, -, rfl⟩
      exact hFA _ (x : F).2
  let φ : S₀ →ₐ[k] C := (F.val.comp S₀.val).codRestrict C
    (fun x => (le_sup_right : S₀.map F.val ≤ C) ⟨x, x.2, rfl⟩)
  let ι' : A →ₐ[k] C := ι.codRestrict C
    (fun a => (le_sup_left : (⊤ : Subalgebra k A).map ι ≤ C) ⟨a, trivial, rfl⟩)
  have hφ : (φ : S₀ →+* C).FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k S₀)
    rw [show (φ : S₀ →+* C).comp (algebraMap k S₀) = algebraMap k C from φ.comp_algebraMap]
    rw [RingHom.finiteType_algebraMap]
    exact (Subalgebra.fg_iff_finiteType C).1 hCfg
  haveI hP := Dense.maxIdeal_isPrime hι C hCloc
  obtain ⟨e, he, hlift⟩ := Dense.exists_ne_zero_forall_prime_lift (φ : S₀ →+* C) hφ
    (Dense.maxIdeal C hCloc) (fun s hs => by
      have h0 := Dense.eq_zero_of_mem_maxIdeal hι hs (by
        change (((s : F) : K))⁻¹ ∈ _
        rw [← IntermediateField.coe_inv]
        exact hFA _ ((s : F)⁻¹).2)
      have : ((s : F) : K) = 0 := congrArg Subtype.val h0
      exact Subtype.ext (by simpa using this))
  have he' : (e : F) ≠ 0 := fun h => he (Subtype.ext h)
  refine ((hunit _ he').union ((G.finite_toSet).biUnion fun g _ =>
    (show {V : ValuationSubring F | (∀ c : k, algebraMap k F c ∈ V) ∧ V ≠ ⊤ ∧ g ∉ V}.Finite from
      if hg : g = 0 then Set.Finite.subset Set.finite_empty (fun V hV => hV.2.2 (hg ▸ V.zero_mem))
      else (hunit g hg).subset fun V hV => ⟨hV.1, hV.2.1, fun h => hV.2.2 h.1⟩))).subset ?_
  rintro V ⟨hk, htop, hexc⟩
  by_contra hV
  obtain ⟨heV, heV'⟩ : (e : F) ∈ V ∧ (e : F)⁻¹ ∈ V := by
    by_contra h; exact hV (Or.inl ⟨hk, htop, h⟩)
  have hGV : ∀ g ∈ G, g ∈ V := fun g hg => by
    by_contra h; exact hV (Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hg) ⟨hk, htop, h⟩))
  -- `S₀ ⊆ V`
  have hS₀V : ∀ x ∈ S₀, x ∈ V := by
    let VA : Subalgebra k F := { V.toSubring with algebraMap_mem' := hk }
    have : S₀ ≤ VA := hG ▸ Algebra.adjoin_le (fun g hg => hGV g hg)
    exact fun x hx => this hx
  obtain ⟨𝔭V, h𝔭V, -, hViff⟩ := hstr V hk htop hS₀V
  have he𝔭 : e ∉ 𝔭V := by
    intro hmem
    obtain ⟨a, b, hb, hab⟩ := (hViff (e : F)⁻¹).1 heV'
    apply hb
    have : b = e * a := Subtype.ext (by
      rw [Subalgebra.coe_mul, ← hab]; field_simp)
    rw [this]; exact 𝔭V.mul_mem_right _ hmem
  obtain ⟨Q, hQ, hPQ, hQ𝔭⟩ := hlift 𝔭V h𝔭V he𝔭
  obtain ⟨a, ⟨s, t, ht, hst⟩, haV⟩ := hexc (Q.comap (ι' : A →+* C)) (Ideal.comap_isPrime _ _)
    (fun s hs => hPQ ⟨s, 1, hs, Dense.one_notMem' 𝔮, by simp [ι']⟩)
  have ha0 : a ≠ 0 := fun h => haV (h ▸ V.zero_mem)
  obtain ⟨α, b, hb, hαb⟩ := (hViff a⁻¹).1 ((V.mem_or_inv_mem a).resolve_left haV)
  have hα : α ∈ 𝔭V := by
    by_contra hα
    exact haV ((hViff a).2 ⟨b, α, hα, by rw [← hαb]; field_simp⟩)
  have hbα : (b : F) = a * α := by rw [← hαb]; field_simp
  have key : φ b * ι' t = φ α * ι' s := Subtype.ext (by
    show ((b : F) : K) * ι t = ((α : F) : K) * ι s
    rw [hbα, IntermediateField.coe_mul, ← hst]; ring)
  have hαQ : φ α ∈ Q := by
    rw [← hQ𝔭] at hα; exact hα
  have : φ b * ι' t ∈ Q := key ▸ Q.mul_mem_right _ hαQ
  rcases hQ.mem_or_mem this with h | h
  · apply hb; rw [← hQ𝔭]; exact h
  · exact ht h

end KLOS.FibresB

end

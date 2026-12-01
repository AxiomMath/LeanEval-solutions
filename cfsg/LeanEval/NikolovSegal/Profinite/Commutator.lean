module

public import LeanEval.NikolovSegal.Profinite.Basics
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The derived group is closed; the abelian step (nodes R3, R4)
-/

public section

namespace NikolovSegal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem continuous_prodFin (n : ℕ) : Continuous (fun x : Fin n → G => prodFin x) := by
  induction n with
  | zero => simp only [prodFin, List.ofFn_zero, List.prod_nil]; exact continuous_const
  | succ n ih =>
    simp only [prodFin, List.ofFn_succ, List.prod_cons]
    exact (continuous_apply 0).mul (ih.comp (continuous_pi fun i => continuous_apply i.succ))

theorem finite_quotient_of_isOpen (U : Subgroup G) [U.Normal] (hU : IsOpen (U : Set G)) :
    Finite (G ⧸ U) := by
  haveI : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  haveI : CompactSpace (G ⧸ U) := Quotient.compactSpace
  exact finite_of_compact_of_discrete

/-- **R3.** (Nikolov–Segal 2007 I, Thm 1.4 for `H = G`.) Given input B, the (abstract) derived
group of a topologically finitely generated profinite group is closed. -/
theorem commutator_isClosed (hB : CommWidthBound.{u}) {d : ℕ} (hG : TopFG G d) :
    IsClosed (commutator G : Set G) := by
  haveI : T2Space G := t2Space_of_profinite
  obtain ⟨f, hf⟩ := hB d
  let φ : (Fin f → G) × (Fin f → G) → G := fun p =>
    prodFin fun k => p.1 k * p.2 k * (p.1 k)⁻¹ * (p.2 k)⁻¹
  have hφ : Continuous φ := by
    refine (continuous_prodFin f).comp ?_
    refine continuous_pi fun k => ?_
    have h1 : Continuous fun p : (Fin f → G) × (Fin f → G) => p.1 k :=
      (continuous_apply k).comp continuous_fst
    have h2 : Continuous fun p : (Fin f → G) × (Fin f → G) => p.2 k :=
      (continuous_apply k).comp continuous_snd
    exact ((h1.mul h2).mul h1.inv).mul h2.inv
  have hX : IsClosed (Set.range φ) := (isCompact_range hφ).isClosed
  have hEq : (commutator G : Set G) = Set.range φ := by
    ext g
    constructor
    · intro hg
      refine mem_of_forall_openNormal hX fun U hUn hUo => ?_
      haveI := hUn
      haveI := finite_quotient_of_isOpen U hUo
      obtain ⟨s, hs, hcl⟩ := quotient_generated hG U hUo
      have hmem : QuotientGroup.mk' U g ∈ commutator (G ⧸ U) := by
        have : QuotientGroup.mk' U g ∈ (commutator G).map (QuotientGroup.mk' U) :=
          Subgroup.mem_map_of_mem _ hg
        rw [commutator, Subgroup.map_commutator] at this
        rwa [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective U)] at this
      obtain ⟨a, b, hab⟩ := hf (G ⧸ U) s hs hcl _ hmem
      choose a' ha' using fun k => QuotientGroup.mk_surjective (a k)
      choose b' hb' using fun k => QuotientGroup.mk_surjective (b k)
      refine ⟨φ (a', b'), ⟨(a', b'), rfl⟩, (φ (a', b'))⁻¹ * g, ?_, by group⟩
      rw [← QuotientGroup.eq]
      have : QuotientGroup.mk' U (φ (a', b')) = prodFin fun k => a k * b k * (a k)⁻¹ * (b k)⁻¹ := by
        simp only [φ, prodFin, map_list_prod, List.map_ofFn]
        congr 2
        funext k
        simp [Function.comp, ha', hb']
      have h2 : QuotientGroup.mk' U g = QuotientGroup.mk' U (φ (a', b')) := by rw [this]; exact hab
      exact h2.symm
    · rintro ⟨p, rfl⟩
      refine Subgroup.list_prod_mem _ ?_
      intro x hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [hEq]; exact hX

/-- **R4.** (2012, proof of Thm 5.1, abelian part.) A dense normal subgroup of finite index
containing the derived group is everything. -/
theorem eq_top_of_dense_of_commutator_le (hB : CommWidthBound.{u}) {d : ℕ} (hG : TopFG G d)
    (L : Subgroup G) [L.Normal] [L.FiniteIndex] (hL : Dense (L : Set G))
    (hc : commutator G ≤ L) : L = ⊤ := by
  haveI : T2Space G := t2Space_of_profinite
  obtain ⟨S, hSd, hSdense⟩ := hG
  set e := L.index with he_def
  have he : 0 < e := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  let R : Subgroup (Abelianization G) :=
      (powMonoidHom e : Abelianization G →* Abelianization G).range
  let ψ : G →* (Abelianization G ⧸ R) := (QuotientGroup.mk' R).comp Abelianization.of
  have hker : ∀ g, g ∈ ψ.ker ↔ ∃ c ∈ commutator G, ∃ x : G, g = c * x ^ e := by
    intro g
    simp only [MonoidHom.mem_ker, ψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, R, MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      refine ⟨g * (x ^ e)⁻¹, ?_, x, by group⟩
      rw [← Abelianization.ker_of, MonoidHom.mem_ker]
      simp [← hy]
      exact mul_inv_cancel _
    · rintro ⟨c, hcm, x, rfl⟩
      rw [← Abelianization.ker_of, MonoidHom.mem_ker] at hcm
      exact ⟨Abelianization.of x, by simp [hcm]⟩
  have hPL : ψ.ker ≤ L := by
    intro g hg
    obtain ⟨c, hcm, x, rfl⟩ := (hker g).1 hg
    exact L.mul_mem (hc hcm) (Subgroup.pow_index_mem L x)
  -- `ker ψ` is closed
  have hPclosed : IsClosed (ψ.ker : Set G) := by
    have hcomp : IsCompact ((commutator G : Set G) ×ˢ (Set.univ : Set G)) :=
      (commutator_isClosed hB ⟨S, hSd, hSdense⟩).isCompact.prod isCompact_univ
    have hcont : Continuous fun p : G × G => p.1 * p.2 ^ e := by fun_prop
    have : (ψ.ker : Set G) =
        (fun p : G × G => p.1 * p.2 ^ e) '' ((commutator G : Set G) ×ˢ Set.univ) := by
      ext g
      constructor
      · intro hg
        obtain ⟨c, hcm, x, rfl⟩ := (hker g).1 hg
        exact ⟨(c, x), ⟨hcm, Set.mem_univ _⟩, rfl⟩
      · rintro ⟨⟨c, x⟩, ⟨hcm, -⟩, rfl⟩
        exact (hker _).2 ⟨c, hcm, x, rfl⟩
    rw [this]
    exact (hcomp.image hcont).isClosed
  -- the image of the abstract subgroup is finite
  have hexp : ∀ g : G, ψ g ^ e = 1 := by
    intro g
    have h : g ^ e ∈ ψ.ker := (hker _).2 ⟨1, one_mem _, g, by simp⟩
    rwa [MonoidHom.mem_ker, map_pow] at h
  have hexpQ : ∀ q : Abelianization G ⧸ R, q ^ e = 1 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact hexp g
  let F : Subgroup (Abelianization G ⧸ R) := Subgroup.closure (ψ '' (S : Set G))
  haveI hFfin : Finite F := by
    haveI : Group.FG F := Group.fg_iff.2 ⟨_, Subgroup.closure_closure_coe_preimage,
      (Set.Finite.image ψ S.finite_toSet).preimage Subtype.val_injective.injOn⟩
    refine CommGroup.finite_of_fg_torsion F fun x => ?_
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨e, he, Subtype.ext (hexpQ _)⟩
  have hAclosed : IsClosed ((F.comap ψ : Subgroup G) : Set G) := by
    have hEq : ((F.comap ψ : Subgroup G) : Set G) = ⋃ f ∈ (F : Set _), ψ ⁻¹' {f} := by
      ext g; simp
    rw [hEq]
    refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun f _ => ?_
    by_cases h : ∃ g₀, ψ g₀ = f
    · obtain ⟨g₀, rfl⟩ := h
      have : ψ ⁻¹' {ψ g₀} = (fun g => g₀⁻¹ * g) ⁻¹' (ψ.ker : Set G) := by
        ext g
        simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
          map_mul, map_inv]
        rw [inv_mul_eq_one, eq_comm]
      rw [this]
      exact hPclosed.preimage (by fun_prop)
    · push Not at h
      have : ψ ⁻¹' {f} = ∅ := by
        ext g; simpa using (h g)
      rw [this]; exact isClosed_empty
  have hHle : Subgroup.closure (S : Set G) ≤ F.comap ψ := by
    rw [Subgroup.closure_le]
    intro s hs
    exact Subgroup.subset_closure ⟨s, hs, rfl⟩
  have htop : ∀ g : G, ψ g ∈ F := by
    intro g
    have : (Subgroup.closure (S : Set G)).topologicalClosure ≤ F.comap ψ :=
      Subgroup.topologicalClosure_minimal _ hHle hAclosed
    rw [hSdense] at this
    exact this (Subgroup.mem_top g)
  haveI : Finite ψ.range :=
    Finite.of_injective
        (fun x : ψ.range => (⟨x.1, by obtain ⟨g, hg⟩ := x.2; exact hg ▸ htop g⟩ : F))
      fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)
  haveI : ψ.ker.FiniteIndex := Subgroup.finiteIndex_ker ψ
  have hPopen : IsOpen (ψ.ker : Set G) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hPclosed
  have hLopen : IsOpen (L : Set G) := Subgroup.isOpen_mono hPL hPopen
  have hLclosed : IsClosed (L : Set G) := Subgroup.isClosed_of_isOpen L hLopen
  rw [Subgroup.eq_top_iff']
  intro g
  have : closure (L : Set G) = Set.univ := hL.closure_eq
  rw [hLclosed.closure_eq] at this
  rw [← SetLike.mem_coe, this]; trivial

end NikolovSegal

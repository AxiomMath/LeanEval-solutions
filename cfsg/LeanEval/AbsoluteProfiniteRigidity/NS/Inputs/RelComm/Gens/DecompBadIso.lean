module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DecompBadAbs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DecompDefs
import Mathlib.Tactic.Group

/-! # GENS: a minimal normal subgroup of `G/E` acting innerly on a bad chief factor `A/B`
is isomorphic to it (equivariantly). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

theorem IsBadFactor.map_normal {A B : Subgroup G} [B.Normal] (h : IsBadFactor A B) :
    (A.map (QuotientGroup.mk' B)).Normal :=
  Subgroup.Normal.map h.1 _ (QuotientGroup.mk'_surjective B)

theorem IsBadFactor.map_minimal {A B : Subgroup G} [B.Normal] (h : IsBadFactor A B)
    (P : Subgroup (G ⧸ B)) (hP : P.Normal) (hPA : P ≤ A.map (QuotientGroup.mk' B)) :
    P = ⊥ ∨ P = A.map (QuotientGroup.mk' B) := by
  have hn : (P.comap (QuotientGroup.mk' B)).Normal := Subgroup.normal_comap _
  have hBP : B ≤ P.comap (QuotientGroup.mk' B) := fun b hb => by
    rw [Subgroup.mem_comap]
    have : QuotientGroup.mk' B b = 1 := (QuotientGroup.eq_one_iff b).2 hb
    rw [this]; exact P.one_mem
  have hPA' : P.comap (QuotientGroup.mk' B) ≤ A := by
    intro g hg
    obtain ⟨a, ha, hag⟩ := hPA hg
    have : a⁻¹ * g ∈ B := QuotientGroup.eq.1 hag
    have e : g = a * (a⁻¹ * g) := by group
    rw [e]; exact A.mul_mem ha (h.2.1.le this)
  rcases h.2.2.1 _ hn hBP hPA' with h1 | h1
  · left
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective B) P, h1]
    exact QuotientGroup.map_mk'_self B
  · right
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective B) P, h1]

theorem IsBadFactor.not_comm {A B : Subgroup G} [B.Normal] (h : IsBadFactor A B) :
    ¬ IsMulCommutative (A.map (QuotientGroup.mk' B)) := by
  intro hc
  apply h.2.2.2.1
  rw [Subgroup.commutator_le]
  intro g hg k hk
  have := congrArg Subtype.val (isMulCommutative_iff.1 hc ⟨_, Subgroup.mem_map_of_mem _ hg⟩
    ⟨_, Subgroup.mem_map_of_mem _ hk⟩)
  have h2 : (g : G ⧸ B) * k = k * g := this
  show g * k * g⁻¹ * k⁻¹ ∈ B
  rw [← QuotientGroup.eq_one_iff]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [h2]; group

section InnRel

variable (E A B : Subgroup G) [E.Normal] [B.Normal]

/-- `m ∈ G/B` is the inner action on `A/B` of the class `y ∈ G/E`. -/
def InnRel (y : G ⧸ E) (m : G ⧸ B) : Prop :=
  ∃ g : G, (g : G ⧸ E) = y ∧ ∀ x ∈ A.map (QuotientGroup.mk' B),
    (g : G ⧸ B) * x * (g : G ⧸ B)⁻¹ = m * x * m⁻¹

variable {E A B}

theorem act_congr (hE : ∀ e ∈ E, ∀ a ∈ A, e * a * e⁻¹ * a⁻¹ ∈ B) {g g' : G}
    (h : (g : G ⧸ E) = g') :
    ∀ x ∈ A.map (QuotientGroup.mk' B),
      (g : G ⧸ B) * x * (g : G ⧸ B)⁻¹ = (g' : G ⧸ B) * x * (g' : G ⧸ B)⁻¹ := by
  obtain ⟨e, he, rfl⟩ : ∃ e ∈ E, g' = g * e := ⟨g⁻¹ * g', QuotientGroup.eq.1 h, by group⟩
  rintro x ⟨a, ha, rfl⟩
  have h1 := (QuotientGroup.eq_one_iff _).2 (hE e he a ha)
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
  have h2 : (e : G ⧸ B) * a * (e : G ⧸ B)⁻¹ = a := mul_inv_eq_one.1 h1
  show (g : G ⧸ B) * a * (g : G ⧸ B)⁻¹ = ((g * e : G) : G ⧸ B) * a * ((g * e : G) : G ⧸ B)⁻¹
  rw [QuotientGroup.mk_mul]
  calc (g : G ⧸ B) * a * (g : G ⧸ B)⁻¹ = (g : G ⧸ B) * ((e : G ⧸ B) * a * (e : G ⧸ B)⁻¹) *
        (g : G ⧸ B)⁻¹ := by rw [h2]
    _ = _ := by group

theorem InnRel.one : InnRel E A B 1 1 := ⟨1, by simp, by simp⟩

theorem InnRel.uniq (hE : ∀ e ∈ E, ∀ a ∈ A, e * a * e⁻¹ * a⁻¹ ∈ B)
    (hZ : ∀ m m' : G ⧸ B, m ∈ A.map (QuotientGroup.mk' B) → m' ∈ A.map (QuotientGroup.mk' B) →
      (∀ x ∈ A.map (QuotientGroup.mk' B), m * x * m⁻¹ = m' * x * m'⁻¹) → m = m')
    {y : G ⧸ E} {m m' : G ⧸ B} (hm : m ∈ A.map (QuotientGroup.mk' B))
    (hm' : m' ∈ A.map (QuotientGroup.mk' B)) (h1 : InnRel E A B y m) (h2 : InnRel E A B y m') :
    m = m' := by
  obtain ⟨g, hg, hact⟩ := h1
  obtain ⟨g', hg', hact'⟩ := h2
  refine hZ m m' hm hm' fun x hx => ?_
  rw [← hact x hx, ← hact' x hx]
  exact act_congr hE (hg.trans hg'.symm) x hx

theorem InnRel.mul {y y' : G ⧸ E} {m m' : G ⧸ B} (hm' : m' ∈ A.map (QuotientGroup.mk' B))
    (h1 : InnRel E A B y m) (h2 : InnRel E A B y' m') : InnRel E A B (y * y') (m * m') := by
  obtain ⟨g, hg, hact⟩ := h1
  obtain ⟨g', hg', hact'⟩ := h2
  refine ⟨g * g', by rw [QuotientGroup.mk_mul, hg, hg'], fun x hx => ?_⟩
  have hx' : m' * x * m'⁻¹ ∈ A.map (QuotientGroup.mk' B) :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hm' hx) (Subgroup.inv_mem _ hm')
  calc ((g * g' : G) : G ⧸ B) * x * ((g * g' : G) : G ⧸ B)⁻¹
      = (g : G ⧸ B) * ((g' : G ⧸ B) * x * (g' : G ⧸ B)⁻¹) * (g : G ⧸ B)⁻¹ := by
        rw [QuotientGroup.mk_mul]; group
    _ = (g : G ⧸ B) * (m' * x * m'⁻¹) * (g : G ⧸ B)⁻¹ := by rw [hact' x hx]
    _ = m * (m' * x * m'⁻¹) * m⁻¹ := hact _ hx'
    _ = (m * m') * x * (m * m')⁻¹ := by group

theorem InnRel.conj [A.Normal] {y : G ⧸ E} {m : G ⧸ B} (h : InnRel E A B y m) (g : G) :
    InnRel E A B ((g : G ⧸ E) * y * (g : G ⧸ E)⁻¹) ((g : G ⧸ B) * m * (g : G ⧸ B)⁻¹) := by
  haveI : (A.map (QuotientGroup.mk' B)).Normal :=
    Subgroup.Normal.map ‹A.Normal› _ (QuotientGroup.mk'_surjective B)
  obtain ⟨g0, hg0, hact⟩ := h
  refine ⟨g * g0 * g⁻¹, by rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    hg0], fun x hx => ?_⟩
  have hx' : (g : G ⧸ B)⁻¹ * x * (g : G ⧸ B) ∈ A.map (QuotientGroup.mk' B) := by
    simpa using Subgroup.Normal.conj_mem inferInstance x hx (g : G ⧸ B)⁻¹
  have := hact _ hx'
  calc ((g * g0 * g⁻¹ : G) : G ⧸ B) * x * ((g * g0 * g⁻¹ : G) : G ⧸ B)⁻¹
      = (g : G ⧸ B) * ((g0 : G ⧸ B) * ((g : G ⧸ B)⁻¹ * x * (g : G ⧸ B)) * (g0 : G ⧸ B)⁻¹) *
        (g : G ⧸ B)⁻¹ := by
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; group
    _ = (g : G ⧸ B) * (m * ((g : G ⧸ B)⁻¹ * x * (g : G ⧸ B)) * m⁻¹) * (g : G ⧸ B)⁻¹ := by
        rw [this]
    _ = ((g : G ⧸ B) * m * (g : G ⧸ B)⁻¹) * x * ((g : G ⧸ B) * m * (g : G ⧸ B)⁻¹)⁻¹ := by
        group

/-- A minimal normal subgroup `N₀` of `G/E` acting innerly on a bad chief factor `A/B` (with `E`
centralizing `A/B`) and nontrivially is equivariantly isomorphic to `A/B`. -/
theorem exists_equivariant_iso {A B : Subgroup G} [B.Normal] (hbad : IsBadFactor A B)
    (E : Subgroup G) [E.Normal]
    (hE : ∀ e ∈ E, ∀ a ∈ A, e * a * e⁻¹ * a⁻¹ ∈ B)
    (N₀ : Subgroup (G ⧸ E)) [hN : N₀.Normal]
    (hmin : ∀ P : Subgroup (G ⧸ E), P.Normal → P ≤ N₀ → P = ⊥ ∨ P = N₀)
    (hInn : ∀ y ∈ N₀, ∃ g : G, (g : G ⧸ E) = y ∧ ∃ m ∈ A.map (QuotientGroup.mk' B),
      ∀ x ∈ A.map (QuotientGroup.mk' B),
        (g : G ⧸ B) * x * (g : G ⧸ B)⁻¹ = m * x * m⁻¹)
    (hnt : ∃ g : G, (g : G ⧸ E) ∈ N₀ ∧ ∃ a ∈ A, g * a * g⁻¹ * a⁻¹ ∉ B) :
    ∃ φ : N₀ ≃* A.map (QuotientGroup.mk' B),
      ∀ (g : G) (n : N₀) (hn : QuotientGroup.mk' E g * n * (QuotientGroup.mk' E g)⁻¹ ∈ N₀),
        ((φ ⟨_, hn⟩ : A.map (QuotientGroup.mk' B)) : G ⧸ B) =
          QuotientGroup.mk' B g * φ n * (QuotientGroup.mk' B g)⁻¹ := by
  classical
  haveI := hbad.1
  haveI hMn := hbad.map_normal
  have hZ : ∀ m m' : G ⧸ B, m ∈ A.map (QuotientGroup.mk' B) → m' ∈ A.map (QuotientGroup.mk' B) →
      (∀ x ∈ A.map (QuotientGroup.mk' B), m * x * m⁻¹ = m' * x * m'⁻¹) → m = m' :=
    fun m m' hm hm' h => eq_of_conj_eq_of_minimal _ (fun P hP hPA => hbad.map_minimal P hP hPA)
      hbad.not_comm hm hm' h
  have tot : ∀ y : N₀, ∃ m : A.map (QuotientGroup.mk' B), InnRel E A B (y : G ⧸ E) m := by
    intro y
    obtain ⟨g, hg, m, hm, hact⟩ := hInn y y.2
    exact ⟨⟨m, hm⟩, g, hg, hact⟩
  choose f hf using tot
  have hfmul : ∀ a b : N₀, f (a * b) = f a * f b := by
    intro a b
    apply Subtype.ext
    exact InnRel.uniq hE hZ (f (a * b)).2 (Subgroup.mul_mem _ (f a).2 (f b).2) (hf (a * b))
      (InnRel.mul (f b).2 (hf a) (hf b))
  let f' : N₀ →* A.map (QuotientGroup.mk' B) := MonoidHom.mk' f hfmul
  have hconjf : ∀ (g : G) (n : N₀) (hn : (g : G ⧸ E) * n * (g : G ⧸ E)⁻¹ ∈ N₀),
      ((f ⟨_, hn⟩ : A.map (QuotientGroup.mk' B)) : G ⧸ B) =
        (g : G ⧸ B) * f n * (g : G ⧸ B)⁻¹ := by
    intro g n hn
    exact InnRel.uniq hE hZ (f _).2 (hMn.conj_mem _ (f n).2 _) (hf _) ((hf n).conj g)
  obtain ⟨g0, hg0N, a, ha, hna⟩ := hnt
  have hnt' : f ⟨(g0 : G ⧸ E), hg0N⟩ ≠ 1 := by
    intro h1
    obtain ⟨g', hg', hact⟩ := hf ⟨(g0 : G ⧸ E), hg0N⟩
    have h1' : ((f ⟨(g0 : G ⧸ E), hg0N⟩ : A.map (QuotientGroup.mk' B)) : G ⧸ B) = 1 :=
      congrArg Subtype.val h1
    have h3 := hact (QuotientGroup.mk' B a) (Subgroup.mem_map_of_mem _ ha)
    rw [h1'] at h3
    have h4 := act_congr hE hg' (QuotientGroup.mk' B a) (Subgroup.mem_map_of_mem _ ha)
    rw [h3] at h4
    apply hna
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have h5 : (g0 : G ⧸ B) * a * (g0 : G ⧸ B)⁻¹ = a := by
      simpa using h4.symm
    rw [h5]; group
  -- injectivity
  have hinj : Function.Injective f' := by
    let Kr : Subgroup (G ⧸ E) := f'.ker.map N₀.subtype
    have hKn : Kr.Normal := by
      refine ⟨fun y hy x => ?_⟩
      obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.1 hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have hn' : (g : G ⧸ E) * (n : G ⧸ E) * (g : G ⧸ E)⁻¹ ∈ N₀ :=
        hN.conj_mem n n.2 _
      refine Subgroup.mem_map.2 ⟨⟨_, hn'⟩, ?_, rfl⟩
      rw [MonoidHom.mem_ker]
      apply Subtype.ext
      have := hconjf g n hn'
      have h1 : ((f' n : A.map (QuotientGroup.mk' B)) : G ⧸ B) = 1 := by
        have := MonoidHom.mem_ker.1 hn
        exact congrArg Subtype.val this
      show ((f ⟨_, hn'⟩ : A.map (QuotientGroup.mk' B)) : G ⧸ B) = 1
      rw [this]
      have h1' : ((f n : A.map (QuotientGroup.mk' B)) : G ⧸ B) = 1 := h1
      rw [h1']; group
    rcases hmin Kr hKn (Subgroup.map_subtype_le _) with hK | hK
    · refine (injective_iff_map_eq_one f').2 fun n hn => ?_
      have : (n : G ⧸ E) ∈ Kr := Subgroup.mem_map.2 ⟨n, hn, rfl⟩
      rw [hK] at this
      exact Subtype.ext (Subgroup.mem_bot.1 this)
    · exfalso
      have : (g0 : G ⧸ E) ∈ Kr := by rw [hK]; exact hg0N
      obtain ⟨n, hn, hn'⟩ := Subgroup.mem_map.1 this
      have : n = ⟨(g0 : G ⧸ E), hg0N⟩ := Subtype.ext hn'
      subst this
      exact hnt' (MonoidHom.mem_ker.1 hn)
  -- surjectivity
  have hsurj : Function.Surjective f' := by
    let R : Subgroup (G ⧸ B) := f'.range.map (A.map (QuotientGroup.mk' B)).subtype
    have hRn : R.Normal := by
      refine ⟨fun y hy x => ?_⟩
      obtain ⟨r, ⟨n, rfl⟩, rfl⟩ := Subgroup.mem_map.1 hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have hn' : (g : G ⧸ E) * (n : G ⧸ E) * (g : G ⧸ E)⁻¹ ∈ N₀ :=
        hN.conj_mem n n.2 _
      refine Subgroup.mem_map.2 ⟨f' ⟨_, hn'⟩, ⟨_, rfl⟩, ?_⟩
      exact (hconjf g n hn')
    rcases hbad.map_minimal R hRn (Subgroup.map_subtype_le _) with hR | hR
    · exfalso
      have : ((f ⟨(g0 : G ⧸ E), hg0N⟩ : A.map (QuotientGroup.mk' B)) : G ⧸ B) ∈ R :=
        Subgroup.mem_map.2 ⟨_, ⟨_, rfl⟩, rfl⟩
      rw [hR] at this
      exact hnt' (Subtype.ext (Subgroup.mem_bot.1 this))
    · intro m
      have : (m : G ⧸ B) ∈ R := by rw [hR]; exact m.2
      obtain ⟨r, ⟨n, rfl⟩, hr⟩ := Subgroup.mem_map.1 this
      exact ⟨n, Subtype.ext hr⟩
  exact ⟨MulEquiv.ofBijective f' ⟨hinj, hsurj⟩, fun g n hn => hconjf g n hn⟩

end InnRel

end NikolovSegal.RelComm

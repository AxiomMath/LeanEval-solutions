module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.KTStar
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Commutator.Basic

/-! # Input B from KT* — node `kt-final` -/

public section

namespace NikolovSegal.KeyThm

universe u

open scoped commutatorElement

theorem prodFin_mul_central {M : Type*} [Monoid M] {n : ℕ} (b a : Fin n → M)
    (h : ∀ i j, Commute (b i) (a j)) :
    prodFin (fun i => b i * a i) = prodFin b * prodFin a := by
  induction n with
  | zero => simp [prodFin]
  | succ n ih =>
    have h1 := ih (fun i => b i.succ) (fun i => a i.succ) (fun i j => h _ _)
    have hc : Commute (a 0) (prodFin fun i : Fin n => b i.succ) :=
      Commute.list_prod_right _ _ (by
        intro y hy
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
        exact (h _ _).symm)
    simp only [prodFin, List.ofFn_succ, List.prod_cons] at h1 hc ⊢
    rw [h1, mul_assoc, ← mul_assoc (a 0), hc.eq]
    simp only [mul_assoc]

theorem pcomm_mul_left' {G : Type*} [Group G] (x y γ : G) :
    pcomm (x * y) γ = y⁻¹ * pcomm x γ * y * pcomm y γ := by
  unfold pcomm; group

theorem pcomm_mul_right' {G : Type*} [Group G] (m γ γ' : G) :
    pcomm m (γ * γ') = pcomm m γ' * (γ'⁻¹ * pcomm m γ * γ') := by
  unfold pcomm; group

theorem map_prodFin_monoid {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) {n : ℕ} (x : Fin n → G) :
    f (prodFin x) = prodFin fun i => f (x i) := by
  simp only [prodFin, map_list_prod, List.map_ofFn]
  rfl

/-- One step of `nilpComm`, working modulo `[[M,G],G]`. -/
theorem nilpComm_step {G : Type u} [Group G] {d : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (H M : Subgroup G) [H.Normal] [M.Normal]
    (hMH : M ≤ H) (a : Fin d → H) (w : G) (hw : w ∈ ⁅M, (⊤ : Subgroup G)⁆) :
    ∃ (b : Fin d → H) (w' : G), w' ∈ ⁅⁅M, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ ∧
      (prodFin fun i => pcomm (a i : G) (g i)) * w =
        (prodFin fun i => pcomm (b i : G) (g i)) * w' := by
  set C : Subgroup G := ⁅M, (⊤ : Subgroup G)⁆ with hC
  set N : Subgroup G := ⁅C, (⊤ : Subgroup G)⁆ with hN
  have hNn : N.Normal := inferInstance
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hcomm_mem : ∀ m ∈ M, ∀ γ : G, pcomm m γ ∈ C := by
    intro m hm γ
    have : pcomm m γ = (⁅m⁻¹, γ⁻¹⁆ : G) := by simp [pcomm, commutatorElement_def]
    rw [this]
    exact Subgroup.commutator_mem_commutator (M.inv_mem hm) (Subgroup.mem_top _)
  have hcent : ∀ c ∈ C, ∀ γ : G, π c * π γ = π γ * π c := by
    intro c hc γ
    have h0 : (⁅c, γ⁆ : G) ∈ N := Subgroup.commutator_mem_commutator hc (Subgroup.mem_top _)
    have h1 : π (⁅c, γ⁆ : G) = 1 := (QuotientGroup.eq_one_iff _).2 h0
    rw [map_commutatorElement] at h1
    exact commutatorElement_eq_one_iff_mul_comm.1 h1
  have cen : ∀ m ∈ M, ∀ γ : G, π (pcomm m γ) ∈ Subgroup.center (G ⧸ N) := by
    intro m hm γ
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
    exact (hcent _ (hcomm_mem m hm γ) δ).symm
  have conj : ∀ c ∈ C, ∀ y : G, (π y)⁻¹ * π c * π y = π c := by
    intro c hc y
    rw [mul_assoc, hcent c hc y, inv_mul_cancel_left]
  letI : CommGroup (Subgroup.center (G ⧸ N)) := IsMulCommutative.instCommGroup
  let φ : Fin d → M →* Subgroup.center (G ⧸ N) := fun i =>
    MonoidHom.mk' (fun m => ⟨π (pcomm (m : G) (g i)), cen m m.2 (g i)⟩) (by
      intro m m'
      apply Subtype.ext
      show π (pcomm ((m : G) * m') (g i)) = _
      rw [pcomm_mul_left', map_mul, map_mul, map_mul, map_inv]
      rw [conj _ (hcomm_mem m m.2 (g i)) m']
      rfl)
  let T : Subgroup (Subgroup.center (G ⧸ N)) :=
    { carrier := {q | ∃ m : Fin d → M, q = ∏ i, φ i (m i)}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩
        exact ⟨m * m', by simp [Finset.prod_mul_distrib]⟩
      inv_mem' := by
        rintro _ ⟨m, rfl⟩
        exact ⟨m⁻¹, by simp [Finset.prod_inv_distrib]⟩ }
  let ψ : G → M → Subgroup.center (G ⧸ N) := fun γ m => ⟨π (pcomm (m : G) γ), cen m m.2 γ⟩
  have hψmul : ∀ x y : G, ∀ m : M, ψ (x * y) m = ψ y m * ψ x m := by
    intro x y m
    apply Subtype.ext
    show π (pcomm (m : G) (x * y)) = π (pcomm (m : G) y) * π (pcomm (m : G) x)
    rw [pcomm_mul_right', map_mul, map_mul, map_mul, map_inv]
    have := conj _ (hcomm_mem m m.2 x) y
    rw [this]
  have hψone : ∀ m : M, ψ 1 m = 1 := by
    intro m
    apply Subtype.ext
    show π (pcomm (m : G) 1) = 1
    simp [pcomm]
  have hT : ∀ γ : G, ∀ m : M, ψ γ m ∈ T := by
    intro γ
    have hγ : γ ∈ Subgroup.closure (Set.range g) := hg ▸ Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro m
      refine ⟨Pi.mulSingle i m, ?_⟩
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.mulSingle_eq_of_ne hj])
        (by simp)]
      simp [Pi.mulSingle_eq_same, φ, ψ]
    | one => intro m; rw [hψone]; exact T.one_mem
    | mul x y _ _ hx hy => intro m; rw [hψmul]; exact T.mul_mem (hy m) (hx m)
    | inv x _ hx =>
      intro m
      have h1 := hψmul x⁻¹ x m
      rw [inv_mul_cancel, hψone] at h1
      have : ψ x⁻¹ m = (ψ x m)⁻¹ := eq_inv_of_mul_eq_one_right h1.symm
      rw [this]; exact T.inv_mem (hx m)
  have hCT : C ≤ (T.map (Subgroup.center (G ⧸ N)).subtype).comap π := by
    rw [hC, Subgroup.commutator_le]
    intro m hm γ _
    have : (⁅m, γ⁆ : G) = pcomm (m⁻¹) (γ⁻¹) := by simp [pcomm, commutatorElement_def]
    rw [this, Subgroup.mem_comap, Subgroup.mem_map]
    exact ⟨_, hT γ⁻¹ ⟨m⁻¹, M.inv_mem hm⟩, rfl⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 (hCT hw))
  -- hm : ((∏ i, φ i (m i) : center) : Q) = π w
  let b : Fin d → H := fun i => ⟨(m i : G) * (a i : G), H.mul_mem (hMH (m i).2) (a i).2⟩
  have hb : π (prodFin fun i => pcomm (b i : G) (g i)) =
      (((∏ i, φ i (m i) : Subgroup.center (G ⧸ N))) : G ⧸ N) *
        π (prodFin fun i => pcomm (a i : G) (g i)) := by
    rw [map_prodFin_monoid, map_prodFin_monoid]
    have h1 : (fun i => π (pcomm (b i : G) (g i))) =
        fun i => ((φ i (m i) : Subgroup.center (G ⧸ N)) : G ⧸ N) * π (pcomm (a i : G) (g i)) := by
      funext i
      show π (pcomm ((m i : G) * (a i : G)) (g i)) = _
      rw [pcomm_mul_left', map_mul, map_mul, map_mul, map_inv,
        conj _ (hcomm_mem (m i) (m i).2 (g i))]
      rfl
    rw [h1, prodFin_mul_central]
    · congr 1
      have h2 := map_prodFin_monoid (Subgroup.center (G ⧸ N)).subtype (fun i => φ i (m i))
      refine h2.symm.trans ?_
      exact congrArg (Subgroup.center (G ⧸ N)).subtype (List.prod_ofFn (f := fun i => φ i (m i)))
    · intro i j
      exact ((Subgroup.mem_center_iff.1 (φ i (m i)).2 _)).symm
  refine ⟨b, (prodFin fun i => pcomm (b i : G) (g i))⁻¹ *
      ((prodFin fun i => pcomm (a i : G) (g i)) * w), ?_, by group⟩
  refine (QuotientGroup.eq_one_iff _).1 ?_
  show π _ = 1
  have hm' : (((∏ i, φ i (m i) : Subgroup.center (G ⧸ N))) : G ⧸ N) = π w := hm
  rw [map_mul, map_inv, hb, map_mul, ← hm']
  have hz := Subgroup.mem_center_iff.1 (∏ i, φ i (m i)).2 (π (prodFin fun i => pcomm (a i : G) (g i)))
  rw [hz]
  exact inv_mul_cancel _

theorem lcsIter_normal {G : Type u} [Group G] (H : Subgroup G) [H.Normal] (n : ℕ) :
    ((fun K : Subgroup G => ⁅K, (⊤ : Subgroup G)⁆)^[n] H).Normal := by
  induction n with
  | zero => simpa using ‹H.Normal›
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    haveI := ih
    exact Subgroup.commutator_normal _ _

theorem lcsIter_le {G : Type u} [Group G] (H : Subgroup G) [H.Normal] (n : ℕ) :
    (fun K : Subgroup G => ⁅K, (⊤ : Subgroup G)⁆)^[n] H ≤ H := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    haveI := lcsIter_normal H n
    exact (Subgroup.commutator_le_left _ _).trans ih

/-- NS 2007 I Lemma `nilp-comm`: `[H,G] = [H,g₁]⋯[H,g_d]·[H,ₙG]` when `G = ⟨g⟩`. -/
theorem nilpComm {G : Type u} [Group G] {d : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (H : Subgroup G) [H.Normal] (n : ℕ) :
    ∀ x ∈ ⁅H, (⊤ : Subgroup G)⁆, ∃ (a : Fin d → H) (w : G),
      w ∈ (fun K : Subgroup G => ⁅K, (⊤ : Subgroup G)⁆)^[n + 1] H ∧
      x = (prodFin fun i => pcomm (a i : G) (g i)) * w := by
  induction n with
  | zero =>
    intro x hx
    refine ⟨fun _ => 1, x, by simpa using hx, ?_⟩
    simp [prodFin, pcomm]
  | succ n ih =>
    intro x hx
    obtain ⟨a, w, hw, rfl⟩ := ih x hx
    haveI := lcsIter_normal H n
    have e : ∀ k, (fun K : Subgroup G => ⁅K, (⊤ : Subgroup G)⁆)^[k + 1] H =
        ⁅(fun K : Subgroup G => ⁅K, (⊤ : Subgroup G)⁆)^[k] H, (⊤ : Subgroup G)⁆ :=
      fun k => Function.iterate_succ_apply' _ _ _
    have hw' : w ∈ ⁅(fun K : Subgroup G => ⁅K, (⊤ : Subgroup G)⁆)^[n] H, (⊤ : Subgroup G)⁆ := by
      rwa [← e]
    obtain ⟨b, w', hw'', he⟩ := nilpComm_step g hg H _ (lcsIter_le H n) a w hw'
    refine ⟨b, w', ?_, he⟩
    rw [e (n + 1), e n]
    exact hw''

/-- `X` is a product of `m` commutators `a b a⁻¹ b⁻¹`. -/
def IsCommProd {G : Type*} [Group G] (m : ℕ) (X : G) : Prop :=
  ∃ a b : Fin m → G, X = prodFin fun k => a k * b k * (a k)⁻¹ * (b k)⁻¹

theorem IsCommProd.mul {G : Type*} [Group G] {m n : ℕ} {X Y : G} (hX : IsCommProd m X)
    (hY : IsCommProd n Y) : IsCommProd (m + n) (X * Y) := by
  obtain ⟨a, b, rfl⟩ := hX
  obtain ⟨a', b', rfl⟩ := hY
  refine ⟨Fin.append a a', Fin.append b b', ?_⟩
  have e : (fun k : Fin (m + n) => Fin.append a a' k * Fin.append b b' k *
      (Fin.append a a' k)⁻¹ * (Fin.append b b' k)⁻¹) =
      Fin.append (fun k => a k * b k * (a k)⁻¹ * (b k)⁻¹)
        (fun k => a' k * b' k * (a' k)⁻¹ * (b' k)⁻¹) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  simp only [prodFin]
  rw [e, List.ofFn_fin_append, List.prod_append]

theorem isCommProd_pcomm {G : Type*} [Group G] {m : ℕ} (p q : Fin m → G) :
    IsCommProd m (prodFin fun k => pcomm (p k) (q k)) :=
  ⟨fun k => (p k)⁻¹, fun k => (q k)⁻¹, by simp [pcomm]⟩

theorem commWidthBound_of_twistedCoverQS (hTC : TwistedCoverQS.{u}) : CommWidthBound.{u} := by
  unfold CommWidthBound
  intro d
  obtain ⟨D, L, hKT⟩ := ktStar hTC d
  refine ⟨d + (D + (L + (L + L))), ?_⟩
  intro G _ _ s hs hgen x hx
  -- generators as a tuple
  let g : Fin d → G := fun i => if h : i.1 < s.card then (s.equivFin.symm ⟨i.1, h⟩ : G) else 1
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    apply Subgroup.closure_mono
    intro y hy
    refine ⟨⟨(s.equivFin ⟨y, hy⟩).1, lt_of_lt_of_le (s.equivFin ⟨y, hy⟩).2 hs⟩, ?_⟩
    simp [g]
  -- the lower central series stabilises
  let F : ℕ → Subgroup G := fun n => (fun K : Subgroup G => ⁅K, (⊤ : Subgroup G)⁆)^[n] ⊤
  have hFn : ∀ n, (F n).Normal := fun n => lcsIter_normal ⊤ n
  have hFs : ∀ n, F (n + 1) = ⁅F n, (⊤ : Subgroup G)⁆ := fun n => Function.iterate_succ_apply' _ _ _
  have hanti : Antitone F := by
    apply antitone_nat_of_succ_le
    intro n
    haveI := hFn n
    rw [hFs]
    exact Subgroup.commutator_le_left _ _
  obtain ⟨i, j, hij, hFij⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hstab : ∃ N, F (N + 1) = F N := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨i, le_antisymm (hanti (Nat.le_succ i)) ?_⟩
      exact hFij ▸ hanti (Nat.succ_le_of_lt h)
    · refine ⟨j, le_antisymm (hanti (Nat.le_succ j)) ?_⟩
      exact hFij ▸ hanti (Nat.succ_le_of_lt h)
  obtain ⟨N, hN⟩ := hstab
  haveI := hFn N
  have hK : ⁅F N, (⊤ : Subgroup G)⁆ = F N := by rw [← hFs, hN]
  have hx' : x ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := by
    rwa [commutator_def] at hx
  obtain ⟨a, w, hw, rfl⟩ := nilpComm g hg ⊤ N x hx'
  have hw' : w ∈ F N := by
    have : (fun K : Subgroup G => ⁅K, (⊤ : Subgroup G)⁆)^[N + 1] ⊤ = F N := hN
    rwa [this] at hw
  obtain ⟨t, -, -, ht⟩ := hKT G g hg (F N) hK w hw'
  have h1 : IsCommProd d (prodFin fun i => pcomm (a i : G) (g i)) := isCommProd_pcomm _ _
  have h2 : IsCommProd D (prodFin fun i => pcomm (t.x i) (t.x' i)) := isCommProd_pcomm _ _
  have h3 : ∀ i : Fin 3, IsCommProd L (mainProd (t.u i) (t.z i)) := fun i => isCommProd_pcomm _ _
  have h4 : IsCommProd (L + (L + L)) (prodFin fun i : Fin 3 => mainProd (t.u i) (t.z i)) := by
    have := (h3 0).mul ((h3 1).mul (h3 2))
    simpa [prodFin, List.ofFn_succ, mul_assoc] using this
  have h5 := h1.mul (h2.mul h4)
  rw [← ht]
  exact h5

end NikolovSegal.KeyThm

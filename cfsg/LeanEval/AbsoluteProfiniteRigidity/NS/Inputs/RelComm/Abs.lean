module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Statement
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Assembly
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.AcceptSeries
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.OutDerived
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Facts
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Assemble

/-! # ABS (NS12 §3: Key Theorem with fixed generators, `H ≤ G₀`)

Assembly: `exists_accept_series` (`KT/AcceptSeries.lean`) splits `[H,G]` into one round
`∏ᵢ [H,gᵢ]`, the acceptable section `H₁/H₂` (fixed-generator Key Theorem `fkt` in `G ⧸ H₂`,
lifted), the narrow part `H₂/H₃` (`c` rounds), and the acceptable `H₃` (`fkt` in `G`).  A datum
value `∏_b c(v b, rep g k)` is `B·k` rounds `∏ᵢ [vᵢ, gᵢ]` (pad with `[1, gᵢ⁻¹] = 1`). -/

public section

namespace NikolovSegal.RelComm

universe u

/-- `x` is a product of `n` ABS-rounds with entries in `H`. -/
def AbsR {G : Type u} [Group G] (H : Subgroup G) {m : ℕ} (g : Fin m → G) (n : ℕ) (x : G) : Prop :=
  ∃ a b : Fin n → Fin m → H,
    x = prodFin fun k => prodFin fun i =>
      ((a k i : G))⁻¹ * (g i)⁻¹ * (a k i : G) * g i *
        (((b k i : G))⁻¹ * g i * (b k i : G) * (g i)⁻¹)

section AbsR

variable {G : Type u} [Group G] {H : Subgroup G} {m : ℕ} {g : Fin m → G}

theorem AbsR.mul {n n' : ℕ} {x x' : G} (h1 : AbsR H g n x) (h2 : AbsR H g n' x') :
    AbsR H g (n + n') (x * x') := by
  obtain ⟨a, b, rfl⟩ := h1
  obtain ⟨a', b', rfl⟩ := h2
  refine ⟨Fin.append a a', Fin.append b b', ?_⟩
  rw [prodFin_add']
  simp [Fin.append_left, Fin.append_right]

theorem AbsR.one (n : ℕ) : AbsR H g n 1 :=
  ⟨fun _ _ => 1, fun _ _ => 1, by
    simp only [OneMemClass.coe_one, inv_one, one_mul, mul_one, inv_mul_cancel, mul_inv_cancel, prodFin_one']⟩

theorem AbsR.prod {c : ℕ} : ∀ {n : ℕ} (F : Fin n → G), (∀ i, AbsR H g c (F i)) →
    AbsR H g (n * c) (prodFin F)
  | 0, F, _ => by rw [prodFin_zero', Nat.zero_mul]; exact AbsR.one 0
  | n + 1, F, hF => by
    rw [prodFin_succ']
    have := (hF 0).mul (AbsR.prod (fun i : Fin n => F i.succ) (fun i => hF _))
    rwa [show (n + 1) * c = c + n * c by rw [Nat.succ_mul, Nat.add_comm]]

theorem prodFin_mul_split {k m : ℕ} (f : Fin (k * m) → G) :
    prodFin f = prodFin fun p : Fin k => prodFin fun i : Fin m => f (finProdFinEquiv (p, i)) := by
  simp only [prodFin]
  rw [List.ofFn_mul, List.prod_flatten]
  simp [List.prod_ofFn, finProdFinEquiv, add_comm, mul_comm] <;> rfl

theorem absR_cProd {k : ℕ} (v : Fin (k * m) → G) (hv : ∀ j, v j ∈ H) :
    AbsR H g k (cProd v (rep g k)) := by
  refine ⟨fun p i => ⟨v (finProdFinEquiv (p, i)), hv _⟩, fun _ _ => 1, ?_⟩
  rw [cProd, prodFin_mul_split]
  simp [tc, rep]

theorem absR_datum {B k : ℕ} (v : FDatum G B k m) (hv : ∀ b j, v b j ∈ H) :
    AbsR H g (B * k) (FDatum.val g v) := by
  rw [FDatum.val]
  exact AbsR.prod (c := k) _ fun b => absR_cProd _ (hv b)

end AbsR

theorem absBound_of_classification (hCFSG : TauCeti.ClassificationStatement.{u})
    (hM : MaxSubgroupGrowthASWeak.{u})
    (hT1 : KeyThm.TwistedQuasisimple.{u}) :
    AbsBound.{u} := by
  intro m
  obtain ⟨B, k, hFKT⟩ := fkt.{u} hM (boundedGenSimple_of_classification hCFSG) hT1 m
  obtain ⟨c, hc⟩ := exists_accept_series.{u} (outDerivedBound_of_classification hCFSG)
    (KeyThm.quasisimpleCommWidth_of_classification hCFSG) m
  refine ⟨1 + (B * k + (c + B * k)), ?_⟩
  intro G _ _ g hg H hHn hH x hx
  obtain ⟨H₁, H₂, H₃, hH₂, hH₁n, hH₃n, h32, h21, h1H, hround, hacc2, hnarrow, hacc3⟩ :=
    hc G g hg H hH
  haveI := hH₂
  haveI := hH₁n
  haveI := hH₃n
  have hle1 : H₁ ≤ H := h1H.trans (Subgroup.commutator_le_left _ _)
  have hle2 : H₂ ≤ H := h21.trans hle1
  have hle3 : H₃ ≤ H := h32.trans hle2
  obtain ⟨a, y, hy, rfl⟩ := hround x hx
  -- quotient step
  let f : G →* G ⧸ H₂ := QuotientGroup.mk' H₂
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective H₂
  haveI : (H₁.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have hgq : Subgroup.closure (Set.range (f ∘ g)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, hg, Subgroup.map_top_of_surjective f hf]
  obtain ⟨t, htH, htg, htv⟩ := hFKT (G ⧸ H₂) (f ∘ g) hgq (H₁.map f) hacc2 (f y)
    (Subgroup.mem_map_of_mem f hy)
  obtain ⟨v, hvH, -, hvv⟩ := FDatum.lift_of_quotient g H₂ H₁ h21 y t htH htg htv
  have hy2 : (FDatum.val g v)⁻¹ * y ∈ H₂ := hvv
  obtain ⟨a', b', y₃, hy₃, hnar⟩ := hnarrow _ hy2
  obtain ⟨w, hwH, -, hwv⟩ := hFKT G g hg H₃ hacc3 y₃ hy₃
  have hr1 : AbsR H g 1 (prodFin fun i => ((a i : G))⁻¹ * (g i)⁻¹ * (a i : G) * g i) :=
    ⟨fun _ => a, fun _ _ => 1, by simp [prodFin_succ', prodFin_zero']⟩
  have e : y = FDatum.val g v * ((prodFin fun k => prodFin fun i =>
            ((a' k i : G))⁻¹ * (g i)⁻¹ * (a' k i : G) * g i *
              (((b' k i : G))⁻¹ * g i * (b' k i : G) * (g i)⁻¹)) * FDatum.val g w) := by
    rw [hwv, ← hnar]; simp
  have hnn : AbsR H g c (prodFin fun k => prodFin fun i =>
            ((a' k i : G))⁻¹ * (g i)⁻¹ * (a' k i : G) * g i *
              (((b' k i : G))⁻¹ * g i * (b' k i : G) * (g i)⁻¹)) := ⟨a', b', rfl⟩
  have h := (hr1.mul (((absR_datum v fun b j => hle1 (hvH b j))).mul
    (hnn.mul
      ((absR_datum w fun b j => hle3 (hwH b j))))))
  rw [← e] at h
  obtain ⟨A, Bb, hAB⟩ := h
  refine ⟨A, Bb, ?_⟩
  exact hAB

end NikolovSegal.RelComm

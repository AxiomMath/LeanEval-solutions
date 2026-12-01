module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Psi
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePDecomp

/-!
# The A₁(q) root groups commute with `ψ(SL₃)`; `ψ(SL₃) ≤ LeviP`  (route P, ²E₆ Levi identification)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem commute_node1 {a : Fin (Tag.rank .E6)} (ha : a = nd 0 ∨ a = nd 2 ∨ a = nd 4 ∨ a = nd 5)
    {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) (c d : k) :
    Commute (e6Data_valid.xm k (s • Pi.single (nd 1) 1) c)
      (e6Data_valid.xm k (s' • Pi.single a 1) d) := by
  have hroot : ∀ (x : Fin (Tag.rank .E6)) (t : ℤ), (t = 1 ∨ t = -1) →
      IsRoot .E6 (t • Pi.single x 1) := fun x t ht => by
    rcases ht with rfl | rfl
    · rw [one_smul]; exact .basis x
    · rw [neg_one_smul]; exact isRoot_neg_single _ x
  refine commute_xm (hroot _ s hs) (hroot a s' hs') ?_ (not_isRoot_of_form ?_) c d <;>
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;>
    rcases hs' with rfl | rfl <;> decide

theorem commute_node1_phi {s : ℤ} (hs : s = 1 ∨ s = -1) (c : k) (g : SL(3, k)) :
    Commute (e6Data_valid.xm k (s • Pi.single (nd 1) 1) c) (phi g) := by
  have hle : (Subgroup.centralizer {e6Data_valid.xm k (s • Pi.single (nd 1) 1) c}).comap phi = ⊤ := by
    rw [eq_top_iff, ← closure_Gen4, Subgroup.closure_le]
    intro h hh
    rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨a, s', c', ha, hs', hgc⟩ := phi_gen hh
    rw [hgc]
    exact (commute_node1 (by rcases ha with rfl | rfl <;> simp) hs hs' c c').eq
  have := Subgroup.mem_comap.1 (hle ▸ Subgroup.mem_top g)
  rw [Subgroup.mem_centralizer_iff] at this
  exact this _ rfl

theorem commute_node1_sigma_phi (θ : k →+* k) {s : ℤ} (hs : s = 1 ∨ s = -1) (c : k)
    (g : SL(3, k)) :
    Commute (e6Data_valid.xm k (s • Pi.single (nd 1) 1) c) (sigma k θ (phi g)) := by
  have gen : ∀ h ∈ Gen4 k, Commute (e6Data_valid.xm k (s • Pi.single (nd 1) 1) c)
      (sigma k θ (phi h)) := by
    intro h hh
    obtain ⟨a, s', c', ha, hs', hgc⟩ := phi_gen hh
    have hr' : rhoPerm a = nd 0 ∨ rhoPerm a = nd 2 ∨ rhoPerm a = nd 4 ∨ rhoPerm a = nd 5 := by
      rcases ha with h | h
      · exact Or.inr (Or.inr (Or.inr (by rw [h]; exact rhoPerm_nd0)))
      · exact Or.inr (Or.inr (Or.inl (by rw [h]; exact rhoPerm_nd2)))
    rw [hgc, sigma_xm_smul_single θ hs']
    exact commute_node1 (a := rhoPerm a) hr' hs hs' c _
  have hle : (Subgroup.centralizer {e6Data_valid.xm k (s • Pi.single (nd 1) 1) c}).comap
      ((sigma k θ).comp phi) = ⊤ := by
    rw [eq_top_iff, ← closure_Gen4, Subgroup.closure_le]
    intro h hh
    rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact (gen h hh).eq
  have h2 : g ∈ (Subgroup.centralizer {e6Data_valid.xm k (s • Pi.single (nd 1) 1) c}).comap
      ((sigma k θ).comp phi) := by rw [hle]; trivial
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff] at h2
  exact h2 _ rfl

theorem node1_form {s : ℤ} (hs : s = 1 ∨ s = -1) {g : fixedGroup k θ}
    (hg : g ∈ twistedRootGroup k θ (s • Pi.single (nf 0) 1)) :
    ∃ c : k, (g : e6Data_valid.minGroup k) = e6Data_valid.xm k (s • Pi.single (nd 1) 1) c := by
  have hfix : ∀ t : ℤ, (t = 1 ∨ t = -1) → TwistedE6.rho (t • Pi.single (nd 1) 1) =
      t • Pi.single (nd 1) 1 := by
    intro t ht
    rcases ht with rfl | rfl
    · rw [one_smul, TwistedE6.rho_single]; congr 2
    · rw [neg_one_smul, TwistedE6.rho_neg_single]; congr 2
  have hroot : IsRoot .E6 (s • Pi.single (nd 1) 1) := by
    rcases hs with rfl | rfl
    · rw [one_smul]; exact .basis _
    · rw [neg_one_smul]; exact isRoot_neg_single _ _
  have hp : proj (s • Pi.single (nd 1) 1) = s • Pi.single (nf 0) 1 := by
    rcases hs with rfl | rfl
    · rw [one_smul, one_smul, proj_single]; rfl
    · rw [neg_one_smul, neg_one_smul, proj_neg_single]; rfl
  obtain ⟨c, -, hc⟩ := (mem_twistedRootGroup_iff_of_fixed θ hroot hp (hfix s hs) g).1 hg
  exact ⟨c, hc⟩

/-- the A₁(q) root groups commute with `ψ(SL₃)` -/
theorem commute_psi_A1 {s : ℤ} (hs : s = 1 ∨ s = -1) {x : fixedGroup k θ}
    (hx : x ∈ twistedRootGroup k θ (s • Pi.single (nf 0) 1)) (g : SL(3, k)) :
    Commute x (psiLevi θ hθ g) := by
  obtain ⟨c, hc⟩ := node1_form hs hx
  refine Subtype.ext ?_
  change (x : e6Data_valid.minGroup k) * (phi g * sigma k θ (phi g)) =
    (phi g * sigma k θ (phi g)) * x
  rw [hc]
  exact ((commute_node1_phi hs c g).mul_right (commute_node1_sigma_phi θ hs c g)).eq

end CFSG.LeanEval.Ore.TwistedE6Core

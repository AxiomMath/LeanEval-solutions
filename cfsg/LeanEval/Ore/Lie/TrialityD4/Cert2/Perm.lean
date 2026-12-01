module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Sound

/-! The eight generator permutations of `Fin 819`, from the literal lists `permL k`. -/

@[expose] public section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

/-- Generator `k` on points, as a function. -/
def permFun (k : Fin 8) (i : Fin 819) : Fin 819 :=
  ⟨(permL k).getD i 0, ((permL_spec k k.2).2 i i.2).1⟩

theorem permFun_involutive (k : Fin 8) : Function.Involutive (permFun k) := fun i =>
  Fin.ext ((permL_spec k k.2).2 i i.2).2

/-- Generator `k` on points. -/
def permOf (k : Fin 8) : Equiv.Perm (Fin 819) := (permFun_involutive k).toPerm

@[simp] theorem permOf_val (k : Fin 8) (i : Fin 819) : (permOf k i : ℕ) = (permL k).getD i 0 :=
  rfl

end CFSG.LeanEval.Ore.TrialityD4Cert2

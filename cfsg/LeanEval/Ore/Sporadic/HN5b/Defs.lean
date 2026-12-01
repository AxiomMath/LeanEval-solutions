module

public import CFSG.Certificates.Kernel.Common.Loop
public import CFSG.Certificates.Kernel.MonsterConv.Perm

/-! # Bit-sliced `F_5` vector arithmetic on `L` lanes (HN-5b, orbit model)

A coordinate `X` is a Nat of three bit-planes (binary digits of the value `0..4` in each lane), plane `b` at
bit offset `b * L`; a *one-hot stack* has five planes `[x = s]`, `s = 0..4`.  Every definition takes the lane
count `L` as an argument (a literal `2097152` in the kernel computations, a variable in the proofs). -/

public section

namespace Om

open CFSG.KC CFSG.KC.Loop

@[expose] noncomputable def ONE (L : Nat) : Nat := Nat.sub (Nat.shiftLeft (nat_lit 1) L) (nat_lit 1)

/-- plane `s` of a stack -/
@[expose] noncomputable def pln (L S s : Nat) : Nat :=
  Nat.land (Nat.shiftRight S (Nat.mul s L)) (ONE L)

@[expose] noncomputable def nt (L x : Nat) : Nat := Nat.xor (ONE L) x

/-- `x` if the bit `c` is `1`, else its complement -/
@[expose] noncomputable def sel (L c b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nt L b) (fun _ _ => b) c

/-- indicator of `value = a` (`a < 5`) for a binary-coded coordinate `X` -/
@[expose] noncomputable def ind (L X a : Nat) : Nat :=
  Nat.land (Nat.land (sel L (Nat.mod a (nat_lit 2)) (pln L X (nat_lit 0)))
    (sel L (Nat.mod (Nat.div a (nat_lit 2)) (nat_lit 2)) (pln L X (nat_lit 1))))
    (sel L (Nat.div a (nat_lit 4)) (pln L X (nat_lit 2)))

@[expose] noncomputable def stack5 (L : Nat) (f : Nat → Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (f (nat_lit 0)) (Nat.shiftLeft (f (nat_lit 1)) L))
    (Nat.shiftLeft (f (nat_lit 2)) (Nat.mul (nat_lit 2) L)))
    (Nat.shiftLeft (f (nat_lit 3)) (Nat.mul (nat_lit 3) L)))
    (Nat.shiftLeft (f (nat_lit 4)) (Nat.mul (nat_lit 4) L))

/-- one-hot stack of a binary-coded coordinate -/
@[expose] noncomputable def oh (L X : Nat) : Nat := stack5 L (ind L X)

/-- inverse of `c` modulo 5 -/
@[expose] noncomputable def inv5 (c : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun c' _ =>
    Nat.rec (motive := fun _ => Nat) (nat_lit 1) (fun c'' _ =>
      Nat.rec (motive := fun _ => Nat) (nat_lit 3) (fun c''' _ =>
        Nat.rec (motive := fun _ => Nat) (nat_lit 2) (fun _ _ => nat_lit 4) c''') c'') c') c

/-- one-hot stack of the constant zero -/
@[expose] noncomputable def zer (L : Nat) : Nat :=
  stack5 L fun s => Nat.rec (motive := fun _ => Nat) (ONE L) (fun _ _ => nat_lit 0) s

/-- stack of `c * x` (`c < 5`) from the stack of `x`: lane value `s` of the result is value `inv5 c * s` of `x` -/
@[expose] noncomputable def scl (L c S : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (zer L)
    (fun _ _ => stack5 L fun s => pln L S (Nat.mod (Nat.mul (inv5 c) s) (nat_lit 5))) c

/-- stack of `x + y` from the stacks of `x`, `y` -/
@[expose] noncomputable def cnv (L S T : Nat) : Nat :=
  stack5 L fun s =>
    Nat.lor (Nat.lor (Nat.lor (Nat.lor
      (Nat.land (pln L S (nat_lit 0)) (pln L T (Nat.mod s (nat_lit 5))))
      (Nat.land (pln L S (nat_lit 1)) (pln L T (Nat.mod (Nat.add s (nat_lit 4)) (nat_lit 5)))))
      (Nat.land (pln L S (nat_lit 2)) (pln L T (Nat.mod (Nat.add s (nat_lit 3)) (nat_lit 5)))))
      (Nat.land (pln L S (nat_lit 3)) (pln L T (Nat.mod (Nat.add s (nat_lit 2)) (nat_lit 5)))))
      (Nat.land (pln L S (nat_lit 4)) (pln L T (Nat.mod (Nat.add s (nat_lit 1)) (nat_lit 5))))

/-- the sum `∑_{i<m} c i * x_i` as a stack, `c i` coefficients and `X i` the binary coordinates -/
@[expose] noncomputable def rowSum (L : Nat) (c : Nat → Nat) (X : Nat → Nat) (m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (zer L)
    (fun i acc => strictN acc fun a => cnv L a (scl L (c i) (oh L (X i)))) m


/-- row `j` check: `∑_i c j i * x_i = x_j ∘ σ` where `σ` is the permutation of the net `N` (`k` stages, `L = 2^k` lanes);
`c j i` the matrix entries, `X i` the three-plane coordinates -/
@[expose] noncomputable def rowOK (L k N : Nat) (c : Nat → Nat → Nat) (X : Nat → Nat) (m j : Nat) : Bool :=
  Nat.beq (rowSum L (c j) X m) (oh L (CFSG.KC.MonsterConv.Perm.netApply k L (CFSG.KC.MonsterConv.Perm.repU L (nat_lit 3)) N (X j)))


/-- state `S = lt | eq << L` after some prefix -/
@[expose] noncomputable def cmpStep (L S a : Nat) : Nat :=
  Nat.lor
    (Nat.lor (pln L S (nat_lit 0))
      (Nat.land (Nat.land (pln L S (nat_lit 1)) (nt L a)) (Nat.shiftRight a (nat_lit 1))))
    (Nat.shiftLeft (Nat.land (pln L S (nat_lit 1)) (nt L (Nat.xor a (Nat.shiftRight a (nat_lit 1)))))
      L)

@[expose] noncomputable def cmpFold (L : Nat) (A : Nat → Nat) (m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (Nat.shiftLeft (ONE L) L)
    (fun i S => strictN S fun S => cmpStep L S (A i)) m

/-- `Y` stacks `m` planes; after the sort net `Nτ` their lexicographic values increase on the lanes `< n - 1` -/
@[expose] noncomputable def sortOK (L k Nτ Y m n : Nat) : Bool :=
  Nat.beq
    (Nat.land
      (pln L (cmpFold L (fun i => pln L (CFSG.KC.MonsterConv.Perm.netApply k L
        (CFSG.KC.MonsterConv.Perm.repU L m) Nτ Y) i) m) (nat_lit 0))
      (Nat.sub (Nat.shiftLeft (nat_lit 1) (Nat.sub n (nat_lit 1))) (nat_lit 1)))
    (Nat.sub (Nat.shiftLeft (nat_lit 1) (Nat.sub n (nat_lit 1))) (nat_lit 1))


/-- one reachability step on lane sets: `M ∪ α M ∪ β M`, where `Ra, Rb` are the reversed nets of `α, β` -/
@[expose] noncomputable def reachStep (L k Ra Rb M : Nat) : Nat :=
  Nat.lor (Nat.lor M (CFSG.KC.MonsterConv.Perm.netApply k L (CFSG.KC.MonsterConv.Perm.repU L (nat_lit 1)) Ra M))
    (CFSG.KC.MonsterConv.Perm.netApply k L (CFSG.KC.MonsterConv.Perm.repU L (nat_lit 1)) Rb M)

@[expose] noncomputable def reachFold (L k Ra Rb : Nat) (D : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 1) (fun _ M => strictN M fun M => reachStep L k Ra Rb M) D

/-- after `D` steps from lane `0` exactly the lanes `< n` are reached -/
@[expose] noncomputable def reachOK (L k Ra Rb D n : Nat) : Bool :=
  Nat.beq (reachFold L k Ra Rb D) (Nat.sub (Nat.shiftLeft (nat_lit 1) n) (nat_lit 1))


/-- lane-wise validity of a three-plane coordinate: no lane has a value `≥ 5` -/
@[expose] noncomputable def validOK (L X : Nat) : Bool :=
  Nat.beq (Nat.land (pln L X (nat_lit 2)) (Nat.lor (pln L X (nat_lit 0)) (pln L X (nat_lit 1)))) (nat_lit 0)

/-- the value of lane `0` of a three-plane coordinate -/
@[expose] noncomputable def val0 (L X : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mod X (nat_lit 2)) (Nat.mul (nat_lit 2) (Nat.mod (Nat.shiftRight X L) (nat_lit 2))))
    (Nat.mul (nat_lit 4) (Nat.mod (Nat.shiftRight X (Nat.mul (nat_lit 2) L)) (nat_lit 2)))

/-- the stack of `m` planes: plane `i` is plane `2 - i % 3` of coordinate `i / 3` (big-endian digits) -/
@[expose] noncomputable def ystack (L : Nat) (X : Nat → Nat) (m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 0)
    (fun i acc => Nat.lor acc (Nat.shiftLeft (pln L (X (Nat.div i (nat_lit 3)))
      (Nat.sub (nat_lit 2) (Nat.mod i (nat_lit 3)))) (Nat.mul i L))) m

end Om

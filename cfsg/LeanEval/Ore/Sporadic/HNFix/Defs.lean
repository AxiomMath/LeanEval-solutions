module

public import CFSG.Certificates.Kernel.MonsterConv.PermValid

public section

namespace Ore.HNFix

open CFSG.KC.MonsterConv.Perm

/-- Plane stack (21 planes of 2^21 bits) of column `c` of the HNPAIR01 payload `RAW`
(64-bit records, column `c` at bit offset `32 c`), padded with the identity on `[1140000, 2^21)`. -/
@[expose] noncomputable def colPl (RAW c : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 0)
    (fun b acc => Nat.lor acc (Nat.shiftLeft
      (Nat.lor (rawPlane RAW (nat_lit 64) (nat_lit 2097152) (nat_lit 21) c b)
        (Nat.land (idPlane (nat_lit 2097152) b)
          (Nat.xor (ones (nat_lit 2097152)) (ones (nat_lit 1140000)))))
      (Nat.mul b (nat_lit 2097152)))) (nat_lit 21)

end Ore.HNFix

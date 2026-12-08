import Mathlib.Tactic
namespace PEqualNP.Outside.L_pcx_726.Bench
def loopB : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, x => (!(Nat.beq (Nat.xor (Nat.land x 1048575) 6) 0) || Nat.beq (Nat.lor x 3) 0) && loopB f (Nat.add x 7)
theorem benchB : loopB 20000 5 = true := by decide +kernel
end PEqualNP.Outside.L_pcx_726.Bench

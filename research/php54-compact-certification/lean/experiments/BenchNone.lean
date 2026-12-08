import Mathlib.Tactic
namespace PEqualNP.Outside.L_pcx_726.Bench
def loopC : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, x => loopC f (Nat.add x 7)
theorem benchC : loopC 20000 5 = true := by decide +kernel
end PEqualNP.Outside.L_pcx_726.Bench

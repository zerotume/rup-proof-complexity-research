import Mathlib.Tactic
namespace PEqualNP.Outside.L_pcx_726.Bench
def loopA : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, x => ((x &&& 1048575) ^^^ 6 != 0 || (x ||| 3) == 0) && loopA f (x + 7)
theorem benchA : loopA 20000 5 = true := by decide +kernel
end PEqualNP.Outside.L_pcx_726.Bench

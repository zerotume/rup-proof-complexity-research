import PHPCatMain
namespace PEqualNP.Outside.L_pcx_726
-- Controls (diagnostic). EXPECTED: posA passes; negA, negB, negC each FAIL.
-- negA: D6 at {¬x00,¬x01,¬x02,¬x10,¬x11} (PHP hint) without cores: genuine conflict.
theorem negA : leafX (968704, 0) [] (0, 55) (72, 838839) = true := by decide +kernel
-- posA: same leaf, excused by the size-4 core {¬x00,¬x01,¬x10,¬x11} (mask 51).
theorem posA : leafX (968704, 0) [51] (0, 55) (72, 838839) = true := by decide +kernel
-- negB: a wrongly chosen size-5 core (mask 55) whose escape flip on x02 fails.
theorem negB : escAllB iv54 (leafE (968704, 0)) (stepX (968704, 0)) vars54 5
    ([55].map coreOfMask) = true := by decide +kernel
-- negC: witness falsifying the extra clause x33 ∨ ¬x41 ∨ ¬x42.
theorem negC : clauseP (393216, 32768) (32768, 393216) = true := by decide +kernel
end PEqualNP.Outside.L_pcx_726

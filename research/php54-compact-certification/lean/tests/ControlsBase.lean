import PHPBase
namespace PEqualNP.Outside.L_pcx_726
-- Controls (diagnostic). EXPECTED: pos1 passes; neg1..neg4 each FAIL.
-- pos1: correct closure witness for {¬x00,¬x01,¬x02} (x03 forced, column 3 negated).
theorem pos1 : leafBase (0, 7) (8, 559239) = true := by decide +kernel
-- neg1: rows 0,1 pinned to holes 3,2, then ¬x20: genuine UP conflict, not a direct
-- falsification; the depth-1 enumeration from that state must be rejected.
theorem neg1 : enum leafBase stepF ((vars54.drop 8).map iv54) 1 (0, 55) (72, 838839) = true := by
  decide +kernel
-- neg2: proposed witness does not contain the assumptions.
theorem neg2 : leafBase (0, 7) (0, 0) = true := by decide +kernel
-- neg3: witness = assumptions only; not closed (row 0 forces x03).
theorem neg3 : leafBase (0, 7) (0, 7) = true := by decide +kernel
-- neg4: two pigeons in hole 0 (x00, x10 true): collision calm check must fail.
theorem neg4 : rob0F (0, 0) (17, 0) = true := by decide +kernel
end PEqualNP.Outside.L_pcx_726

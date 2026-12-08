import PHPCatMain
open PEqualNP.Outside.L_pcx_726
open PEqualNP.ProofComplexity
-- Diagnostic only (contains #print / #check); not submission material.
#check (remaining_roots_compact : ∀ C ∈ remainingReps, RobS (insert C (PHP 5 4)) 5 ∅)
#check (learned_first_compact : RobS (insert learnedFirst (PHP 5 4)) 5 ∅)
#print axioms remaining_roots_compact
#print axioms learned_first_compact
#print axioms rob5_L1
#print axioms rob5_D6
#print axioms rob5_D7
#print axioms rob5_cat
#print axioms main_of_covered
#print axioms esc_of_covered
#print axioms escAll_sound
#print axioms denP_masks

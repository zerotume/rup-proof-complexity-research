import Final

/-!
Axiom audit for the public package (diagnostic file, not a library module).
Every listed declaration must depend only on `propext`, `Classical.choice`, `Quot.sound`;
`tools/build.py` checks each `#print axioms` report.
-/

open PEqualNP.Outside.L_pcx_726

-- generic robustness theory (theory/RobDefs, theory/RCores)
#print axioms rob_of_defaults
#print axioms rob_forced
#print axioms forced_of_direct
#print axioms rob_defaults_direct
#print axioms rob_cores
#print axioms rob_cores_root
-- generic mask layer and enumeration (tools/MaskGeneric, tools/MaskCores)
#print axioms clauseP_sound
#print axioms rob0_of_goods
#print axioms falsB_sound
#print axioms covered_cons
#print axioms covered_of_enum
#print axioms main_of_covered
#print axioms esc_of_covered
#print axioms escAll_sound
-- generic coverage verifier (tools/CovGeneric)
#print axioms sem_sub
#print axioms stepU_sound
#print axioms runTr_sound
#print axioms chk_sound
#print axioms seg_sound
#print axioms cov_root
#print axioms cov_catalog
-- PHP(5,4) instance and certificates (php54/)
#print axioms rob0F_sound
#print axioms coll_good
#print axioms rob5_cat
#print axioms ok54
#print axioms php54_rob5_base_compact
#print axioms learned_first_compact
#print axioms remaining_roots_compact
#print axioms php54_catalog_cover_compact
-- final wiring (php54/Final)
#print axioms robS_iff
#print axioms reps_split
#print axioms php54_ge8_compact
#print axioms PEqualNP.Outside.L_pcx_726

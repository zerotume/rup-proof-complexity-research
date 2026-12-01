import KernelCoverageNode3

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c416 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t416 : List (Fin 5 × Fin 4) := []

theorem n416 : Sem (PHP 5 4) (OrbitCatalog reps) t416 c416 := by
  apply sem_leaf
  exact php_safe c416 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c417 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t417 : List (Fin 5 × Fin 4) := []

theorem n417 : Sem (PHP 5 4) (OrbitCatalog reps) t417 c417 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_3120, by decide +kernel⟩
  · decide +kernel

def c418 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t418 : List (Fin 5 × Fin 4) := []

theorem n418 : Sem (PHP 5 4) (OrbitCatalog reps) t418 c418 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3120, by decide +kernel⟩
  · decide +kernel

def c419 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t419 : List (Fin 5 × Fin 4) := []

theorem n419 : Sem (PHP 5 4) (OrbitCatalog reps) t419 c419 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c420 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t420 : List (Fin 5 × Fin 4) := []

theorem n420 : Sem (PHP 5 4) (OrbitCatalog reps) t420 c420 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_3120, by decide +kernel⟩
  · decide +kernel

def c421 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t421 : List (Fin 5 × Fin 4) := []

theorem n421 : Sem (PHP 5 4) (OrbitCatalog reps) t421 c421 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c422 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t422 : List (Fin 5 × Fin 4) := []

theorem n422 : Sem (PHP 5 4) (OrbitCatalog reps) t422 c422 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_3120, by decide +kernel⟩
  · decide +kernel

def c423 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t423 : List (Fin 5 × Fin 4) := []

theorem n423 : Sem (PHP 5 4) (OrbitCatalog reps) t423 c423 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3120, by decide +kernel⟩
  · decide +kernel

def c424 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t424 : List (Fin 5 × Fin 4) := []

theorem n424 : Sem (PHP 5 4) (OrbitCatalog reps) t424 c424 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c425 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t425 : List (Fin 5 × Fin 4) := []

theorem n425 : Sem (PHP 5 4) (OrbitCatalog reps) t425 c425 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_3120, by decide +kernel⟩
  · decide +kernel

def c426 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t426 : List (Fin 5 × Fin 4) := []

theorem n426 : Sem (PHP 5 4) (OrbitCatalog reps) t426 c426 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3120, by decide +kernel⟩
  · decide +kernel

def c427 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t427 : List (Fin 5 × Fin 4) := []

theorem n427 : Sem (PHP 5 4) (OrbitCatalog reps) t427 c427 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c428 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t428 : List (Fin 5 × Fin 4) := []

theorem n428 : Sem (PHP 5 4) (OrbitCatalog reps) t428 c428 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_3120, by decide +kernel⟩
  · decide +kernel

def c429 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t429 : List (Fin 5 × Fin 4) := []

theorem n429 : Sem (PHP 5 4) (OrbitCatalog reps) t429 c429 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c430 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t430 : List (Fin 5 × Fin 4) := []

theorem n430 : Sem (PHP 5 4) (OrbitCatalog reps) t430 c430 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_3120, by decide +kernel⟩
  · decide +kernel

def c431 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t431 : List (Fin 5 × Fin 4) := []

theorem n431 : Sem (PHP 5 4) (OrbitCatalog reps) t431 c431 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3120, by decide +kernel⟩
  · decide +kernel

def c432 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t432 : List (Fin 5 × Fin 4) := []

theorem n432 : Sem (PHP 5 4) (OrbitCatalog reps) t432 c432 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c433 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t433 : List (Fin 5 × Fin 4) := []

theorem n433 : Sem (PHP 5 4) (OrbitCatalog reps) t433 c433 := by
  apply sem_leaf
  exact php_safe c433 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c434 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t434 : List (Fin 5 × Fin 4) := []

theorem n434 : Sem (PHP 5 4) (OrbitCatalog reps) t434 c434 := by
  apply sem_leaf
  exact php_safe c434 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c435 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t435 : List (Fin 5 × Fin 4) := []

theorem n435 : Sem (PHP 5 4) (OrbitCatalog reps) t435 c435 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_3102, by decide +kernel⟩
  · decide +kernel

def c436 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t436 : List (Fin 5 × Fin 4) := []

theorem n436 : Sem (PHP 5 4) (OrbitCatalog reps) t436 c436 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_3120, by decide +kernel⟩
  · decide +kernel

def c437 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t437 : List (Fin 5 × Fin 4) := []

theorem n437 : Sem (PHP 5 4) (OrbitCatalog reps) t437 c437 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_3102, by decide +kernel⟩
  · decide +kernel

def c438 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t438 : List (Fin 5 × Fin 4) := []

theorem n438 : Sem (PHP 5 4) (OrbitCatalog reps) t438 c438 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_3120, by decide +kernel⟩
  · decide +kernel

def c439 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t439 : List (Fin 5 × Fin 4) := []

theorem n439 : Sem (PHP 5 4) (OrbitCatalog reps) t439 c439 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_3102, by decide +kernel⟩
  · decide +kernel

def c440 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t440 : List (Fin 5 × Fin 4) := []

theorem n440 : Sem (PHP 5 4) (OrbitCatalog reps) t440 c440 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_3120, by decide +kernel⟩
  · decide +kernel

def c441 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t441 : List (Fin 5 × Fin 4) := []

theorem n441 : Sem (PHP 5 4) (OrbitCatalog reps) t441 c441 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_3102, by decide +kernel⟩
  · decide +kernel

def c442 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t442 : List (Fin 5 × Fin 4) := []

theorem n442 : Sem (PHP 5 4) (OrbitCatalog reps) t442 c442 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_3120, by decide +kernel⟩
  · decide +kernel

def c443 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t443 : List (Fin 5 × Fin 4) := []

theorem n443 : Sem (PHP 5 4) (OrbitCatalog reps) t443 c443 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_3102, by decide +kernel⟩
  · decide +kernel

def c444 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t444 : List (Fin 5 × Fin 4) := []

theorem n444 : Sem (PHP 5 4) (OrbitCatalog reps) t444 c444 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_3102, by decide +kernel⟩
  · decide +kernel

def c445 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t445 : List (Fin 5 × Fin 4) := []

theorem n445 : Sem (PHP 5 4) (OrbitCatalog reps) t445 c445 := by
  apply sem_leaf
  exact php_safe c445 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c446 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t446 : List (Fin 5 × Fin 4) := []

theorem n446 : Sem (PHP 5 4) (OrbitCatalog reps) t446 c446 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c447 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t447 : List (Fin 5 × Fin 4) := []

theorem n447 : Sem (PHP 5 4) (OrbitCatalog reps) t447 c447 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c448 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t448 : List (Fin 5 × Fin 4) := []

theorem n448 : Sem (PHP 5 4) (OrbitCatalog reps) t448 c448 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c449 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t449 : List (Fin 5 × Fin 4) := []

theorem n449 : Sem (PHP 5 4) (OrbitCatalog reps) t449 c449 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c450 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t450 : List (Fin 5 × Fin 4) := []

theorem n450 : Sem (PHP 5 4) (OrbitCatalog reps) t450 c450 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c451 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t451 : List (Fin 5 × Fin 4) := []

theorem n451 : Sem (PHP 5 4) (OrbitCatalog reps) t451 c451 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c452 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t452 : List (Fin 5 × Fin 4) := []

theorem n452 : Sem (PHP 5 4) (OrbitCatalog reps) t452 c452 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c453 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t453 : List (Fin 5 × Fin 4) := []

theorem n453 : Sem (PHP 5 4) (OrbitCatalog reps) t453 c453 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c454 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t454 : List (Fin 5 × Fin 4) := []

theorem n454 : Sem (PHP 5 4) (OrbitCatalog reps) t454 c454 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

def c455 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t455 : List (Fin 5 × Fin 4) := []

theorem n455 : Sem (PHP 5 4) (OrbitCatalog reps) t455 c455 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

def c456 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t456 : List (Fin 5 × Fin 4) := []

theorem n456 : Sem (PHP 5 4) (OrbitCatalog reps) t456 c456 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c457 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t457 : List (Fin 5 × Fin 4) := []

theorem n457 : Sem (PHP 5 4) (OrbitCatalog reps) t457 c457 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c458 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t458 : List (Fin 5 × Fin 4) := []

theorem n458 : Sem (PHP 5 4) (OrbitCatalog reps) t458 c458 := by
  apply sem_leaf
  exact php_safe c458 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c459 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t459 : List (Fin 5 × Fin 4) := []

theorem n459 : Sem (PHP 5 4) (OrbitCatalog reps) t459 c459 := by
  apply sem_leaf
  exact php_safe c459 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c460 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t460 : List (Fin 5 × Fin 4) := []

theorem n460 : Sem (PHP 5 4) (OrbitCatalog reps) t460 c460 := by
  apply sem_leaf
  exact php_safe c460 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c461 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t461 : List (Fin 5 × Fin 4) := []

theorem n461 : Sem (PHP 5 4) (OrbitCatalog reps) t461 c461 := by
  apply sem_leaf
  exact php_safe c461 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c462 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t462 : List (Fin 5 × Fin 4) := []

theorem n462 : Sem (PHP 5 4) (OrbitCatalog reps) t462 c462 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c462 ((4,0),true) [({((2,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c463 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t463 : List (Fin 5 × Fin 4) := []

theorem n463 : Sem (PHP 5 4) (OrbitCatalog reps) t463 c463 := by
  apply sem_leaf
  exact php_safe c463 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c464 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t464 : List (Fin 5 × Fin 4) := []

theorem n464 : Sem (PHP 5 4) (OrbitCatalog reps) t464 c464 := by
  apply sem_leaf
  exact php_safe c464 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c465 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t465 : List (Fin 5 × Fin 4) := []

theorem n465 : Sem (PHP 5 4) (OrbitCatalog reps) t465 c465 := by
  apply sem_subhit (M := {((1,0),false),((2,1),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_3021, by decide +kernel⟩
  · decide +kernel

def c466 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t466 : List (Fin 5 × Fin 4) := []

theorem n466 : Sem (PHP 5 4) (OrbitCatalog reps) t466 c466 := by
  apply sem_subhit (M := {((0,0),false),((1,1),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_3021, by decide +kernel⟩
  · decide +kernel

def c467 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t467 : List (Fin 5 × Fin 4) := []

theorem n467 : Sem (PHP 5 4) (OrbitCatalog reps) t467 c467 := by
  apply sem_leaf
  exact php_safe c467 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c468 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t468 : List (Fin 5 × Fin 4) := []

theorem n468 : Sem (PHP 5 4) (OrbitCatalog reps) t468 c468 := by
  apply sem_leaf
  exact php_safe c468 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c469 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t469 : List (Fin 5 × Fin 4) := []

theorem n469 : Sem (PHP 5 4) (OrbitCatalog reps) t469 c469 := by
  apply sem_leaf
  exact php_safe c469 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c470 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t470 : List (Fin 5 × Fin 4) := []

theorem n470 : Sem (PHP 5 4) (OrbitCatalog reps) t470 c470 := by
  apply sem_leaf
  exact php_safe c470 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c471 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t471 : List (Fin 5 × Fin 4) := []

theorem n471 : Sem (PHP 5 4) (OrbitCatalog reps) t471 c471 := by
  apply sem_leaf
  exact php_safe c471 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c472 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t472 : List (Fin 5 × Fin 4) := []

theorem n472 : Sem (PHP 5 4) (OrbitCatalog reps) t472 c472 := by
  apply sem_leaf
  exact php_safe c472 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c473 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t473 : List (Fin 5 × Fin 4) := []

theorem n473 : Sem (PHP 5 4) (OrbitCatalog reps) t473 c473 := by
  apply sem_leaf
  exact php_safe c473 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559017495050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559017495050) (by decide +kernel)

def c474 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t474 : List (Fin 5 × Fin 4) := []

theorem n474 : Sem (PHP 5 4) (OrbitCatalog reps) t474 c474 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c474 ((4,0),true) [({((2,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c475 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t475 : List (Fin 5 × Fin 4) := []

theorem n475 : Sem (PHP 5 4) (OrbitCatalog reps) t475 c475 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3021, by decide +kernel⟩
  · decide +kernel

def c476 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t476 : List (Fin 5 × Fin 4) := []

theorem n476 : Sem (PHP 5 4) (OrbitCatalog reps) t476 c476 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3021, by decide +kernel⟩
  · decide +kernel

def c477 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t477 : List (Fin 5 × Fin 4) := []

theorem n477 : Sem (PHP 5 4) (OrbitCatalog reps) t477 c477 := by
  apply sem_leaf
  exact php_safe c477 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c478 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t478 : List (Fin 5 × Fin 4) := []

theorem n478 : Sem (PHP 5 4) (OrbitCatalog reps) t478 c478 := by
  apply sem_leaf
  exact php_safe c478 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c479 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t479 : List (Fin 5 × Fin 4) := []

theorem n479 : Sem (PHP 5 4) (OrbitCatalog reps) t479 c479 := by
  apply sem_leaf
  exact php_safe c479 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c480 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t480 : List (Fin 5 × Fin 4) := []

theorem n480 : Sem (PHP 5 4) (OrbitCatalog reps) t480 c480 := by
  apply sem_leaf
  exact php_safe c480 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c481 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t481 : List (Fin 5 × Fin 4) := []

theorem n481 : Sem (PHP 5 4) (OrbitCatalog reps) t481 c481 := by
  apply sem_leaf
  exact php_safe c481 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c482 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t482 : List (Fin 5 × Fin 4) := []

theorem n482 : Sem (PHP 5 4) (OrbitCatalog reps) t482 c482 := by
  apply sem_leaf
  exact php_safe c482 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c483 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t483 : List (Fin 5 × Fin 4) := []

theorem n483 : Sem (PHP 5 4) (OrbitCatalog reps) t483 c483 := by
  apply sem_leaf
  exact php_safe c483 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c484 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t484 : List (Fin 5 × Fin 4) := []

theorem n484 : Sem (PHP 5 4) (OrbitCatalog reps) t484 c484 := by
  apply sem_subhit (M := {((1,0),false),((2,2),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_3012, by decide +kernel⟩
  · decide +kernel

def c485 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t485 : List (Fin 5 × Fin 4) := []

theorem n485 : Sem (PHP 5 4) (OrbitCatalog reps) t485 c485 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_2130, by decide +kernel⟩
  · decide +kernel

def c486 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t486 : List (Fin 5 × Fin 4) := []

theorem n486 : Sem (PHP 5 4) (OrbitCatalog reps) t486 c486 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c486 ((0,1),true) [({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c487 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t487 : List (Fin 5 × Fin 4) := []

theorem n487 : Sem (PHP 5 4) (OrbitCatalog reps) t487 c487 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_2130, by decide +kernel⟩
  · decide +kernel

def c488 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),false),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t488 : List (Fin 5 × Fin 4) := []

theorem n488 : Sem (PHP 5 4) (OrbitCatalog reps) t488 c488 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c488 ((0,1),true) [({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c489 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t489 : List (Fin 5 × Fin 4) := []

theorem n489 : Sem (PHP 5 4) (OrbitCatalog reps) t489 c489 := by
  apply sem_leaf
  exact php_safe c489 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_12034 p4_0213 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c490 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,2),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t490 : List (Fin 5 × Fin 4) := []

theorem n490 : Sem (PHP 5 4) (OrbitCatalog reps) t490 c490 := by
  apply sem_subhit (M := {((0,0),false),((1,2),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_3012, by decide +kernel⟩
  · decide +kernel

def c491 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t491 : List (Fin 5 × Fin 4) := []

theorem n491 : Sem (PHP 5 4) (OrbitCatalog reps) t491 c491 := by
  apply sem_leaf
  exact php_safe c491 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c492 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t492 : List (Fin 5 × Fin 4) := []

theorem n492 : Sem (PHP 5 4) (OrbitCatalog reps) t492 c492 := by
  apply sem_leaf
  exact php_safe c492 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c493 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t493 : List (Fin 5 × Fin 4) := []

theorem n493 : Sem (PHP 5 4) (OrbitCatalog reps) t493 c493 := by
  apply sem_leaf
  exact php_safe c493 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c494 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t494 : List (Fin 5 × Fin 4) := []

theorem n494 : Sem (PHP 5 4) (OrbitCatalog reps) t494 c494 := by
  apply sem_leaf
  exact php_safe c494 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c495 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t495 : List (Fin 5 × Fin 4) := []

theorem n495 : Sem (PHP 5 4) (OrbitCatalog reps) t495 c495 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3102, by decide +kernel⟩
  · decide +kernel

def c496 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t496 : List (Fin 5 × Fin 4) := []

theorem n496 : Sem (PHP 5 4) (OrbitCatalog reps) t496 c496 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

def c497 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t497 : List (Fin 5 × Fin 4) := []

theorem n497 : Sem (PHP 5 4) (OrbitCatalog reps) t497 c497 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c498 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t498 : List (Fin 5 × Fin 4) := []

theorem n498 : Sem (PHP 5 4) (OrbitCatalog reps) t498 c498 := by
  apply sem_leaf
  exact php_safe c498 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019461130 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019461130) (by decide +kernel)

def c499 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t499 : List (Fin 5 × Fin 4) := []

theorem n499 : Sem (PHP 5 4) (OrbitCatalog reps) t499 c499 := by
  apply sem_leaf
  exact php_safe c499 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019461130 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019461130) (by decide +kernel)

def c500 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t500 : List (Fin 5 × Fin 4) := []

theorem n500 : Sem (PHP 5 4) (OrbitCatalog reps) t500 c500 := by
  apply sem_leaf
  exact php_safe c500 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019461130 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019461130) (by decide +kernel)

def c501 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t501 : List (Fin 5 × Fin 4) := []

theorem n501 : Sem (PHP 5 4) (OrbitCatalog reps) t501 c501 := by
  apply sem_leaf
  exact php_safe c501 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019461130 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019461130) (by decide +kernel)

def c502 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t502 : List (Fin 5 × Fin 4) := []

theorem n502 : Sem (PHP 5 4) (OrbitCatalog reps) t502 c502 := by
  apply sem_leaf
  exact php_safe c502 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019461130 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019461130) (by decide +kernel)

def c503 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t503 : List (Fin 5 × Fin 4) := []

theorem n503 : Sem (PHP 5 4) (OrbitCatalog reps) t503 c503 := by
  apply sem_leaf
  exact php_safe c503 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019461130 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019461130) (by decide +kernel)

def c504 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t504 : List (Fin 5 × Fin 4) := []

theorem n504 : Sem (PHP 5 4) (OrbitCatalog reps) t504 c504 := by
  apply sem_leaf
  exact php_safe c504 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019461130 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019461130) (by decide +kernel)

def c505 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t505 : List (Fin 5 × Fin 4) := []

theorem n505 : Sem (PHP 5 4) (OrbitCatalog reps) t505 c505 := by
  apply sem_leaf
  exact php_safe c505 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019461130 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019461130) (by decide +kernel)

def c506 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t506 : List (Fin 5 × Fin 4) := []

theorem n506 : Sem (PHP 5 4) (OrbitCatalog reps) t506 c506 := by
  apply sem_leaf
  exact php_safe c506 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019461130 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019461130) (by decide +kernel)

def c507 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t507 : List (Fin 5 × Fin 4) := []

theorem n507 : Sem (PHP 5 4) (OrbitCatalog reps) t507 c507 := by
  apply sem_leaf
  exact php_safe c507 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019461130 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019461130) (by decide +kernel)

def c508 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t508 : List (Fin 5 × Fin 4) := []

theorem n508 : Sem (PHP 5 4) (OrbitCatalog reps) t508 c508 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c508 ((2,1),true) [({((1,1),false),((2,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c509 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t509 : List (Fin 5 × Fin 4) := []

theorem n509 : Sem (PHP 5 4) (OrbitCatalog reps) t509 c509 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_2130, by decide +kernel⟩
  · decide +kernel

def c510 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t510 : List (Fin 5 × Fin 4) := []

theorem n510 : Sem (PHP 5 4) (OrbitCatalog reps) t510 c510 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c510 ((2,1),true) [({((1,1),false),((2,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c511 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t511 : List (Fin 5 × Fin 4) := []

theorem n511 : Sem (PHP 5 4) (OrbitCatalog reps) t511 c511 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_2130, by decide +kernel⟩
  · decide +kernel

def c512 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t512 : List (Fin 5 × Fin 4) := []

theorem n512 : Sem (PHP 5 4) (OrbitCatalog reps) t512 c512 := by
  apply sem_leaf
  exact php_safe c512 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019467274 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019467274) (by decide +kernel)

def c513 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t513 : List (Fin 5 × Fin 4) := []

theorem n513 : Sem (PHP 5 4) (OrbitCatalog reps) t513 c513 := by
  apply sem_leaf
  exact php_safe c513 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019467274 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019467274) (by decide +kernel)

def c514 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t514 : List (Fin 5 × Fin 4) := []

theorem n514 : Sem (PHP 5 4) (OrbitCatalog reps) t514 c514 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c514 ((1,2),true) [({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((1,2),false),((4,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c515 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t515 : List (Fin 5 × Fin 4) := []

theorem n515 : Sem (PHP 5 4) (OrbitCatalog reps) t515 c515 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c515 ((1,2),true) [({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((1,2),false),((4,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c516 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t516 : List (Fin 5 × Fin 4) := []

theorem n516 : Sem (PHP 5 4) (OrbitCatalog reps) t516 c516 := by
  apply sem_leaf
  exact php_safe c516 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019467274 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019467274) (by decide +kernel)

def c517 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t517 : List (Fin 5 × Fin 4) := []

theorem n517 : Sem (PHP 5 4) (OrbitCatalog reps) t517 c517 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3102, by decide +kernel⟩
  · decide +kernel

def c518 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t518 : List (Fin 5 × Fin 4) := []

theorem n518 : Sem (PHP 5 4) (OrbitCatalog reps) t518 c518 := by
  apply sem_leaf
  exact php_safe c518 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019468810 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019468810) (by decide +kernel)

def c519 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t519 : List (Fin 5 × Fin 4) := []

theorem n519 : Sem (PHP 5 4) (OrbitCatalog reps) t519 c519 := by
  apply sem_leaf
  exact php_safe c519 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019468810 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019468810) (by decide +kernel)

def c520 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t520 : List (Fin 5 × Fin 4) := []

theorem n520 : Sem (PHP 5 4) (OrbitCatalog reps) t520 c520 := by
  apply sem_leaf
  exact php_safe c520 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019468810 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019468810) (by decide +kernel)

def c521 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t521 : List (Fin 5 × Fin 4) := []

theorem n521 : Sem (PHP 5 4) (OrbitCatalog reps) t521 c521 := by
  apply sem_leaf
  exact php_safe c521 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019468810 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019468810) (by decide +kernel)

def c522 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t522 : List (Fin 5 × Fin 4) := []

theorem n522 : Sem (PHP 5 4) (OrbitCatalog reps) t522 c522 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c522 ((1,1),true) [({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c523 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t523 : List (Fin 5 × Fin 4) := []

theorem n523 : Sem (PHP 5 4) (OrbitCatalog reps) t523 c523 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c523 ((1,1),true) [({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c524 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t524 : List (Fin 5 × Fin 4) := []

theorem n524 : Sem (PHP 5 4) (OrbitCatalog reps) t524 c524 := by
  apply sem_leaf
  exact php_safe c524 {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019468840 {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019468840) (by decide +kernel)

def c525 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t525 : List (Fin 5 × Fin 4) := []

theorem n525 : Sem (PHP 5 4) (OrbitCatalog reps) t525 c525 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c525 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c526 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t526 : List (Fin 5 × Fin 4) := []

theorem n526 : Sem (PHP 5 4) (OrbitCatalog reps) t526 c526 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c526 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c527 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t527 : List (Fin 5 × Fin 4) := []

theorem n527 : Sem (PHP 5 4) (OrbitCatalog reps) t527 c527 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c527 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c528 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t528 : List (Fin 5 × Fin 4) := []

theorem n528 : Sem (PHP 5 4) (OrbitCatalog reps) t528 c528 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c528 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c529 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t529 : List (Fin 5 × Fin 4) := []

theorem n529 : Sem (PHP 5 4) (OrbitCatalog reps) t529 c529 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c529 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c530 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t530 : List (Fin 5 × Fin 4) := []

theorem n530 : Sem (PHP 5 4) (OrbitCatalog reps) t530 c530 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c530 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c531 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t531 : List (Fin 5 × Fin 4) := []

theorem n531 : Sem (PHP 5 4) (OrbitCatalog reps) t531 c531 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c531 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c532 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t532 : List (Fin 5 × Fin 4) := []

theorem n532 : Sem (PHP 5 4) (OrbitCatalog reps) t532 c532 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c532 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c533 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t533 : List (Fin 5 × Fin 4) := []

theorem n533 : Sem (PHP 5 4) (OrbitCatalog reps) t533 c533 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c533 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c534 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t534 : List (Fin 5 × Fin 4) := []

theorem n534 : Sem (PHP 5 4) (OrbitCatalog reps) t534 c534 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c534 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c535 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t535 : List (Fin 5 × Fin 4) := []

theorem n535 : Sem (PHP 5 4) (OrbitCatalog reps) t535 c535 := by
  apply sem_subhit (M := {((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01423, p4_3210, by decide +kernel⟩
  · decide +kernel

def c536 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t536 : List (Fin 5 × Fin 4) := []

theorem n536 : Sem (PHP 5 4) (OrbitCatalog reps) t536 c536 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04123, p4_3210, by decide +kernel⟩
  · decide +kernel

def c537 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t537 : List (Fin 5 × Fin 4) := []

theorem n537 : Sem (PHP 5 4) (OrbitCatalog reps) t537 c537 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_3210, by decide +kernel⟩
  · decide +kernel

def c538 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t538 : List (Fin 5 × Fin 4) := []

theorem n538 : Sem (PHP 5 4) (OrbitCatalog reps) t538 c538 := by
  apply sem_subhit (M := {((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04123, p4_3201, by decide +kernel⟩
  · decide +kernel

def c539 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t539 : List (Fin 5 × Fin 4) := []

theorem n539 : Sem (PHP 5 4) (OrbitCatalog reps) t539 c539 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_3210, by decide +kernel⟩
  · decide +kernel

def c540 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t540 : List (Fin 5 × Fin 4) := []

theorem n540 : Sem (PHP 5 4) (OrbitCatalog reps) t540 c540 := by
  apply sem_subhit (M := {((0,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_3201, by decide +kernel⟩
  · decide +kernel

def c541 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t541 : List (Fin 5 × Fin 4) := []

theorem n541 : Sem (PHP 5 4) (OrbitCatalog reps) t541 c541 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04213, p4_3210, by decide +kernel⟩
  · decide +kernel

def c542 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t542 : List (Fin 5 × Fin 4) := []

theorem n542 : Sem (PHP 5 4) (OrbitCatalog reps) t542 c542 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_3210, by decide +kernel⟩
  · decide +kernel

def c543 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t543 : List (Fin 5 × Fin 4) := []

theorem n543 : Sem (PHP 5 4) (OrbitCatalog reps) t543 c543 := by
  apply sem_subhit (M := {((0,1),true),((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_3201, by decide +kernel⟩
  · decide +kernel

#print axioms n543

end RUPResearch.KernelCoverage

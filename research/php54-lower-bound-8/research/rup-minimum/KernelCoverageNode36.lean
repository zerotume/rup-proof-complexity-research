import KernelCoverageNode35

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c4512 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),false)}

def t4512 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4512 : Sem (PHP 5 4) (OrbitCatalog reps) t4512 c4512 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4512 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4513 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,3),false)}

def t4513 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4513 : Sem (PHP 5 4) (OrbitCatalog reps) t4513 c4513 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4513 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4514 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,3),false)}

def t4514 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4514 : Sem (PHP 5 4) (OrbitCatalog reps) t4514 c4514 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c4514 ((0,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c4515 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,3),false)}

def t4515 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4515 : Sem (PHP 5 4) (OrbitCatalog reps) t4515 c4515 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4515 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4516 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,3),true),((3,3),false)}

def t4516 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4516 : Sem (PHP 5 4) (OrbitCatalog reps) t4516 c4516 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4516 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4517 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,3),true),((3,3),false)}

def t4517 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4517 : Sem (PHP 5 4) (OrbitCatalog reps) t4517 c4517 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4517 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4518 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,3),true),((3,3),false)}

def t4518 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4518 : Sem (PHP 5 4) (OrbitCatalog reps) t4518 c4518 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04231, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4519 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,3),true),((3,3),false)}

def t4519 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4519 : Sem (PHP 5 4) (OrbitCatalog reps) t4519 c4519 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4519 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4520 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,3),false)}

def t4520 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4520 : Sem (PHP 5 4) (OrbitCatalog reps) t4520 c4520 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4520 ((2,0),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4521 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,3),false)}

def t4521 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4521 : Sem (PHP 5 4) (OrbitCatalog reps) t4521 c4521 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4522 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,3),false)}

def t4522 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4522 : Sem (PHP 5 4) (OrbitCatalog reps) t4522 c4522 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4522 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4523 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,3),true),((3,3),false)}

def t4523 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4523 : Sem (PHP 5 4) (OrbitCatalog reps) t4523 c4523 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4523 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4524 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,0),true),((2,3),true),((3,3),false)}

def t4524 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4524 : Sem (PHP 5 4) (OrbitCatalog reps) t4524 c4524 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4524 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4525 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,3),false)}

def t4525 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4525 : Sem (PHP 5 4) (OrbitCatalog reps) t4525 c4525 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4525 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,0),true)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4526 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),true),((2,3),true),((3,3),false)}

def t4526 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4526 : Sem (PHP 5 4) (OrbitCatalog reps) t4526 c4526 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c4526 ((0,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c4527 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,3),false)}

def t4527 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4527 : Sem (PHP 5 4) (OrbitCatalog reps) t4527 c4527 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4527 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4528 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,3),false)}

def t4528 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4528 : Sem (PHP 5 4) (OrbitCatalog reps) t4528 c4528 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4528 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4529 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,3),false)}

def t4529 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4529 : Sem (PHP 5 4) (OrbitCatalog reps) t4529 c4529 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c4529 ((0,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c4530 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,3),false)}

def t4530 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4530 : Sem (PHP 5 4) (OrbitCatalog reps) t4530 c4530 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c4530 ((0,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c4531 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),false)}

def t4531 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4531 : Sem (PHP 5 4) (OrbitCatalog reps) t4531 c4531 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4531 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4532 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),false)}

def t4532 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4532 : Sem (PHP 5 4) (OrbitCatalog reps) t4532 c4532 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4532 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4533 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),false)}

def t4533 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4533 : Sem (PHP 5 4) (OrbitCatalog reps) t4533 c4533 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_2310, by decide +kernel⟩
  · decide +kernel

def c4534 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),false)}

def t4534 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4534 : Sem (PHP 5 4) (OrbitCatalog reps) t4534 c4534 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4534 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4535 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),false)}

def t4535 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4535 : Sem (PHP 5 4) (OrbitCatalog reps) t4535 c4535 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_1320, by decide +kernel⟩
  · decide +kernel

def c4536 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),false)}

def t4536 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4536 : Sem (PHP 5 4) (OrbitCatalog reps) t4536 c4536 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c4536 ((0,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c4537 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),false)}

def t4537 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4537 : Sem (PHP 5 4) (OrbitCatalog reps) t4537 c4537 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c4537 ((0,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c4538 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),true),((2,1),true),((2,3),true),((3,3),false)}

def t4538 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4538 : Sem (PHP 5 4) (OrbitCatalog reps) t4538 c4538 := by
  apply sem_subhit (M := {((1,0),false),((2,1),true),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04231, p4_2031, by decide +kernel⟩
  · decide +kernel

def c4539 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,3),true),((3,3),false)}

def t4539 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4539 : Sem (PHP 5 4) (OrbitCatalog reps) t4539 c4539 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4539 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4540 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,1),true),((2,3),true),((3,3),false)}

def t4540 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4540 : Sem (PHP 5 4) (OrbitCatalog reps) t4540 c4540 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4540 ((1,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,2),true)),({((1,3),false),((3,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4541 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true),((3,3),false)}

def t4541 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4541 : Sem (PHP 5 4) (OrbitCatalog reps) t4541 c4541 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_2310, by decide +kernel⟩
  · decide +kernel

def c4542 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true),((3,3),false)}

def t4542 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4542 : Sem (PHP 5 4) (OrbitCatalog reps) t4542 c4542 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c4542 ((0,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c4543 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true),((3,3),false)}

def t4543 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4543 : Sem (PHP 5 4) (OrbitCatalog reps) t4543 c4543 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,1),true),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_2310, by decide +kernel⟩
  · decide +kernel

def c4544 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,1),true),((1,3),true),((2,2),true),((2,3),true),((3,3),false)}

def t4544 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4544 : Sem (PHP 5 4) (OrbitCatalog reps) t4544 c4544 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c4544 ((0,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c4545 : Clause (Fin 5 × Fin 4) := {((2,3),false),((3,3),false)}

def t4545 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4545 : Sem (PHP 5 4) (OrbitCatalog reps) t4545 c4545 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4546 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),false),((3,3),false)}

def t4546 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4546 : Sem (PHP 5 4) (OrbitCatalog reps) t4546 c4546 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4547 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),false),((3,3),false)}

def t4547 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4547 : Sem (PHP 5 4) (OrbitCatalog reps) t4547 c4547 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4548 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,3),false),((3,3),false)}

def t4548 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4548 : Sem (PHP 5 4) (OrbitCatalog reps) t4548 c4548 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4549 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),false),((3,3),false)}

def t4549 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4549 : Sem (PHP 5 4) (OrbitCatalog reps) t4549 c4549 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4550 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),false),((3,3),false)}

def t4550 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4550 : Sem (PHP 5 4) (OrbitCatalog reps) t4550 c4550 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4551 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,3),false),((3,3),false)}

def t4551 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4551 : Sem (PHP 5 4) (OrbitCatalog reps) t4551 c4551 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4552 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,3),false),((3,3),false)}

def t4552 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4552 : Sem (PHP 5 4) (OrbitCatalog reps) t4552 c4552 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4553 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,3),false),((3,3),false)}

def t4553 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4553 : Sem (PHP 5 4) (OrbitCatalog reps) t4553 c4553 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4554 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,3),false),((3,3),false)}

def t4554 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4554 : Sem (PHP 5 4) (OrbitCatalog reps) t4554 c4554 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4555 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,3),false),((3,3),false)}

def t4555 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4555 : Sem (PHP 5 4) (OrbitCatalog reps) t4555 c4555 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4556 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,3),false),((3,3),false)}

def t4556 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4556 : Sem (PHP 5 4) (OrbitCatalog reps) t4556 c4556 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4557 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,0),true),((2,3),false),((3,3),false)}

def t4557 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4557 : Sem (PHP 5 4) (OrbitCatalog reps) t4557 c4557 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4558 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,3),false),((3,3),false)}

def t4558 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4558 : Sem (PHP 5 4) (OrbitCatalog reps) t4558 c4558 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4559 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,0),true),((2,3),false),((3,3),false)}

def t4559 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4559 : Sem (PHP 5 4) (OrbitCatalog reps) t4559 c4559 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4560 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),false),((3,3),false)}

def t4560 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4560 : Sem (PHP 5 4) (OrbitCatalog reps) t4560 c4560 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4561 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,3),false),((3,3),false)}

def t4561 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4561 : Sem (PHP 5 4) (OrbitCatalog reps) t4561 c4561 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4562 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((2,3),false),((3,3),false)}

def t4562 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4562 : Sem (PHP 5 4) (OrbitCatalog reps) t4562 c4562 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4563 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((2,3),false),((3,3),false)}

def t4563 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4563 : Sem (PHP 5 4) (OrbitCatalog reps) t4563 c4563 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4564 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((2,3),false),((3,3),false)}

def t4564 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4564 : Sem (PHP 5 4) (OrbitCatalog reps) t4564 c4564 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4565 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,3),false),((3,3),false)}

def t4565 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4565 : Sem (PHP 5 4) (OrbitCatalog reps) t4565 c4565 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4566 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,1),true),((2,3),false),((3,3),false)}

def t4566 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4566 : Sem (PHP 5 4) (OrbitCatalog reps) t4566 c4566 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4567 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,1),true),((2,3),false),((3,3),false)}

def t4567 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4567 : Sem (PHP 5 4) (OrbitCatalog reps) t4567 c4567 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4568 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,1),true),((2,3),false),((3,3),false)}

def t4568 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4568 : Sem (PHP 5 4) (OrbitCatalog reps) t4568 c4568 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4569 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,3),false),((3,3),false)}

def t4569 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4569 : Sem (PHP 5 4) (OrbitCatalog reps) t4569 c4569 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4570 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,2),true),((2,3),false),((3,3),false)}

def t4570 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4570 : Sem (PHP 5 4) (OrbitCatalog reps) t4570 c4570 := by
  apply sem_subhit (M := {((2,3),false),((3,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4571 : Clause (Fin 5 × Fin 4) := ∅

def t4571 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4571 : Sem (PHP 5 4) (OrbitCatalog reps) t4571 c4571 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4382)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4508)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4419)

def c4572 : Clause (Fin 5 × Fin 4) := {((2,0),true)}

def t4572 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4572 : Sem (PHP 5 4) (OrbitCatalog reps) t4572 c4572 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4383)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4509)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4420)

def c4573 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true)}

def t4573 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4573 : Sem (PHP 5 4) (OrbitCatalog reps) t4573 c4573 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n4386)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4512)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4423)

def c4574 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true)}

def t4574 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4574 : Sem (PHP 5 4) (OrbitCatalog reps) t4574 c4574 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n4388)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4514)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4425)

def c4575 : Clause (Fin 5 × Fin 4) := {((2,0),false)}

def t4575 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4575 : Sem (PHP 5 4) (OrbitCatalog reps) t4575 c4575 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4456)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4545)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4461)

def c4576 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true)}

def t4576 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4576 : Sem (PHP 5 4) (OrbitCatalog reps) t4576 c4576 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4384)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4510)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4421)

def c4577 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true)}

def t4577 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4577 : Sem (PHP 5 4) (OrbitCatalog reps) t4577 c4577 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n4387)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4513)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4424)

def c4578 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,1),true)}

def t4578 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4578 : Sem (PHP 5 4) (OrbitCatalog reps) t4578 c4578 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4457)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4546)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4462)

def c4579 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true),((2,1),true)}

def t4579 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4579 : Sem (PHP 5 4) (OrbitCatalog reps) t4579 c4579 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4458)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4547)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4463)

def c4580 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true)}

def t4580 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4580 : Sem (PHP 5 4) (OrbitCatalog reps) t4580 c4580 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4389)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4515)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4426)

def c4581 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true)}

def t4581 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4581 : Sem (PHP 5 4) (OrbitCatalog reps) t4581 c4581 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n4396)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4522)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4433)

def c4582 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true)}

def t4582 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4582 : Sem (PHP 5 4) (OrbitCatalog reps) t4582 c4582 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n4400)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4526)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4437)

def c4583 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true)}

def t4583 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4583 : Sem (PHP 5 4) (OrbitCatalog reps) t4583 c4583 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_3012 (by decide +kernel) (by decide +kernel) n4397)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n4523)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n4434)

def c4584 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true)}

def t4584 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4584 : Sem (PHP 5 4) (OrbitCatalog reps) t4584 c4584 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n4401)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4527)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4438)

def c4585 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true)}

def t4585 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4585 : Sem (PHP 5 4) (OrbitCatalog reps) t4585 c4585 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n4403)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4529)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4440)

def c4586 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true)}

def t4586 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4586 : Sem (PHP 5 4) (OrbitCatalog reps) t4586 c4586 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n4404)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4530)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4441)

def c4587 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true)}

def t4587 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4587 : Sem (PHP 5 4) (OrbitCatalog reps) t4587 c4587 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4466)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4550)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4476)

def c4588 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true)}

def t4588 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4588 : Sem (PHP 5 4) (OrbitCatalog reps) t4588 c4588 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4467)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4551)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4477)

def c4589 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true)}

def t4589 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4589 : Sem (PHP 5 4) (OrbitCatalog reps) t4589 c4589 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4468)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4552)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4478)

def c4590 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,1),false)}

def t4590 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4590 : Sem (PHP 5 4) (OrbitCatalog reps) t4590 c4590 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4459)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4548)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4464)

def c4591 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false)}

def t4591 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4591 : Sem (PHP 5 4) (OrbitCatalog reps) t4591 c4591 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4486)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4560)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4487)

def c4592 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true)}

def t4592 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4592 : Sem (PHP 5 4) (OrbitCatalog reps) t4592 c4592 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4385)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4511)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4422)

def c4593 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true),((2,2),true)}

def t4593 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4593 : Sem (PHP 5 4) (OrbitCatalog reps) t4593 c4593 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4460)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4549)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4465)

def c4594 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true)}

def t4594 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4594 : Sem (PHP 5 4) (OrbitCatalog reps) t4594 c4594 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4390)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4516)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4427)

def c4595 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,2),true)}

def t4595 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4595 : Sem (PHP 5 4) (OrbitCatalog reps) t4595 c4595 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n4398)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4524)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4435)

def c4596 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true)}

def t4596 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4596 : Sem (PHP 5 4) (OrbitCatalog reps) t4596 c4596 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n4402)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4528)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4439)

def c4597 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,2),true)}

def t4597 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4597 : Sem (PHP 5 4) (OrbitCatalog reps) t4597 c4597 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4469)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4553)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4479)

def c4598 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((2,2),true)}

def t4598 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4598 : Sem (PHP 5 4) (OrbitCatalog reps) t4598 c4598 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4470)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4554)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4480)

def c4599 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),false),((2,2),true)}

def t4599 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4599 : Sem (PHP 5 4) (OrbitCatalog reps) t4599 c4599 := by
  apply sem_subhit (M := {((0,0),false),((1,1),false),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4600 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((2,2),true)}

def t4600 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4600 : Sem (PHP 5 4) (OrbitCatalog reps) t4600 c4600 := by
  apply sem_subhit (M := {((1,0),false),((1,1),false),((2,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4601 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true)}

def t4601 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4601 : Sem (PHP 5 4) (OrbitCatalog reps) t4601 c4601 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4391)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4517)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4428)

def c4602 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,2),true),((2,2),true)}

def t4602 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4602 : Sem (PHP 5 4) (OrbitCatalog reps) t4602 c4602 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4471)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4555)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4481)

def c4603 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((1,2),true),((2,2),true)}

def t4603 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4603 : Sem (PHP 5 4) (OrbitCatalog reps) t4603 c4603 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4604 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true)}

def t4604 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4604 : Sem (PHP 5 4) (OrbitCatalog reps) t4604 c4604 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n4405)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4531)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4442)

def c4605 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true)}

def t4605 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4605 : Sem (PHP 5 4) (OrbitCatalog reps) t4605 c4605 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n4410)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4536)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4447)

def c4606 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true)}

def t4606 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4606 : Sem (PHP 5 4) (OrbitCatalog reps) t4606 c4606 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n4406)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4532)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4443)

def c4607 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true)}

def t4607 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4607 : Sem (PHP 5 4) (OrbitCatalog reps) t4607 c4607 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n4411)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4537)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4448)

def c4608 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,2),true)}

def t4608 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4608 : Sem (PHP 5 4) (OrbitCatalog reps) t4608 c4608 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3102 (by decide +kernel) (by decide +kernel) n4392)
  · exact (sem_grid_rename reps p5_01234 p4_3102 (by decide +kernel) (by decide +kernel) n4518)
  · exact (sem_grid_rename reps p5_01234 p4_3102 (by decide +kernel) (by decide +kernel) n4429)

def c4609 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)}

def t4609 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4609 : Sem (PHP 5 4) (OrbitCatalog reps) t4609 c4609 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4610 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,0),true),((2,2),true)}

def t4610 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4610 : Sem (PHP 5 4) (OrbitCatalog reps) t4610 c4610 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n4412)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4538)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4449)

def c4611 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true)}

def t4611 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4611 : Sem (PHP 5 4) (OrbitCatalog reps) t4611 c4611 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4612 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,0),true),((2,2),true)}

def t4612 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4612 : Sem (PHP 5 4) (OrbitCatalog reps) t4612 c4612 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

def c4613 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true)}

def t4613 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4613 : Sem (PHP 5 4) (OrbitCatalog reps) t4613 c4613 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4614 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true)}

def t4614 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4614 : Sem (PHP 5 4) (OrbitCatalog reps) t4614 c4614 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4615 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),false),((2,2),true)}

def t4615 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4615 : Sem (PHP 5 4) (OrbitCatalog reps) t4615 c4615 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3102 (by decide +kernel) (by decide +kernel) n4472)
  · exact (sem_grid_rename reps p5_01234 p4_3102 (by decide +kernel) (by decide +kernel) n4556)
  · exact (sem_grid_rename reps p5_01324 p4_3102 (by decide +kernel) (by decide +kernel) n4482)

def c4616 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,0),false),((2,2),true)}

def t4616 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4616 : Sem (PHP 5 4) (OrbitCatalog reps) t4616 c4616 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34102, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4617 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true)}

def t4617 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4617 : Sem (PHP 5 4) (OrbitCatalog reps) t4617 c4617 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n4407)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4533)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4444)

def c4618 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,2),true)}

def t4618 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4618 : Sem (PHP 5 4) (OrbitCatalog reps) t4618 c4618 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4413)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4539)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4450)

def c4619 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((2,2),true)}

def t4619 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4619 : Sem (PHP 5 4) (OrbitCatalog reps) t4619 c4619 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n4414)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4540)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4451)

def c4620 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)}

def t4620 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4620 : Sem (PHP 5 4) (OrbitCatalog reps) t4620 c4620 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n4416)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4542)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4453)

def c4621 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)}

def t4621 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4621 : Sem (PHP 5 4) (OrbitCatalog reps) t4621 c4621 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_3012 (by decide +kernel) (by decide +kernel) n4415)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n4541)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n4452)

def c4622 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)}

def t4622 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4622 : Sem (PHP 5 4) (OrbitCatalog reps) t4622 c4622 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n4417)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4543)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4454)

def c4623 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)}

def t4623 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4623 : Sem (PHP 5 4) (OrbitCatalog reps) t4623 c4623 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3210, by decide +kernel⟩
  · decide +kernel

def c4624 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)}

def t4624 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4624 : Sem (PHP 5 4) (OrbitCatalog reps) t4624 c4624 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c4625 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,2),true)}

def t4625 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4625 : Sem (PHP 5 4) (OrbitCatalog reps) t4625 c4625 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4488)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4561)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4496)

def c4626 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true),((2,2),true)}

def t4626 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4626 : Sem (PHP 5 4) (OrbitCatalog reps) t4626 c4626 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4489)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4562)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4497)

def c4627 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true),((2,2),true)}

def t4627 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4627 : Sem (PHP 5 4) (OrbitCatalog reps) t4627 c4627 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4490)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4563)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4498)

def c4628 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true)}

def t4628 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4628 : Sem (PHP 5 4) (OrbitCatalog reps) t4628 c4628 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4491)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4564)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4499)

def c4629 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true)}

def t4629 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4629 : Sem (PHP 5 4) (OrbitCatalog reps) t4629 c4629 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4492)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4565)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4500)

def c4630 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true)}

def t4630 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4630 : Sem (PHP 5 4) (OrbitCatalog reps) t4630 c4630 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c4631 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true)}

def t4631 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4631 : Sem (PHP 5 4) (OrbitCatalog reps) t4631 c4631 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c4632 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,2),true),((2,1),false),((2,2),true)}

def t4632 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4632 : Sem (PHP 5 4) (OrbitCatalog reps) t4632 c4632 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3102 (by decide +kernel) (by decide +kernel) n4473)
  · exact (sem_grid_rename reps p5_02134 p4_3102 (by decide +kernel) (by decide +kernel) n4557)
  · exact (sem_grid_rename reps p5_03124 p4_3102 (by decide +kernel) (by decide +kernel) n4483)

def c4633 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,2),true),((2,1),false),((2,2),true)}

def t4633 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4633 : Sem (PHP 5 4) (OrbitCatalog reps) t4633 c4633 := by
  apply sem_subhit (M := {((0,2),true),((1,0),false),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34021, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4634 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((2,2),true)}

def t4634 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4634 : Sem (PHP 5 4) (OrbitCatalog reps) t4634 c4634 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4504)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4569)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4505)

def c4635 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),false),((2,1),false),((2,2),true)}

def t4635 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4635 : Sem (PHP 5 4) (OrbitCatalog reps) t4635 c4635 := by
  apply sem_subhit (M := {((1,2),true),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03412, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4636 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),false),((2,1),false),((2,2),true)}

def t4636 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4636 : Sem (PHP 5 4) (OrbitCatalog reps) t4636 c4636 := by
  apply sem_subhit (M := {((0,2),true),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_13402, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4637 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),false),((2,2),false)}

def t4637 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4637 : Sem (PHP 5 4) (OrbitCatalog reps) t4637 c4637 := by
  apply sem_subhit (M := {((0,0),false),((1,1),false),((2,2),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4638 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((2,2),false)}

def t4638 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4638 : Sem (PHP 5 4) (OrbitCatalog reps) t4638 c4638 := by
  apply sem_subhit (M := {((1,0),false),((1,1),false),((2,2),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4639 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((2,2),false)}

def t4639 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4639 : Sem (PHP 5 4) (OrbitCatalog reps) t4639 c4639 := by
  apply sem_subhit (M := {((2,0),false),((2,1),false),((2,2),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_01342, p4_3012, by decide +kernel⟩
  · decide +kernel

#print axioms n4639

end RUPResearch.KernelCoverage

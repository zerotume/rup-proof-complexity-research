import KernelCoverageNode27

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c3488 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3488 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3488 : Sem (PHP 5 4) (OrbitCatalog reps) t3488 c3488 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3102, by decide +kernel⟩
  · decide +kernel

def c3489 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3489 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3489 : Sem (PHP 5 4) (OrbitCatalog reps) t3489 c3489 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3490 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3490 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3490 : Sem (PHP 5 4) (OrbitCatalog reps) t3490 c3490 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c3490 ((1,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c3491 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3491 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3491 : Sem (PHP 5 4) (OrbitCatalog reps) t3491 c3491 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3492 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3492 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3492 : Sem (PHP 5 4) (OrbitCatalog reps) t3492 c3492 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3102, by decide +kernel⟩
  · decide +kernel

def c3493 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3493 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3493 : Sem (PHP 5 4) (OrbitCatalog reps) t3493 c3493 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3493 ((0,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c3494 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3494 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3494 : Sem (PHP 5 4) (OrbitCatalog reps) t3494 c3494 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c3494 ((2,2),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c3495 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3495 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3495 : Sem (PHP 5 4) (OrbitCatalog reps) t3495 c3495 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3496 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3496 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3496 : Sem (PHP 5 4) (OrbitCatalog reps) t3496 c3496 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3497 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3497 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3497 : Sem (PHP 5 4) (OrbitCatalog reps) t3497 c3497 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c3497 ((1,2),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((0,2),false),((3,2),false)},((0,2),false)),({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c3498 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3498 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3498 : Sem (PHP 5 4) (OrbitCatalog reps) t3498 c3498 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3499 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3499 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3499 : Sem (PHP 5 4) (OrbitCatalog reps) t3499 c3499 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3499 ((0,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c3500 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3500 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3500 : Sem (PHP 5 4) (OrbitCatalog reps) t3500 c3500 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c3500 ((0,2),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c3501 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3501 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3501 : Sem (PHP 5 4) (OrbitCatalog reps) t3501 c3501 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3502 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3502 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3502 : Sem (PHP 5 4) (OrbitCatalog reps) t3502 c3502 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3503 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3503 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3503 : Sem (PHP 5 4) (OrbitCatalog reps) t3503 c3503 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3504 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3504 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3504 : Sem (PHP 5 4) (OrbitCatalog reps) t3504 c3504 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3505 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3505 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3505 : Sem (PHP 5 4) (OrbitCatalog reps) t3505 c3505 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3102, by decide +kernel⟩
  · decide +kernel

def c3506 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3506 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3506 : Sem (PHP 5 4) (OrbitCatalog reps) t3506 c3506 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3507 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3507 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3507 : Sem (PHP 5 4) (OrbitCatalog reps) t3507 c3507 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c3507 ((1,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c3508 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3508 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3508 : Sem (PHP 5 4) (OrbitCatalog reps) t3508 c3508 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3509 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3509 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3509 : Sem (PHP 5 4) (OrbitCatalog reps) t3509 c3509 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3102, by decide +kernel⟩
  · decide +kernel

def c3510 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3510 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3510 : Sem (PHP 5 4) (OrbitCatalog reps) t3510 c3510 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3510 ((0,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c3511 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),false),((3,0),true),((3,3),true)}

def t3511 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3511 : Sem (PHP 5 4) (OrbitCatalog reps) t3511 c3511 := by
  apply sem_subhit (M := {((1,1),false),((2,2),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3512 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,2),false),((3,0),true),((3,3),true)}

def t3512 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3512 : Sem (PHP 5 4) (OrbitCatalog reps) t3512 c3512 := by
  apply sem_subhit (M := {((1,1),false),((2,2),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3513 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),false),((3,0),true),((3,3),true)}

def t3513 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3513 : Sem (PHP 5 4) (OrbitCatalog reps) t3513 c3513 := by
  apply sem_subhit (M := {((2,1),false),((2,2),false),((3,0),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3514 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((2,2),false),((3,0),true),((3,3),true)}

def t3514 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3514 : Sem (PHP 5 4) (OrbitCatalog reps) t3514 c3514 := by
  apply sem_subhit (M := {((2,1),false),((2,2),false),((3,0),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3515 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3515 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3515 : Sem (PHP 5 4) (OrbitCatalog reps) t3515 c3515 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3515 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3516 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3516 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3516 : Sem (PHP 5 4) (OrbitCatalog reps) t3516 c3516 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3516 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3517 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3517 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3517 : Sem (PHP 5 4) (OrbitCatalog reps) t3517 c3517 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3517 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3518 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3518 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3518 : Sem (PHP 5 4) (OrbitCatalog reps) t3518 c3518 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24301, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3519 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3519 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3519 : Sem (PHP 5 4) (OrbitCatalog reps) t3519 c3519 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3519 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3520 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3520 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3520 : Sem (PHP 5 4) (OrbitCatalog reps) t3520 c3520 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3521 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3521 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3521 : Sem (PHP 5 4) (OrbitCatalog reps) t3521 c3521 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24301, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3522 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3522 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3522 : Sem (PHP 5 4) (OrbitCatalog reps) t3522 c3522 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2103, by decide +kernel⟩
  · decide +kernel

def c3523 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3523 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3523 : Sem (PHP 5 4) (OrbitCatalog reps) t3523 c3523 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3524 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3524 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3524 : Sem (PHP 5 4) (OrbitCatalog reps) t3524 c3524 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2103, by decide +kernel⟩
  · decide +kernel

def c3525 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3525 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3525 : Sem (PHP 5 4) (OrbitCatalog reps) t3525 c3525 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24301, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3526 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3526 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3526 : Sem (PHP 5 4) (OrbitCatalog reps) t3526 c3526 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2103, by decide +kernel⟩
  · decide +kernel

def c3527 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true)}

def t3527 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3527 : Sem (PHP 5 4) (OrbitCatalog reps) t3527 c3527 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3527 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3528 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true)}

def t3528 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3528 : Sem (PHP 5 4) (OrbitCatalog reps) t3528 c3528 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_2103, by decide +kernel⟩
  · decide +kernel

def c3529 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3529 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3529 : Sem (PHP 5 4) (OrbitCatalog reps) t3529 c3529 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3120 (by decide +kernel) (by decide +kernel) n2860)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n3128)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2953)

def c3530 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3530 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3530 : Sem (PHP 5 4) (OrbitCatalog reps) t3530 c3530 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3530 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3531 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3531 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3531 : Sem (PHP 5 4) (OrbitCatalog reps) t3531 c3531 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3531 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3532 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3532 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3532 : Sem (PHP 5 4) (OrbitCatalog reps) t3532 c3532 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3532 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3533 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3533 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3533 : Sem (PHP 5 4) (OrbitCatalog reps) t3533 c3533 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3534 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3534 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3534 : Sem (PHP 5 4) (OrbitCatalog reps) t3534 c3534 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c3534 ((2,0),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((1,3),false)},((0,3),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,0),true)),({((0,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c3535 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3535 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3535 : Sem (PHP 5 4) (OrbitCatalog reps) t3535 c3535 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c3535 ((2,0),true) [({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c3536 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3536 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3536 : Sem (PHP 5 4) (OrbitCatalog reps) t3536 c3536 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3537 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3537 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3537 : Sem (PHP 5 4) (OrbitCatalog reps) t3537 c3537 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3538 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3538 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3538 : Sem (PHP 5 4) (OrbitCatalog reps) t3538 c3538 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3539 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3539 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3539 : Sem (PHP 5 4) (OrbitCatalog reps) t3539 c3539 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3540 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3540 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3540 : Sem (PHP 5 4) (OrbitCatalog reps) t3540 c3540 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3541 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3541 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3541 : Sem (PHP 5 4) (OrbitCatalog reps) t3541 c3541 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3542 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3542 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3542 : Sem (PHP 5 4) (OrbitCatalog reps) t3542 c3542 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3543 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3543 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3543 : Sem (PHP 5 4) (OrbitCatalog reps) t3543 c3543 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3544 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3544 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3544 : Sem (PHP 5 4) (OrbitCatalog reps) t3544 c3544 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3544 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3545 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3545 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3545 : Sem (PHP 5 4) (OrbitCatalog reps) t3545 c3545 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2103, by decide +kernel⟩
  · decide +kernel

def c3546 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3546 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3546 : Sem (PHP 5 4) (OrbitCatalog reps) t3546 c3546 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3546 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3547 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3547 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3547 : Sem (PHP 5 4) (OrbitCatalog reps) t3547 c3547 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3548 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3548 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3548 : Sem (PHP 5 4) (OrbitCatalog reps) t3548 c3548 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3549 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((3,0),false),((3,3),true)}

def t3549 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3549 : Sem (PHP 5 4) (OrbitCatalog reps) t3549 c3549 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n3035)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n3202)
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n3051)

def c3550 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((2,2),true),((3,0),false),((3,3),true)}

def t3550 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3550 : Sem (PHP 5 4) (OrbitCatalog reps) t3550 c3550 := by
  apply sem_subhit (M := {((1,2),true),((2,1),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04123, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3551 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),false),((2,2),true),((3,0),false),((3,3),true)}

def t3551 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3551 : Sem (PHP 5 4) (OrbitCatalog reps) t3551 c3551 := by
  apply sem_subhit (M := {((1,2),true),((2,1),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04123, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3552 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((2,2),true),((3,0),false),((3,3),true)}

def t3552 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3552 : Sem (PHP 5 4) (OrbitCatalog reps) t3552 c3552 := by
  apply sem_subhit (M := {((0,2),true),((2,1),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14023, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3553 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),false),((3,0),false),((3,3),true)}

def t3553 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3553 : Sem (PHP 5 4) (OrbitCatalog reps) t3553 c3553 := by
  apply sem_subhit (M := {((1,1),false),((2,2),false),((3,0),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3554 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,2),false),((3,0),false),((3,3),true)}

def t3554 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3554 : Sem (PHP 5 4) (OrbitCatalog reps) t3554 c3554 := by
  apply sem_subhit (M := {((1,1),false),((2,2),false),((3,0),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3555 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),false),((3,0),false),((3,3),true)}

def t3555 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3555 : Sem (PHP 5 4) (OrbitCatalog reps) t3555 c3555 := by
  apply sem_subhit (M := {((2,1),false),((2,2),false),((3,0),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3556 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,3),true),((3,0),false),((3,3),true)}

def t3556 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3556 : Sem (PHP 5 4) (OrbitCatalog reps) t3556 c3556 := by
  apply sem_subhit (M := {((0,2),true),((1,1),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_24013, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3557 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3557 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3557 : Sem (PHP 5 4) (OrbitCatalog reps) t3557 c3557 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3201 (by decide +kernel) (by decide +kernel) n2881)
  · exact (sem_grid_rename reps p5_20314 p4_3201 (by decide +kernel) (by decide +kernel) n3149)
  · exact (sem_grid_rename reps p5_20314 p4_3201 (by decide +kernel) (by decide +kernel) n2974)

def c3558 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3558 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3558 : Sem (PHP 5 4) (OrbitCatalog reps) t3558 c3558 := by
  apply sem_subhit (M := {((0,0),false),((1,1),true),((1,2),true),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24310, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3559 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3559 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3559 : Sem (PHP 5 4) (OrbitCatalog reps) t3559 c3559 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3559 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3560 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3560 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3560 : Sem (PHP 5 4) (OrbitCatalog reps) t3560 c3560 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3560 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3561 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3561 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3561 : Sem (PHP 5 4) (OrbitCatalog reps) t3561 c3561 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3562 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3562 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3562 : Sem (PHP 5 4) (OrbitCatalog reps) t3562 c3562 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3562 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3563 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3563 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3563 : Sem (PHP 5 4) (OrbitCatalog reps) t3563 c3563 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34201, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3564 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3564 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3564 : Sem (PHP 5 4) (OrbitCatalog reps) t3564 c3564 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,2),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3565 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3565 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3565 : Sem (PHP 5 4) (OrbitCatalog reps) t3565 c3565 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,2),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3566 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3566 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3566 : Sem (PHP 5 4) (OrbitCatalog reps) t3566 c3566 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1203, by decide +kernel⟩
  · decide +kernel

def c3567 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3567 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3567 : Sem (PHP 5 4) (OrbitCatalog reps) t3567 c3567 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3568 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3568 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3568 : Sem (PHP 5 4) (OrbitCatalog reps) t3568 c3568 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,2),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3569 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3569 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3569 : Sem (PHP 5 4) (OrbitCatalog reps) t3569 c3569 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1203, by decide +kernel⟩
  · decide +kernel

def c3570 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3570 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3570 : Sem (PHP 5 4) (OrbitCatalog reps) t3570 c3570 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3571 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3571 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3571 : Sem (PHP 5 4) (OrbitCatalog reps) t3571 c3571 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3571 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3572 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),false),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3572 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3572 : Sem (PHP 5 4) (OrbitCatalog reps) t3572 c3572 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_1203, by decide +kernel⟩
  · decide +kernel

def c3573 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3573 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3573 : Sem (PHP 5 4) (OrbitCatalog reps) t3573 c3573 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3573 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3574 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3574 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3574 : Sem (PHP 5 4) (OrbitCatalog reps) t3574 c3574 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3575 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,3),true)}

def t3575 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3575 : Sem (PHP 5 4) (OrbitCatalog reps) t3575 c3575 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c3575 ((2,2),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c3576 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3576 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3576 : Sem (PHP 5 4) (OrbitCatalog reps) t3576 c3576 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,1),true),((3,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_01423, p4_0132, by decide +kernel⟩
  · decide +kernel

def c3577 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3577 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3577 : Sem (PHP 5 4) (OrbitCatalog reps) t3577 c3577 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3578 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3578 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3578 : Sem (PHP 5 4) (OrbitCatalog reps) t3578 c3578 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3579 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3579 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3579 : Sem (PHP 5 4) (OrbitCatalog reps) t3579 c3579 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3580 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3580 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3580 : Sem (PHP 5 4) (OrbitCatalog reps) t3580 c3580 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,2),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3581 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3581 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3581 : Sem (PHP 5 4) (OrbitCatalog reps) t3581 c3581 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,1),true),((3,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_01423, p4_0132, by decide +kernel⟩
  · decide +kernel

def c3582 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3582 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3582 : Sem (PHP 5 4) (OrbitCatalog reps) t3582 c3582 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3583 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3583 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3583 : Sem (PHP 5 4) (OrbitCatalog reps) t3583 c3583 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3584 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3584 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3584 : Sem (PHP 5 4) (OrbitCatalog reps) t3584 c3584 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((3,0),true),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3201, by decide +kernel⟩
  · decide +kernel

def c3585 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3585 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3585 : Sem (PHP 5 4) (OrbitCatalog reps) t3585 c3585 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3586 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3586 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3586 : Sem (PHP 5 4) (OrbitCatalog reps) t3586 c3586 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((3,0),true),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3201, by decide +kernel⟩
  · decide +kernel

def c3587 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,1),true),((3,3),true)}

def t3587 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3587 : Sem (PHP 5 4) (OrbitCatalog reps) t3587 c3587 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,1),true),((3,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_01423, p4_0132, by decide +kernel⟩
  · decide +kernel

def c3588 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),false),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t3588 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3588 : Sem (PHP 5 4) (OrbitCatalog reps) t3588 c3588 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((3,0),true),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_3201, by decide +kernel⟩
  · decide +kernel

def c3589 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3589 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3589 : Sem (PHP 5 4) (OrbitCatalog reps) t3589 c3589 := by
  apply sem_redundant (l := ((3,0),false)) (by decide +kernel)
  exact php_redundant_trace c3589 ((3,0),false) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true))] (by decide +kernel) (by decide +kernel)

def c3590 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3590 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3590 : Sem (PHP 5 4) (OrbitCatalog reps) t3590 c3590 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04123, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3591 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3591 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3591 : Sem (PHP 5 4) (OrbitCatalog reps) t3591 c3591 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3592 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3592 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3592 : Sem (PHP 5 4) (OrbitCatalog reps) t3592 c3592 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c3592 ((1,2),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c3593 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3593 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3593 : Sem (PHP 5 4) (OrbitCatalog reps) t3593 c3593 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3594 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3594 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3594 : Sem (PHP 5 4) (OrbitCatalog reps) t3594 c3594 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c3594 ((0,2),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c3595 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3595 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3595 : Sem (PHP 5 4) (OrbitCatalog reps) t3595 c3595 := by
  apply sem_redundant (l := ((3,0),false)) (by decide +kernel)
  exact php_redundant_trace c3595 ((3,0),false) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true))] (by decide +kernel) (by decide +kernel)

def c3596 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3596 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3596 : Sem (PHP 5 4) (OrbitCatalog reps) t3596 c3596 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04123, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3597 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3597 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3597 : Sem (PHP 5 4) (OrbitCatalog reps) t3597 c3597 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3598 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),true),((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3598 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3598 : Sem (PHP 5 4) (OrbitCatalog reps) t3598 c3598 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c3598 ((1,2),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c3599 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3599 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3599 : Sem (PHP 5 4) (OrbitCatalog reps) t3599 c3599 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3600 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),true),((2,2),false),((3,0),false),((3,1),true),((3,3),true)}

def t3600 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3600 : Sem (PHP 5 4) (OrbitCatalog reps) t3600 c3600 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c3600 ((0,2),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c3601 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),false),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3601 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3601 : Sem (PHP 5 4) (OrbitCatalog reps) t3601 c3601 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_24013, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3602 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),false),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3602 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3602 : Sem (PHP 5 4) (OrbitCatalog reps) t3602 c3602 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_1023, by decide +kernel⟩
  · decide +kernel

def c3603 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),false),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3603 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3603 : Sem (PHP 5 4) (OrbitCatalog reps) t3603 c3603 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_24013, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3604 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),false),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3604 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3604 : Sem (PHP 5 4) (OrbitCatalog reps) t3604 c3604 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_1023, by decide +kernel⟩
  · decide +kernel

def c3605 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),false),((1,3),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3605 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3605 : Sem (PHP 5 4) (OrbitCatalog reps) t3605 c3605 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_24103, p4_1023, by decide +kernel⟩
  · decide +kernel

def c3606 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,1),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3606 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3606 : Sem (PHP 5 4) (OrbitCatalog reps) t3606 c3606 := by
  apply sem_subhit (M := {((1,2),false),((2,1),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3607 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),false),((2,3),true),((3,1),false),((3,3),true)}

def t3607 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3607 : Sem (PHP 5 4) (OrbitCatalog reps) t3607 c3607 := by
  apply sem_subhit (M := {((1,2),false),((2,0),false),((3,1),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3608 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,0),false),((3,1),false),((3,3),true)}

def t3608 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3608 : Sem (PHP 5 4) (OrbitCatalog reps) t3608 c3608 := by
  apply sem_subhit (M := {((2,2),false),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01423, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3609 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true)}

def t3609 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3609 : Sem (PHP 5 4) (OrbitCatalog reps) t3609 c3609 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3609 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3610 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true)}

def t3610 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3610 : Sem (PHP 5 4) (OrbitCatalog reps) t3610 c3610 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3611 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,2),true),((3,3),true)}

def t3611 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3611 : Sem (PHP 5 4) (OrbitCatalog reps) t3611 c3611 := by
  apply sem_subhit (M := {((3,0),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_30124, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3612 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,1),true),((3,2),true),((3,3),true)}

def t3612 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3612 : Sem (PHP 5 4) (OrbitCatalog reps) t3612 c3612 := by
  apply sem_subhit (M := {((3,0),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_30124, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3613 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true),((3,3),true)}

def t3613 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3613 : Sem (PHP 5 4) (OrbitCatalog reps) t3613 c3613 := by
  apply sem_subhit (M := {((3,0),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_30124, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3614 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true),((3,3),true)}

def t3614 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3614 : Sem (PHP 5 4) (OrbitCatalog reps) t3614 c3614 := by
  apply sem_subhit (M := {((3,0),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_30124, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3615 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((3,3),true)}

def t3615 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3615 : Sem (PHP 5 4) (OrbitCatalog reps) t3615 c3615 := by
  apply sem_subhit (M := {((3,0),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_30124, p4_0123, by decide +kernel⟩
  · decide +kernel

#print axioms n3615

end RUPResearch.KernelCoverage

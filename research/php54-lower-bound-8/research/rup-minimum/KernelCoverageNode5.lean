import KernelCoverageNode4

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c544 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t544 : List (Fin 5 × Fin 4) := []

theorem n544 : Sem (PHP 5 4) (OrbitCatalog reps) t544 c544 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_3210, by decide +kernel⟩
  · decide +kernel

def c545 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t545 : List (Fin 5 × Fin 4) := []

theorem n545 : Sem (PHP 5 4) (OrbitCatalog reps) t545 c545 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c545 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c546 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t546 : List (Fin 5 × Fin 4) := []

theorem n546 : Sem (PHP 5 4) (OrbitCatalog reps) t546 c546 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c546 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c547 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t547 : List (Fin 5 × Fin 4) := []

theorem n547 : Sem (PHP 5 4) (OrbitCatalog reps) t547 c547 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c547 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c548 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t548 : List (Fin 5 × Fin 4) := []

theorem n548 : Sem (PHP 5 4) (OrbitCatalog reps) t548 c548 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_02413, p4_3210, by decide +kernel⟩
  · decide +kernel

def c549 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t549 : List (Fin 5 × Fin 4) := []

theorem n549 : Sem (PHP 5 4) (OrbitCatalog reps) t549 c549 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_3210, by decide +kernel⟩
  · decide +kernel

def c550 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t550 : List (Fin 5 × Fin 4) := []

theorem n550 : Sem (PHP 5 4) (OrbitCatalog reps) t550 c550 := by
  apply sem_subhit (M := {((0,1),true),((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_3201, by decide +kernel⟩
  · decide +kernel

def c551 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t551 : List (Fin 5 × Fin 4) := []

theorem n551 : Sem (PHP 5 4) (OrbitCatalog reps) t551 c551 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_3210, by decide +kernel⟩
  · decide +kernel

def c552 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t552 : List (Fin 5 × Fin 4) := []

theorem n552 : Sem (PHP 5 4) (OrbitCatalog reps) t552 c552 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_12403, p4_3210, by decide +kernel⟩
  · decide +kernel

def c553 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t553 : List (Fin 5 × Fin 4) := []

theorem n553 : Sem (PHP 5 4) (OrbitCatalog reps) t553 c553 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04213, p4_3210, by decide +kernel⟩
  · decide +kernel

def c554 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t554 : List (Fin 5 × Fin 4) := []

theorem n554 : Sem (PHP 5 4) (OrbitCatalog reps) t554 c554 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_3210, by decide +kernel⟩
  · decide +kernel

def c555 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t555 : List (Fin 5 × Fin 4) := []

theorem n555 : Sem (PHP 5 4) (OrbitCatalog reps) t555 c555 := by
  apply sem_subhit (M := {((0,1),true),((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_3201, by decide +kernel⟩
  · decide +kernel

def c556 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t556 : List (Fin 5 × Fin 4) := []

theorem n556 : Sem (PHP 5 4) (OrbitCatalog reps) t556 c556 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_3210, by decide +kernel⟩
  · decide +kernel

def c557 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t557 : List (Fin 5 × Fin 4) := []

theorem n557 : Sem (PHP 5 4) (OrbitCatalog reps) t557 c557 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c557 ((4,0),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true)),({((0,0),false),((2,0),false)},((0,0),false)),({((2,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c558 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t558 : List (Fin 5 × Fin 4) := []

theorem n558 : Sem (PHP 5 4) (OrbitCatalog reps) t558 c558 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c558 ((1,0),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true)),({((0,0),false),((2,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c559 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t559 : List (Fin 5 × Fin 4) := []

theorem n559 : Sem (PHP 5 4) (OrbitCatalog reps) t559 c559 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c559 ((0,0),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true)),({((0,0),false),((2,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c560 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t560 : List (Fin 5 × Fin 4) := []

theorem n560 : Sem (PHP 5 4) (OrbitCatalog reps) t560 c560 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04123, p4_3021, by decide +kernel⟩
  · decide +kernel

def c561 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t561 : List (Fin 5 × Fin 4) := []

theorem n561 : Sem (PHP 5 4) (OrbitCatalog reps) t561 c561 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04123, p4_3021, by decide +kernel⟩
  · decide +kernel

def c562 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t562 : List (Fin 5 × Fin 4) := []

theorem n562 : Sem (PHP 5 4) (OrbitCatalog reps) t562 c562 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c563 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t563 : List (Fin 5 × Fin 4) := []

theorem n563 : Sem (PHP 5 4) (OrbitCatalog reps) t563 c563 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04213, p4_3201, by decide +kernel⟩
  · decide +kernel

def c564 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t564 : List (Fin 5 × Fin 4) := []

theorem n564 : Sem (PHP 5 4) (OrbitCatalog reps) t564 c564 := by
  apply sem_subhit (M := {((0,1),true),((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_3201, by decide +kernel⟩
  · decide +kernel

def c565 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t565 : List (Fin 5 × Fin 4) := []

theorem n565 : Sem (PHP 5 4) (OrbitCatalog reps) t565 c565 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_3210, by decide +kernel⟩
  · decide +kernel

def c566 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t566 : List (Fin 5 × Fin 4) := []

theorem n566 : Sem (PHP 5 4) (OrbitCatalog reps) t566 c566 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c567 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t567 : List (Fin 5 × Fin 4) := []

theorem n567 : Sem (PHP 5 4) (OrbitCatalog reps) t567 c567 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04213, p4_3021, by decide +kernel⟩
  · decide +kernel

def c568 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t568 : List (Fin 5 × Fin 4) := []

theorem n568 : Sem (PHP 5 4) (OrbitCatalog reps) t568 c568 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04213, p4_3021, by decide +kernel⟩
  · decide +kernel

def c569 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t569 : List (Fin 5 × Fin 4) := []

theorem n569 : Sem (PHP 5 4) (OrbitCatalog reps) t569 c569 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_3021, by decide +kernel⟩
  · decide +kernel

def c570 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t570 : List (Fin 5 × Fin 4) := []

theorem n570 : Sem (PHP 5 4) (OrbitCatalog reps) t570 c570 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_3201, by decide +kernel⟩
  · decide +kernel

def c571 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t571 : List (Fin 5 × Fin 4) := []

theorem n571 : Sem (PHP 5 4) (OrbitCatalog reps) t571 c571 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_3021, by decide +kernel⟩
  · decide +kernel

def c572 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t572 : List (Fin 5 × Fin 4) := []

theorem n572 : Sem (PHP 5 4) (OrbitCatalog reps) t572 c572 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c572 ((4,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c573 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t573 : List (Fin 5 × Fin 4) := []

theorem n573 : Sem (PHP 5 4) (OrbitCatalog reps) t573 c573 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3021, by decide +kernel⟩
  · decide +kernel

def c574 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t574 : List (Fin 5 × Fin 4) := []

theorem n574 : Sem (PHP 5 4) (OrbitCatalog reps) t574 c574 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c575 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t575 : List (Fin 5 × Fin 4) := []

theorem n575 : Sem (PHP 5 4) (OrbitCatalog reps) t575 c575 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c575 ((3,2),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c576 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t576 : List (Fin 5 × Fin 4) := []

theorem n576 : Sem (PHP 5 4) (OrbitCatalog reps) t576 c576 := by
  apply sem_subhit (M := {((2,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_2130, by decide +kernel⟩
  · decide +kernel

def c577 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t577 : List (Fin 5 × Fin 4) := []

theorem n577 : Sem (PHP 5 4) (OrbitCatalog reps) t577 c577 := by
  apply sem_subhit (M := {((1,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_2130, by decide +kernel⟩
  · decide +kernel

def c578 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t578 : List (Fin 5 × Fin 4) := []

theorem n578 : Sem (PHP 5 4) (OrbitCatalog reps) t578 c578 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c579 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t579 : List (Fin 5 × Fin 4) := []

theorem n579 : Sem (PHP 5 4) (OrbitCatalog reps) t579 c579 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c579 ((2,2),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c580 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t580 : List (Fin 5 × Fin 4) := []

theorem n580 : Sem (PHP 5 4) (OrbitCatalog reps) t580 c580 := by
  apply sem_subhit (M := {((1,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_2130, by decide +kernel⟩
  · decide +kernel

def c581 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t581 : List (Fin 5 × Fin 4) := []

theorem n581 : Sem (PHP 5 4) (OrbitCatalog reps) t581 c581 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c582 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t582 : List (Fin 5 × Fin 4) := []

theorem n582 : Sem (PHP 5 4) (OrbitCatalog reps) t582 c582 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c582 ((1,1),true) [({((1,1),false),((3,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c583 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t583 : List (Fin 5 × Fin 4) := []

theorem n583 : Sem (PHP 5 4) (OrbitCatalog reps) t583 c583 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c584 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t584 : List (Fin 5 × Fin 4) := []

theorem n584 : Sem (PHP 5 4) (OrbitCatalog reps) t584 c584 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c584 ((1,2),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((1,2),false),((4,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c585 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t585 : List (Fin 5 × Fin 4) := []

theorem n585 : Sem (PHP 5 4) (OrbitCatalog reps) t585 c585 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c586 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t586 : List (Fin 5 × Fin 4) := []

theorem n586 : Sem (PHP 5 4) (OrbitCatalog reps) t586 c586 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c586 ((0,1),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c587 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t587 : List (Fin 5 × Fin 4) := []

theorem n587 : Sem (PHP 5 4) (OrbitCatalog reps) t587 c587 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c587 ((0,2),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c588 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t588 : List (Fin 5 × Fin 4) := []

theorem n588 : Sem (PHP 5 4) (OrbitCatalog reps) t588 c588 := by
  apply sem_subhit (M := {((2,0),true),((2,2),true),((3,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01423, p4_3120, by decide +kernel⟩
  · decide +kernel

def c589 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t589 : List (Fin 5 × Fin 4) := []

theorem n589 : Sem (PHP 5 4) (OrbitCatalog reps) t589 c589 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3120, by decide +kernel⟩
  · decide +kernel

def c590 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t590 : List (Fin 5 × Fin 4) := []

theorem n590 : Sem (PHP 5 4) (OrbitCatalog reps) t590 c590 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3120, by decide +kernel⟩
  · decide +kernel

def c591 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t591 : List (Fin 5 × Fin 4) := []

theorem n591 : Sem (PHP 5 4) (OrbitCatalog reps) t591 c591 := by
  apply sem_subhit (M := {((2,0),true),((2,2),true),((3,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01423, p4_3120, by decide +kernel⟩
  · decide +kernel

def c592 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t592 : List (Fin 5 × Fin 4) := []

theorem n592 : Sem (PHP 5 4) (OrbitCatalog reps) t592 c592 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3120, by decide +kernel⟩
  · decide +kernel

def c593 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t593 : List (Fin 5 × Fin 4) := []

theorem n593 : Sem (PHP 5 4) (OrbitCatalog reps) t593 c593 := by
  apply sem_subhit (M := {((2,0),true),((2,2),true),((3,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01423, p4_3120, by decide +kernel⟩
  · decide +kernel

def c594 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t594 : List (Fin 5 × Fin 4) := []

theorem n594 : Sem (PHP 5 4) (OrbitCatalog reps) t594 c594 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3120, by decide +kernel⟩
  · decide +kernel

def c595 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t595 : List (Fin 5 × Fin 4) := []

theorem n595 : Sem (PHP 5 4) (OrbitCatalog reps) t595 c595 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3120, by decide +kernel⟩
  · decide +kernel

def c596 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t596 : List (Fin 5 × Fin 4) := []

theorem n596 : Sem (PHP 5 4) (OrbitCatalog reps) t596 c596 := by
  apply sem_subhit (M := {((1,2),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3102, by decide +kernel⟩
  · decide +kernel

def c597 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t597 : List (Fin 5 × Fin 4) := []

theorem n597 : Sem (PHP 5 4) (OrbitCatalog reps) t597 c597 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3120, by decide +kernel⟩
  · decide +kernel

def c598 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t598 : List (Fin 5 × Fin 4) := []

theorem n598 : Sem (PHP 5 4) (OrbitCatalog reps) t598 c598 := by
  apply sem_subhit (M := {((1,2),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3102, by decide +kernel⟩
  · decide +kernel

def c599 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t599 : List (Fin 5 × Fin 4) := []

theorem n599 : Sem (PHP 5 4) (OrbitCatalog reps) t599 c599 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3120, by decide +kernel⟩
  · decide +kernel

def c600 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t600 : List (Fin 5 × Fin 4) := []

theorem n600 : Sem (PHP 5 4) (OrbitCatalog reps) t600 c600 := by
  apply sem_subhit (M := {((0,2),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3102, by decide +kernel⟩
  · decide +kernel

def c601 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t601 : List (Fin 5 × Fin 4) := []

theorem n601 : Sem (PHP 5 4) (OrbitCatalog reps) t601 c601 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,0),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3120, by decide +kernel⟩
  · decide +kernel

def c602 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t602 : List (Fin 5 × Fin 4) := []

theorem n602 : Sem (PHP 5 4) (OrbitCatalog reps) t602 c602 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3120, by decide +kernel⟩
  · decide +kernel

def c603 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t603 : List (Fin 5 × Fin 4) := []

theorem n603 : Sem (PHP 5 4) (OrbitCatalog reps) t603 c603 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,0),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3120, by decide +kernel⟩
  · decide +kernel

def c604 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t604 : List (Fin 5 × Fin 4) := []

theorem n604 : Sem (PHP 5 4) (OrbitCatalog reps) t604 c604 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3120, by decide +kernel⟩
  · decide +kernel

def c605 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t605 : List (Fin 5 × Fin 4) := []

theorem n605 : Sem (PHP 5 4) (OrbitCatalog reps) t605 c605 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3102, by decide +kernel⟩
  · decide +kernel

def c606 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t606 : List (Fin 5 × Fin 4) := []

theorem n606 : Sem (PHP 5 4) (OrbitCatalog reps) t606 c606 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_3120, by decide +kernel⟩
  · decide +kernel

def c607 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t607 : List (Fin 5 × Fin 4) := []

theorem n607 : Sem (PHP 5 4) (OrbitCatalog reps) t607 c607 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c607 ((2,1),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((2,1),false),((3,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c608 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t608 : List (Fin 5 × Fin 4) := []

theorem n608 : Sem (PHP 5 4) (OrbitCatalog reps) t608 c608 := by
  apply sem_subhit (M := {((1,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_2130, by decide +kernel⟩
  · decide +kernel

def c609 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t609 : List (Fin 5 × Fin 4) := []

theorem n609 : Sem (PHP 5 4) (OrbitCatalog reps) t609 c609 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c610 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t610 : List (Fin 5 × Fin 4) := []

theorem n610 : Sem (PHP 5 4) (OrbitCatalog reps) t610 c610 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c611 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t611 : List (Fin 5 × Fin 4) := []

theorem n611 : Sem (PHP 5 4) (OrbitCatalog reps) t611 c611 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c611 ((0,1),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c612 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t612 : List (Fin 5 × Fin 4) := []

theorem n612 : Sem (PHP 5 4) (OrbitCatalog reps) t612 c612 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3102, by decide +kernel⟩
  · decide +kernel

def c613 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t613 : List (Fin 5 × Fin 4) := []

theorem n613 : Sem (PHP 5 4) (OrbitCatalog reps) t613 c613 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3120, by decide +kernel⟩
  · decide +kernel

def c614 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t614 : List (Fin 5 × Fin 4) := []

theorem n614 : Sem (PHP 5 4) (OrbitCatalog reps) t614 c614 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3102, by decide +kernel⟩
  · decide +kernel

def c615 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t615 : List (Fin 5 × Fin 4) := []

theorem n615 : Sem (PHP 5 4) (OrbitCatalog reps) t615 c615 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3102, by decide +kernel⟩
  · decide +kernel

def c616 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t616 : List (Fin 5 × Fin 4) := []

theorem n616 : Sem (PHP 5 4) (OrbitCatalog reps) t616 c616 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_3120, by decide +kernel⟩
  · decide +kernel

def c617 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t617 : List (Fin 5 × Fin 4) := []

theorem n617 : Sem (PHP 5 4) (OrbitCatalog reps) t617 c617 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c617 ((1,1),true) [({((1,1),false),((3,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c618 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t618 : List (Fin 5 × Fin 4) := []

theorem n618 : Sem (PHP 5 4) (OrbitCatalog reps) t618 c618 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c619 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t619 : List (Fin 5 × Fin 4) := []

theorem n619 : Sem (PHP 5 4) (OrbitCatalog reps) t619 c619 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c619 ((0,2),true) [({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c620 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t620 : List (Fin 5 × Fin 4) := []

theorem n620 : Sem (PHP 5 4) (OrbitCatalog reps) t620 c620 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_3102, by decide +kernel⟩
  · decide +kernel

def c621 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t621 : List (Fin 5 × Fin 4) := []

theorem n621 : Sem (PHP 5 4) (OrbitCatalog reps) t621 c621 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c621 ((0,1),true) [({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c622 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t622 : List (Fin 5 × Fin 4) := []

theorem n622 : Sem (PHP 5 4) (OrbitCatalog reps) t622 c622 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c622 ((3,2),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c623 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t623 : List (Fin 5 × Fin 4) := []

theorem n623 : Sem (PHP 5 4) (OrbitCatalog reps) t623 c623 := by
  apply sem_subhit (M := {((2,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_2130, by decide +kernel⟩
  · decide +kernel

def c624 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t624 : List (Fin 5 × Fin 4) := []

theorem n624 : Sem (PHP 5 4) (OrbitCatalog reps) t624 c624 := by
  apply sem_subhit (M := {((1,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_2130, by decide +kernel⟩
  · decide +kernel

def c625 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t625 : List (Fin 5 × Fin 4) := []

theorem n625 : Sem (PHP 5 4) (OrbitCatalog reps) t625 c625 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c626 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t626 : List (Fin 5 × Fin 4) := []

theorem n626 : Sem (PHP 5 4) (OrbitCatalog reps) t626 c626 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c626 ((2,2),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c627 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t627 : List (Fin 5 × Fin 4) := []

theorem n627 : Sem (PHP 5 4) (OrbitCatalog reps) t627 c627 := by
  apply sem_subhit (M := {((1,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_2130, by decide +kernel⟩
  · decide +kernel

def c628 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t628 : List (Fin 5 × Fin 4) := []

theorem n628 : Sem (PHP 5 4) (OrbitCatalog reps) t628 c628 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c629 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t629 : List (Fin 5 × Fin 4) := []

theorem n629 : Sem (PHP 5 4) (OrbitCatalog reps) t629 c629 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c629 ((1,1),true) [({((1,1),false),((3,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c630 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t630 : List (Fin 5 × Fin 4) := []

theorem n630 : Sem (PHP 5 4) (OrbitCatalog reps) t630 c630 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c631 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t631 : List (Fin 5 × Fin 4) := []

theorem n631 : Sem (PHP 5 4) (OrbitCatalog reps) t631 c631 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c631 ((1,2),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((1,2),false),((4,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c632 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t632 : List (Fin 5 × Fin 4) := []

theorem n632 : Sem (PHP 5 4) (OrbitCatalog reps) t632 c632 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c633 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t633 : List (Fin 5 × Fin 4) := []

theorem n633 : Sem (PHP 5 4) (OrbitCatalog reps) t633 c633 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c633 ((0,1),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c634 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t634 : List (Fin 5 × Fin 4) := []

theorem n634 : Sem (PHP 5 4) (OrbitCatalog reps) t634 c634 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c634 ((0,2),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c635 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t635 : List (Fin 5 × Fin 4) := []

theorem n635 : Sem (PHP 5 4) (OrbitCatalog reps) t635 c635 := by
  apply sem_subhit (M := {((2,0),true),((2,2),true),((3,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01423, p4_3120, by decide +kernel⟩
  · decide +kernel

def c636 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t636 : List (Fin 5 × Fin 4) := []

theorem n636 : Sem (PHP 5 4) (OrbitCatalog reps) t636 c636 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3120, by decide +kernel⟩
  · decide +kernel

def c637 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t637 : List (Fin 5 × Fin 4) := []

theorem n637 : Sem (PHP 5 4) (OrbitCatalog reps) t637 c637 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3120, by decide +kernel⟩
  · decide +kernel

def c638 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t638 : List (Fin 5 × Fin 4) := []

theorem n638 : Sem (PHP 5 4) (OrbitCatalog reps) t638 c638 := by
  apply sem_subhit (M := {((2,0),true),((2,2),true),((3,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01423, p4_3120, by decide +kernel⟩
  · decide +kernel

def c639 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t639 : List (Fin 5 × Fin 4) := []

theorem n639 : Sem (PHP 5 4) (OrbitCatalog reps) t639 c639 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3120, by decide +kernel⟩
  · decide +kernel

def c640 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t640 : List (Fin 5 × Fin 4) := []

theorem n640 : Sem (PHP 5 4) (OrbitCatalog reps) t640 c640 := by
  apply sem_subhit (M := {((2,0),true),((2,2),true),((3,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01423, p4_3120, by decide +kernel⟩
  · decide +kernel

def c641 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t641 : List (Fin 5 × Fin 4) := []

theorem n641 : Sem (PHP 5 4) (OrbitCatalog reps) t641 c641 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3120, by decide +kernel⟩
  · decide +kernel

def c642 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t642 : List (Fin 5 × Fin 4) := []

theorem n642 : Sem (PHP 5 4) (OrbitCatalog reps) t642 c642 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3120, by decide +kernel⟩
  · decide +kernel

def c643 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t643 : List (Fin 5 × Fin 4) := []

theorem n643 : Sem (PHP 5 4) (OrbitCatalog reps) t643 c643 := by
  apply sem_subhit (M := {((1,2),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3102, by decide +kernel⟩
  · decide +kernel

def c644 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t644 : List (Fin 5 × Fin 4) := []

theorem n644 : Sem (PHP 5 4) (OrbitCatalog reps) t644 c644 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3120, by decide +kernel⟩
  · decide +kernel

def c645 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t645 : List (Fin 5 × Fin 4) := []

theorem n645 : Sem (PHP 5 4) (OrbitCatalog reps) t645 c645 := by
  apply sem_subhit (M := {((1,2),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3102, by decide +kernel⟩
  · decide +kernel

def c646 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t646 : List (Fin 5 × Fin 4) := []

theorem n646 : Sem (PHP 5 4) (OrbitCatalog reps) t646 c646 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3120, by decide +kernel⟩
  · decide +kernel

def c647 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t647 : List (Fin 5 × Fin 4) := []

theorem n647 : Sem (PHP 5 4) (OrbitCatalog reps) t647 c647 := by
  apply sem_subhit (M := {((0,2),true),((2,0),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3102, by decide +kernel⟩
  · decide +kernel

def c648 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t648 : List (Fin 5 × Fin 4) := []

theorem n648 : Sem (PHP 5 4) (OrbitCatalog reps) t648 c648 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,0),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3120, by decide +kernel⟩
  · decide +kernel

def c649 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t649 : List (Fin 5 × Fin 4) := []

theorem n649 : Sem (PHP 5 4) (OrbitCatalog reps) t649 c649 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3120, by decide +kernel⟩
  · decide +kernel

def c650 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t650 : List (Fin 5 × Fin 4) := []

theorem n650 : Sem (PHP 5 4) (OrbitCatalog reps) t650 c650 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,0),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3120, by decide +kernel⟩
  · decide +kernel

def c651 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t651 : List (Fin 5 × Fin 4) := []

theorem n651 : Sem (PHP 5 4) (OrbitCatalog reps) t651 c651 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3120, by decide +kernel⟩
  · decide +kernel

def c652 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t652 : List (Fin 5 × Fin 4) := []

theorem n652 : Sem (PHP 5 4) (OrbitCatalog reps) t652 c652 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3102, by decide +kernel⟩
  · decide +kernel

def c653 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t653 : List (Fin 5 × Fin 4) := []

theorem n653 : Sem (PHP 5 4) (OrbitCatalog reps) t653 c653 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_3120, by decide +kernel⟩
  · decide +kernel

def c654 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t654 : List (Fin 5 × Fin 4) := []

theorem n654 : Sem (PHP 5 4) (OrbitCatalog reps) t654 c654 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c654 ((2,1),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((2,1),false),((3,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c655 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t655 : List (Fin 5 × Fin 4) := []

theorem n655 : Sem (PHP 5 4) (OrbitCatalog reps) t655 c655 := by
  apply sem_subhit (M := {((1,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_2130, by decide +kernel⟩
  · decide +kernel

def c656 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t656 : List (Fin 5 × Fin 4) := []

theorem n656 : Sem (PHP 5 4) (OrbitCatalog reps) t656 c656 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c657 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t657 : List (Fin 5 × Fin 4) := []

theorem n657 : Sem (PHP 5 4) (OrbitCatalog reps) t657 c657 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c658 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t658 : List (Fin 5 × Fin 4) := []

theorem n658 : Sem (PHP 5 4) (OrbitCatalog reps) t658 c658 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c658 ((0,1),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c659 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t659 : List (Fin 5 × Fin 4) := []

theorem n659 : Sem (PHP 5 4) (OrbitCatalog reps) t659 c659 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3102, by decide +kernel⟩
  · decide +kernel

def c660 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t660 : List (Fin 5 × Fin 4) := []

theorem n660 : Sem (PHP 5 4) (OrbitCatalog reps) t660 c660 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3102, by decide +kernel⟩
  · decide +kernel

def c661 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t661 : List (Fin 5 × Fin 4) := []

theorem n661 : Sem (PHP 5 4) (OrbitCatalog reps) t661 c661 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_3120, by decide +kernel⟩
  · decide +kernel

def c662 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t662 : List (Fin 5 × Fin 4) := []

theorem n662 : Sem (PHP 5 4) (OrbitCatalog reps) t662 c662 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c662 ((1,1),true) [({((1,1),false),((3,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c663 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t663 : List (Fin 5 × Fin 4) := []

theorem n663 : Sem (PHP 5 4) (OrbitCatalog reps) t663 c663 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c664 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t664 : List (Fin 5 × Fin 4) := []

theorem n664 : Sem (PHP 5 4) (OrbitCatalog reps) t664 c664 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c664 ((0,2),true) [({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c665 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t665 : List (Fin 5 × Fin 4) := []

theorem n665 : Sem (PHP 5 4) (OrbitCatalog reps) t665 c665 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_3102, by decide +kernel⟩
  · decide +kernel

def c666 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,1),false),((3,2),true),((4,0),true),((4,3),true)}

def t666 : List (Fin 5 × Fin 4) := []

theorem n666 : Sem (PHP 5 4) (OrbitCatalog reps) t666 c666 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c666 ((0,1),true) [({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c667 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),false),((4,0),true),((4,3),true)}

def t667 : List (Fin 5 × Fin 4) := []

theorem n667 : Sem (PHP 5 4) (OrbitCatalog reps) t667 c667 := by
  apply sem_subhit (M := {((2,1),false),((3,2),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01432, p4_3120, by decide +kernel⟩
  · decide +kernel

def c668 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((3,2),false),((4,0),true),((4,3),true)}

def t668 : List (Fin 5 × Fin 4) := []

theorem n668 : Sem (PHP 5 4) (OrbitCatalog reps) t668 c668 := by
  apply sem_subhit (M := {((2,1),false),((3,2),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01432, p4_3120, by decide +kernel⟩
  · decide +kernel

def c669 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),false),((4,0),true),((4,3),true)}

def t669 : List (Fin 5 × Fin 4) := []

theorem n669 : Sem (PHP 5 4) (OrbitCatalog reps) t669 c669 := by
  apply sem_subhit (M := {((3,1),false),((3,2),false),((4,0),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01243, p4_3120, by decide +kernel⟩
  · decide +kernel

def c670 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),false),((3,2),false),((4,0),true),((4,3),true)}

def t670 : List (Fin 5 × Fin 4) := []

theorem n670 : Sem (PHP 5 4) (OrbitCatalog reps) t670 c670 := by
  apply sem_subhit (M := {((3,1),false),((3,2),false),((4,0),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01243, p4_3120, by decide +kernel⟩
  · decide +kernel

def c671 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t671 : List (Fin 5 × Fin 4) := []

theorem n671 : Sem (PHP 5 4) (OrbitCatalog reps) t671 c671 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

#print axioms n671

end RUPResearch.KernelCoverage

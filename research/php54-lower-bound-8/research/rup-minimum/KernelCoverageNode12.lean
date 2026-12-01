import KernelCoverageNode11

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c1440 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1440 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1440 : Sem (PHP 5 4) (OrbitCatalog reps) t1440 c1440 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n505)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n663)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n568)

def c1441 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1441 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1441 : Sem (PHP 5 4) (OrbitCatalog reps) t1441 c1441 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n506)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n664)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n569)

def c1442 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1442 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1442 : Sem (PHP 5 4) (OrbitCatalog reps) t1442 c1442 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n507)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n665)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n570)

def c1443 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1443 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1443 : Sem (PHP 5 4) (OrbitCatalog reps) t1443 c1443 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0213 (by decide +kernel) (by decide +kernel) n521)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n666)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n571)

def c1444 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,0),true),((4,3),true)}

def t1444 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1444 : Sem (PHP 5 4) (OrbitCatalog reps) t1444 c1444 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n115)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n667)
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n270)

def c1445 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1445 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1445 : Sem (PHP 5 4) (OrbitCatalog reps) t1445 c1445 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c1445 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c1446 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1446 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1446 : Sem (PHP 5 4) (OrbitCatalog reps) t1446 c1446 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n119)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n668)
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n275)

def c1447 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,0),true),((4,3),true)}

def t1447 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1447 : Sem (PHP 5 4) (OrbitCatalog reps) t1447 c1447 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n115)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n669)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n575)

def c1448 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1448 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1448 : Sem (PHP 5 4) (OrbitCatalog reps) t1448 c1448 := by
  apply sem_subhit (M := {((2,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1449 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1449 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1449 : Sem (PHP 5 4) (OrbitCatalog reps) t1449 c1449 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1450 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1450 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1450 : Sem (PHP 5 4) (OrbitCatalog reps) t1450 c1450 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1451 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1451 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1451 : Sem (PHP 5 4) (OrbitCatalog reps) t1451 c1451 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c1451 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c1452 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1452 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1452 : Sem (PHP 5 4) (OrbitCatalog reps) t1452 c1452 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1453 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1453 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1453 : Sem (PHP 5 4) (OrbitCatalog reps) t1453 c1453 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1454 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1454 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1454 : Sem (PHP 5 4) (OrbitCatalog reps) t1454 c1454 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c1454 ((1,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c1455 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1455 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1455 : Sem (PHP 5 4) (OrbitCatalog reps) t1455 c1455 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1456 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1456 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1456 : Sem (PHP 5 4) (OrbitCatalog reps) t1456 c1456 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c1456 ((1,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c1457 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1457 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1457 : Sem (PHP 5 4) (OrbitCatalog reps) t1457 c1457 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1458 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1458 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1458 : Sem (PHP 5 4) (OrbitCatalog reps) t1458 c1458 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c1458 ((0,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c1459 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1459 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1459 : Sem (PHP 5 4) (OrbitCatalog reps) t1459 c1459 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c1459 ((0,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c1460 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1460 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1460 : Sem (PHP 5 4) (OrbitCatalog reps) t1460 c1460 := by
  apply sem_subhit (M := {((2,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1461 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1461 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1461 : Sem (PHP 5 4) (OrbitCatalog reps) t1461 c1461 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1462 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1462 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1462 : Sem (PHP 5 4) (OrbitCatalog reps) t1462 c1462 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1463 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1463 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1463 : Sem (PHP 5 4) (OrbitCatalog reps) t1463 c1463 := by
  apply sem_subhit (M := {((2,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1464 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1464 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1464 : Sem (PHP 5 4) (OrbitCatalog reps) t1464 c1464 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1465 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1465 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1465 : Sem (PHP 5 4) (OrbitCatalog reps) t1465 c1465 := by
  apply sem_subhit (M := {((2,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1466 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1466 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1466 : Sem (PHP 5 4) (OrbitCatalog reps) t1466 c1466 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3210, by decide +kernel⟩
  · decide +kernel

def c1467 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1467 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1467 : Sem (PHP 5 4) (OrbitCatalog reps) t1467 c1467 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3210, by decide +kernel⟩
  · decide +kernel

def c1468 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1468 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1468 : Sem (PHP 5 4) (OrbitCatalog reps) t1468 c1468 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c1468 ((2,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false)),({((2,1),false),((4,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c1469 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1469 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1469 : Sem (PHP 5 4) (OrbitCatalog reps) t1469 c1469 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1470 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1470 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1470 : Sem (PHP 5 4) (OrbitCatalog reps) t1470 c1470 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1471 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1471 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1471 : Sem (PHP 5 4) (OrbitCatalog reps) t1471 c1471 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1472 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1472 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1472 : Sem (PHP 5 4) (OrbitCatalog reps) t1472 c1472 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c1472 ((0,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c1473 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1473 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1473 : Sem (PHP 5 4) (OrbitCatalog reps) t1473 c1473 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c1473 ((1,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c1474 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1474 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1474 : Sem (PHP 5 4) (OrbitCatalog reps) t1474 c1474 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1475 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1475 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1475 : Sem (PHP 5 4) (OrbitCatalog reps) t1475 c1475 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c1475 ((0,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c1476 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),false),((4,0),true),((4,3),true)}

def t1476 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1476 : Sem (PHP 5 4) (OrbitCatalog reps) t1476 c1476 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c1476 ((0,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c1477 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,2),false),((4,0),true),((4,3),true)}

def t1477 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1477 : Sem (PHP 5 4) (OrbitCatalog reps) t1477 c1477 := by
  apply sem_subhit (M := {((2,2),false),((3,2),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1478 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1478 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1478 : Sem (PHP 5 4) (OrbitCatalog reps) t1478 c1478 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n119)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n670)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n622)

def c1479 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1479 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1479 : Sem (PHP 5 4) (OrbitCatalog reps) t1479 c1479 := by
  apply sem_subhit (M := {((2,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1480 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1480 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1480 : Sem (PHP 5 4) (OrbitCatalog reps) t1480 c1480 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1481 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1481 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1481 : Sem (PHP 5 4) (OrbitCatalog reps) t1481 c1481 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1482 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1482 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1482 : Sem (PHP 5 4) (OrbitCatalog reps) t1482 c1482 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c1482 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c1483 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1483 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1483 : Sem (PHP 5 4) (OrbitCatalog reps) t1483 c1483 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1484 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1484 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1484 : Sem (PHP 5 4) (OrbitCatalog reps) t1484 c1484 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1485 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1485 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1485 : Sem (PHP 5 4) (OrbitCatalog reps) t1485 c1485 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c1485 ((1,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c1486 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1486 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1486 : Sem (PHP 5 4) (OrbitCatalog reps) t1486 c1486 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1487 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1487 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1487 : Sem (PHP 5 4) (OrbitCatalog reps) t1487 c1487 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c1487 ((1,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c1488 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1488 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1488 : Sem (PHP 5 4) (OrbitCatalog reps) t1488 c1488 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1489 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1489 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1489 : Sem (PHP 5 4) (OrbitCatalog reps) t1489 c1489 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c1489 ((0,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c1490 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1490 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1490 : Sem (PHP 5 4) (OrbitCatalog reps) t1490 c1490 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c1490 ((0,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c1491 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1491 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1491 : Sem (PHP 5 4) (OrbitCatalog reps) t1491 c1491 := by
  apply sem_subhit (M := {((2,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1492 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1492 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1492 : Sem (PHP 5 4) (OrbitCatalog reps) t1492 c1492 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1493 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1493 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1493 : Sem (PHP 5 4) (OrbitCatalog reps) t1493 c1493 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1494 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1494 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1494 : Sem (PHP 5 4) (OrbitCatalog reps) t1494 c1494 := by
  apply sem_subhit (M := {((2,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1495 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1495 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1495 : Sem (PHP 5 4) (OrbitCatalog reps) t1495 c1495 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1496 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1496 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1496 : Sem (PHP 5 4) (OrbitCatalog reps) t1496 c1496 := by
  apply sem_subhit (M := {((2,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1497 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1497 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1497 : Sem (PHP 5 4) (OrbitCatalog reps) t1497 c1497 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3210, by decide +kernel⟩
  · decide +kernel

def c1498 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1498 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1498 : Sem (PHP 5 4) (OrbitCatalog reps) t1498 c1498 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3210, by decide +kernel⟩
  · decide +kernel

def c1499 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1499 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1499 : Sem (PHP 5 4) (OrbitCatalog reps) t1499 c1499 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c1499 ((2,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false)),({((2,1),false),((4,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c1500 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1500 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1500 : Sem (PHP 5 4) (OrbitCatalog reps) t1500 c1500 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1501 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1501 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1501 : Sem (PHP 5 4) (OrbitCatalog reps) t1501 c1501 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1502 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1502 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1502 : Sem (PHP 5 4) (OrbitCatalog reps) t1502 c1502 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1503 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1503 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1503 : Sem (PHP 5 4) (OrbitCatalog reps) t1503 c1503 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c1503 ((0,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c1504 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1504 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1504 : Sem (PHP 5 4) (OrbitCatalog reps) t1504 c1504 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c1504 ((1,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c1505 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1505 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1505 : Sem (PHP 5 4) (OrbitCatalog reps) t1505 c1505 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1506 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1506 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1506 : Sem (PHP 5 4) (OrbitCatalog reps) t1506 c1506 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c1506 ((0,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c1507 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),false),((4,0),true),((4,3),true)}

def t1507 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1507 : Sem (PHP 5 4) (OrbitCatalog reps) t1507 c1507 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c1507 ((0,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,1),true)),({((0,1),false),((4,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c1508 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1508 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1508 : Sem (PHP 5 4) (OrbitCatalog reps) t1508 c1508 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n123)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n671)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n280)

def c1509 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1509 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1509 : Sem (PHP 5 4) (OrbitCatalog reps) t1509 c1509 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n124)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n672)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n433)

def c1510 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1510 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1510 : Sem (PHP 5 4) (OrbitCatalog reps) t1510 c1510 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n126)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n673)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n281)

def c1511 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1511 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1511 : Sem (PHP 5 4) (OrbitCatalog reps) t1511 c1511 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n127)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n674)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n434)

def c1512 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1512 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1512 : Sem (PHP 5 4) (OrbitCatalog reps) t1512 c1512 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n478)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n676)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n675)

def c1513 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1513 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1513 : Sem (PHP 5 4) (OrbitCatalog reps) t1513 c1513 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n480)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n678)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n675)

def c1514 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1514 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1514 : Sem (PHP 5 4) (OrbitCatalog reps) t1514 c1514 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n679)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n681)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n680)

def c1515 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1515 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1515 : Sem (PHP 5 4) (OrbitCatalog reps) t1515 c1515 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n679)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n700)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n696)

def c1516 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1516 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1516 : Sem (PHP 5 4) (OrbitCatalog reps) t1516 c1516 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n502)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n701)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n697)

def c1517 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1517 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1517 : Sem (PHP 5 4) (OrbitCatalog reps) t1517 c1517 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n57)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n702)
  · exact (sem_grid_rename reps p5_01423 p4_1032 (by decide +kernel) (by decide +kernel) n477)

def c1518 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1518 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1518 : Sem (PHP 5 4) (OrbitCatalog reps) t1518 c1518 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n58)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n703)
  · exact (sem_grid_rename reps p5_01423 p4_1032 (by decide +kernel) (by decide +kernel) n479)

def c1519 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1519 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1519 : Sem (PHP 5 4) (OrbitCatalog reps) t1519 c1519 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0321 (by decide +kernel) (by decide +kernel) n76)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n704)
  · exact (sem_grid_rename reps p5_10423 p4_1302 (by decide +kernel) (by decide +kernel) n478)

def c1520 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1520 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1520 : Sem (PHP 5 4) (OrbitCatalog reps) t1520 c1520 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0312 (by decide +kernel) (by decide +kernel) n123)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n705)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n480)

def c1521 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1521 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1521 : Sem (PHP 5 4) (OrbitCatalog reps) t1521 c1521 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0312 (by decide +kernel) (by decide +kernel) n124)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n706)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n482)

def c1522 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1522 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1522 : Sem (PHP 5 4) (OrbitCatalog reps) t1522 c1522 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_41023 p4_0312 (by decide +kernel) (by decide +kernel) n280)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n707)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n675)

def c1523 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1523 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1523 : Sem (PHP 5 4) (OrbitCatalog reps) t1523 c1523 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_41023 p4_0312 (by decide +kernel) (by decide +kernel) n433)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n708)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n677)

def c1524 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1524 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1524 : Sem (PHP 5 4) (OrbitCatalog reps) t1524 c1524 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0312 (by decide +kernel) (by decide +kernel) n125)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n709)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n481)

def c1525 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1525 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1525 : Sem (PHP 5 4) (OrbitCatalog reps) t1525 c1525 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0312 (by decide +kernel) (by decide +kernel) n128)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n710)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n483)

def c1526 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1526 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1526 : Sem (PHP 5 4) (OrbitCatalog reps) t1526 c1526 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_14023 p4_1302 (by decide +kernel) (by decide +kernel) n481)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n711)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n680)

def c1527 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1527 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1527 : Sem (PHP 5 4) (OrbitCatalog reps) t1527 c1527 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n99)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n712)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n682)

def c1528 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1528 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1528 : Sem (PHP 5 4) (OrbitCatalog reps) t1528 c1528 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n100)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n713)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n683)

def c1529 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1529 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1529 : Sem (PHP 5 4) (OrbitCatalog reps) t1529 c1529 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n101)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n714)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n684)

def c1530 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1530 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1530 : Sem (PHP 5 4) (OrbitCatalog reps) t1530 c1530 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n123)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n715)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n685)

def c1531 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1531 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1531 : Sem (PHP 5 4) (OrbitCatalog reps) t1531 c1531 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n124)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n716)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n686)

def c1532 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1532 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1532 : Sem (PHP 5 4) (OrbitCatalog reps) t1532 c1532 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n280)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n717)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n692)

def c1533 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1533 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1533 : Sem (PHP 5 4) (OrbitCatalog reps) t1533 c1533 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n125)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n718)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n687)

def c1534 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1534 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1534 : Sem (PHP 5 4) (OrbitCatalog reps) t1534 c1534 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n126)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n719)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n688)

def c1535 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1535 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1535 : Sem (PHP 5 4) (OrbitCatalog reps) t1535 c1535 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n127)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n720)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n689)

def c1536 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1536 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1536 : Sem (PHP 5 4) (OrbitCatalog reps) t1536 c1536 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n281)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n721)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n693)

def c1537 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1537 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1537 : Sem (PHP 5 4) (OrbitCatalog reps) t1537 c1537 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n434)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n722)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n694)

def c1538 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1538 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1538 : Sem (PHP 5 4) (OrbitCatalog reps) t1538 c1538 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n128)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n723)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n690)

def c1539 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1539 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1539 : Sem (PHP 5 4) (OrbitCatalog reps) t1539 c1539 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n129)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n724)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n691)

def c1540 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1540 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1540 : Sem (PHP 5 4) (OrbitCatalog reps) t1540 c1540 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_1302 (by decide +kernel) (by decide +kernel) n480)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n725)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n695)

def c1541 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1541 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1541 : Sem (PHP 5 4) (OrbitCatalog reps) t1541 c1541 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_1302 (by decide +kernel) (by decide +kernel) n481)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n726)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n697)

def c1542 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1542 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1542 : Sem (PHP 5 4) (OrbitCatalog reps) t1542 c1542 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_1302 (by decide +kernel) (by decide +kernel) n483)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n727)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n698)

def c1543 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t1543 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1543 : Sem (PHP 5 4) (OrbitCatalog reps) t1543 c1543 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n680)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n728)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n699)

def c1544 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1544 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1544 : Sem (PHP 5 4) (OrbitCatalog reps) t1544 c1544 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1545 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1545 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1545 : Sem (PHP 5 4) (OrbitCatalog reps) t1545 c1545 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1546 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1546 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1546 : Sem (PHP 5 4) (OrbitCatalog reps) t1546 c1546 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1547 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1547 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1547 : Sem (PHP 5 4) (OrbitCatalog reps) t1547 c1547 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1548 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1548 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1548 : Sem (PHP 5 4) (OrbitCatalog reps) t1548 c1548 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1549 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1549 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1549 : Sem (PHP 5 4) (OrbitCatalog reps) t1549 c1549 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1550 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1550 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1550 : Sem (PHP 5 4) (OrbitCatalog reps) t1550 c1550 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c1551 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1551 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1551 : Sem (PHP 5 4) (OrbitCatalog reps) t1551 c1551 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1552 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1552 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1552 : Sem (PHP 5 4) (OrbitCatalog reps) t1552 c1552 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1553 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1553 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1553 : Sem (PHP 5 4) (OrbitCatalog reps) t1553 c1553 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1554 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1554 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1554 : Sem (PHP 5 4) (OrbitCatalog reps) t1554 c1554 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1555 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1555 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1555 : Sem (PHP 5 4) (OrbitCatalog reps) t1555 c1555 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1556 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1556 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1556 : Sem (PHP 5 4) (OrbitCatalog reps) t1556 c1556 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1557 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1557 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1557 : Sem (PHP 5 4) (OrbitCatalog reps) t1557 c1557 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1558 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1558 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1558 : Sem (PHP 5 4) (OrbitCatalog reps) t1558 c1558 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1559 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1559 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1559 : Sem (PHP 5 4) (OrbitCatalog reps) t1559 c1559 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1560 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1560 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1560 : Sem (PHP 5 4) (OrbitCatalog reps) t1560 c1560 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1561 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1561 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1561 : Sem (PHP 5 4) (OrbitCatalog reps) t1561 c1561 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1562 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1562 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1562 : Sem (PHP 5 4) (OrbitCatalog reps) t1562 c1562 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c1563 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1563 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1563 : Sem (PHP 5 4) (OrbitCatalog reps) t1563 c1563 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1564 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1564 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1564 : Sem (PHP 5 4) (OrbitCatalog reps) t1564 c1564 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1565 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1565 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1565 : Sem (PHP 5 4) (OrbitCatalog reps) t1565 c1565 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1566 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,3),true)}

def t1566 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1566 : Sem (PHP 5 4) (OrbitCatalog reps) t1566 c1566 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1567 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1567 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1567 : Sem (PHP 5 4) (OrbitCatalog reps) t1567 c1567 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_43012 p4_0321 (by decide +kernel) (by decide +kernel) n125)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n734)
  · exact (sem_grid_rename reps p5_04123 p4_1302 (by decide +kernel) (by decide +kernel) n489)

#print axioms n1567

end RUPResearch.KernelCoverage

import KernelCoverageNode19

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c2464 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2464 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2464 : Sem (PHP 5 4) (OrbitCatalog reps) t2464 c2464 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32041 p4_3021 (by decide +kernel) (by decide +kernel) n1732)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1787)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1782)

def c2465 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2465 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2465 : Sem (PHP 5 4) (OrbitCatalog reps) t2465 c2465 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13042 p4_3210 (by decide +kernel) (by decide +kernel) n1369)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1788)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1783)

def c2466 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2466 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2466 : Sem (PHP 5 4) (OrbitCatalog reps) t2466 c2466 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23041 p4_3210 (by decide +kernel) (by decide +kernel) n1390)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1789)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1784)

def c2467 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2467 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2467 : Sem (PHP 5 4) (OrbitCatalog reps) t2467 c2467 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2468 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2468 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2468 : Sem (PHP 5 4) (OrbitCatalog reps) t2468 c2468 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2469 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),false),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2469 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2469 : Sem (PHP 5 4) (OrbitCatalog reps) t2469 c2469 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2470 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2470 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2470 : Sem (PHP 5 4) (OrbitCatalog reps) t2470 c2470 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2471 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),false),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2471 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2471 : Sem (PHP 5 4) (OrbitCatalog reps) t2471 c2471 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2472 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2472 : List (Fin 5 × Fin 4) := [(0,0),(0,2)]

theorem n2472 : Sem (PHP 5 4) (OrbitCatalog reps) t2472 c2472 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_3210 (by decide +kernel) (by decide +kernel) n1367)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1791)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1790)

def c2473 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2473 : List (Fin 5 × Fin 4) := [(0,0),(0,2)]

theorem n2473 : Sem (PHP 5 4) (OrbitCatalog reps) t2473 c2473 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2474 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2474 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2474 : Sem (PHP 5 4) (OrbitCatalog reps) t2474 c2474 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3210 (by decide +kernel) (by decide +kernel) n1601)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1802)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1801)

def c2475 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2475 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2475 : Sem (PHP 5 4) (OrbitCatalog reps) t2475 c2475 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32014 p4_0321 (by decide +kernel) (by decide +kernel) n1727)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1803)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1794)

def c2476 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2476 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2476 : Sem (PHP 5 4) (OrbitCatalog reps) t2476 c2476 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2310 (by decide +kernel) (by decide +kernel) n1339)
  · exact (sem_grid_rename reps p5_41230 p4_3210 (by decide +kernel) (by decide +kernel) n1793)
  · exact (sem_grid_rename reps p5_41230 p4_3210 (by decide +kernel) (by decide +kernel) n1792)

def c2477 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2477 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2477 : Sem (PHP 5 4) (OrbitCatalog reps) t2477 c2477 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_2310 (by decide +kernel) (by decide +kernel) n1378)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1804)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1795)

def c2478 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2478 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2478 : Sem (PHP 5 4) (OrbitCatalog reps) t2478 c2478 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_2310 (by decide +kernel) (by decide +kernel) n1382)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1805)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1796)

def c2479 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2479 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2479 : Sem (PHP 5 4) (OrbitCatalog reps) t2479 c2479 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32014 p4_2310 (by decide +kernel) (by decide +kernel) n1525)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1806)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1797)

def c2480 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2480 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2480 : Sem (PHP 5 4) (OrbitCatalog reps) t2480 c2480 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32014 p4_0321 (by decide +kernel) (by decide +kernel) n1733)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1807)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1798)

def c2481 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2481 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2481 : Sem (PHP 5 4) (OrbitCatalog reps) t2481 c2481 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_2310 (by decide +kernel) (by decide +kernel) n1380)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1808)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1799)

def c2482 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2482 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2482 : Sem (PHP 5 4) (OrbitCatalog reps) t2482 c2482 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_2310 (by decide +kernel) (by decide +kernel) n1393)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1809)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1800)

def c2483 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2483 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2483 : Sem (PHP 5 4) (OrbitCatalog reps) t2483 c2483 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2484 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2484 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2484 : Sem (PHP 5 4) (OrbitCatalog reps) t2484 c2484 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2485 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2485 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2485 : Sem (PHP 5 4) (OrbitCatalog reps) t2485 c2485 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_2031, by decide +kernel⟩
  · decide +kernel

def c2486 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2486 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2486 : Sem (PHP 5 4) (OrbitCatalog reps) t2486 c2486 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_2031, by decide +kernel⟩
  · decide +kernel

def c2487 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2487 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2487 : Sem (PHP 5 4) (OrbitCatalog reps) t2487 c2487 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2488 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2488 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2488 : Sem (PHP 5 4) (OrbitCatalog reps) t2488 c2488 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2489 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2489 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2489 : Sem (PHP 5 4) (OrbitCatalog reps) t2489 c2489 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2310 (by decide +kernel) (by decide +kernel) n1379)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1811)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1810)

def c2490 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2490 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2490 : Sem (PHP 5 4) (OrbitCatalog reps) t2490 c2490 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23140, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2491 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2491 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2491 : Sem (PHP 5 4) (OrbitCatalog reps) t2491 c2491 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2310 (by decide +kernel) (by decide +kernel) n1383)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1813)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1812)

def c2492 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2492 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2492 : Sem (PHP 5 4) (OrbitCatalog reps) t2492 c2492 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23140, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2493 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,3),true),((4,1),true),((4,3),true)}

def t2493 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2493 : Sem (PHP 5 4) (OrbitCatalog reps) t2493 c2493 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2310 (by decide +kernel) (by decide +kernel) n1446)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1815)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1814)

def c2494 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),false),((3,3),true),((4,1),true),((4,3),true)}

def t2494 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2494 : Sem (PHP 5 4) (OrbitCatalog reps) t2494 c2494 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c2494 ((2,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c2495 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,0),false),((3,3),true),((4,1),true),((4,3),true)}

def t2495 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2495 : Sem (PHP 5 4) (OrbitCatalog reps) t2495 c2495 := by
  apply sem_subhit (M := {((2,0),false),((3,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2496 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,3),true)}

def t2496 : List (Fin 5 × Fin 4) := [(0,0),(0,2)]

theorem n2496 : Sem (PHP 5 4) (OrbitCatalog reps) t2496 c2496 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3210 (by decide +kernel) (by decide +kernel) n1600)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1817)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1816)

def c2497 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,3),true)}

def t2497 : List (Fin 5 × Fin 4) := [(0,0),(0,2)]

theorem n2497 : Sem (PHP 5 4) (OrbitCatalog reps) t2497 c2497 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2498 : Clause (Fin 5 × Fin 4) := {((4,0),true),((4,1),true),((4,3),true)}

def t2498 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2498 : Sem (PHP 5 4) (OrbitCatalog reps) t2498 c2498 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1818)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1835)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1825)

def c2499 : Clause (Fin 5 × Fin 4) := {((2,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t2499 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2499 : Sem (PHP 5 4) (OrbitCatalog reps) t2499 c2499 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1819)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1836)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1829)

def c2500 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t2500 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2500 : Sem (PHP 5 4) (OrbitCatalog reps) t2500 c2500 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1820)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1837)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1832)

def c2501 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t2501 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2501 : Sem (PHP 5 4) (OrbitCatalog reps) t2501 c2501 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1821)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1838)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1834)

def c2502 : Clause (Fin 5 × Fin 4) := {((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t2502 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2502 : Sem (PHP 5 4) (OrbitCatalog reps) t2502 c2502 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1825)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1843)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1839)

def c2503 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t2503 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2503 : Sem (PHP 5 4) (OrbitCatalog reps) t2503 c2503 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1826)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1844)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1840)

def c2504 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t2504 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2504 : Sem (PHP 5 4) (OrbitCatalog reps) t2504 c2504 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1827)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1845)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1841)

def c2505 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t2505 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2505 : Sem (PHP 5 4) (OrbitCatalog reps) t2505 c2505 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1828)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1846)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1842)

def c2506 : Clause (Fin 5 × Fin 4) := {((3,1),false),((4,0),true),((4,1),true),((4,3),true)}

def t2506 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2506 : Sem (PHP 5 4) (OrbitCatalog reps) t2506 c2506 := by
  apply sem_redundant (l := ((4,1),true)) (by decide +kernel)
  exact php_redundant_trace c2506 ((4,1),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false))] (by decide +kernel) (by decide +kernel)

def c2507 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2507 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2507 : Sem (PHP 5 4) (OrbitCatalog reps) t2507 c2507 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n1822)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1851)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1848)

def c2508 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2508 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2508 : Sem (PHP 5 4) (OrbitCatalog reps) t2508 c2508 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1847)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1852)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1849)

def c2509 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2509 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2509 : Sem (PHP 5 4) (OrbitCatalog reps) t2509 c2509 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n1823)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1853)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1850)

def c2510 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2510 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2510 : Sem (PHP 5 4) (OrbitCatalog reps) t2510 c2510 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n1829)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1858)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1854)

def c2511 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2511 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2511 : Sem (PHP 5 4) (OrbitCatalog reps) t2511 c2511 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n1830)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1859)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1855)

def c2512 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2512 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2512 : Sem (PHP 5 4) (OrbitCatalog reps) t2512 c2512 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n1849)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1860)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1857)

def c2513 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2513 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2513 : Sem (PHP 5 4) (OrbitCatalog reps) t2513 c2513 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n1831)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1861)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1856)

def c2514 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2514 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2514 : Sem (PHP 5 4) (OrbitCatalog reps) t2514 c2514 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2515 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),false),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2515 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2515 : Sem (PHP 5 4) (OrbitCatalog reps) t2515 c2515 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2516 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),false),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2516 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2516 : Sem (PHP 5 4) (OrbitCatalog reps) t2516 c2516 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2517 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2517 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2517 : Sem (PHP 5 4) (OrbitCatalog reps) t2517 c2517 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3021 (by decide +kernel) (by decide +kernel) n1832)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1864)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1862)

def c2518 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2518 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2518 : Sem (PHP 5 4) (OrbitCatalog reps) t2518 c2518 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3021 (by decide +kernel) (by decide +kernel) n1833)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1865)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1863)

def c2519 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2519 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2519 : Sem (PHP 5 4) (OrbitCatalog reps) t2519 c2519 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2520 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2520 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2520 : Sem (PHP 5 4) (OrbitCatalog reps) t2520 c2520 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2521 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2521 : List (Fin 5 × Fin 4) := [(0,0),(0,2)]

theorem n2521 : Sem (PHP 5 4) (OrbitCatalog reps) t2521 c2521 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3021 (by decide +kernel) (by decide +kernel) n1834)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1867)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1866)

def c2522 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2522 : List (Fin 5 × Fin 4) := [(0,0),(0,2)]

theorem n2522 : Sem (PHP 5 4) (OrbitCatalog reps) t2522 c2522 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23140, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2523 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2523 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2523 : Sem (PHP 5 4) (OrbitCatalog reps) t2523 c2523 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0321 (by decide +kernel) (by decide +kernel) n1824)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1869)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1868)

def c2524 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2524 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2524 : Sem (PHP 5 4) (OrbitCatalog reps) t2524 c2524 := by
  apply sem_subhit (M := {((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01234, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2525 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2525 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2525 : Sem (PHP 5 4) (OrbitCatalog reps) t2525 c2525 := by
  apply sem_subhit (M := {((2,0),false),((3,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2526 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),true),((4,3),true)}

def t2526 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2526 : Sem (PHP 5 4) (OrbitCatalog reps) t2526 c2526 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1870)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1890)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1880)

def c2527 : Clause (Fin 5 × Fin 4) := {((2,2),true),((4,0),false),((4,1),true),((4,3),true)}

def t2527 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2527 : Sem (PHP 5 4) (OrbitCatalog reps) t2527 c2527 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1874)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1891)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1884)

def c2528 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((4,0),false),((4,1),true),((4,3),true)}

def t2528 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2528 : Sem (PHP 5 4) (OrbitCatalog reps) t2528 c2528 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1877)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1892)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1887)

def c2529 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((4,0),false),((4,1),true),((4,3),true)}

def t2529 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2529 : Sem (PHP 5 4) (OrbitCatalog reps) t2529 c2529 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1879)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1893)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1889)

def c2530 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t2530 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2530 : Sem (PHP 5 4) (OrbitCatalog reps) t2530 c2530 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0321 (by decide +kernel) (by decide +kernel) n1871)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1903)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1897)

def c2531 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t2531 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2531 : Sem (PHP 5 4) (OrbitCatalog reps) t2531 c2531 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1894)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1904)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1898)

def c2532 : Clause (Fin 5 × Fin 4) := {((1,2),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t2532 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2532 : Sem (PHP 5 4) (OrbitCatalog reps) t2532 c2532 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0321 (by decide +kernel) (by decide +kernel) n1875)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1905)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1900)

def c2533 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t2533 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2533 : Sem (PHP 5 4) (OrbitCatalog reps) t2533 c2533 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1896)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1906)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1901)

def c2534 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t2534 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2534 : Sem (PHP 5 4) (OrbitCatalog reps) t2534 c2534 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0321 (by decide +kernel) (by decide +kernel) n1878)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1907)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1902)

def c2535 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t2535 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2535 : Sem (PHP 5 4) (OrbitCatalog reps) t2535 c2535 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0321 (by decide +kernel) (by decide +kernel) n1872)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1911)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1908)

def c2536 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t2536 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2536 : Sem (PHP 5 4) (OrbitCatalog reps) t2536 c2536 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32014 p4_0321 (by decide +kernel) (by decide +kernel) n1895)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1912)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1909)

def c2537 : Clause (Fin 5 × Fin 4) := {((0,2),true),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t2537 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2537 : Sem (PHP 5 4) (OrbitCatalog reps) t2537 c2537 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_0321 (by decide +kernel) (by decide +kernel) n1876)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1913)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1910)

def c2538 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t2538 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2538 : Sem (PHP 5 4) (OrbitCatalog reps) t2538 c2538 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0321 (by decide +kernel) (by decide +kernel) n1873)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1915)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1914)

def c2539 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t2539 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2539 : Sem (PHP 5 4) (OrbitCatalog reps) t2539 c2539 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1916)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1918)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1917)

def c2540 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,3),true),((4,1),false),((4,3),true)}

def t2540 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2540 : Sem (PHP 5 4) (OrbitCatalog reps) t2540 c2540 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1939)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1941)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1940)

def c2541 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,3),true)}

def t2541 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2541 : Sem (PHP 5 4) (OrbitCatalog reps) t2541 c2541 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1114)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1943)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1919)

def c2542 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,3),true),((4,3),true)}

def t2542 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2542 : Sem (PHP 5 4) (OrbitCatalog reps) t2542 c2542 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1115)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1944)
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n1920)

def c2543 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),false),((3,3),true),((4,3),true)}

def t2543 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2543 : Sem (PHP 5 4) (OrbitCatalog reps) t2543 c2543 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n1202)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1945)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1927)

def c2544 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),false),((3,3),true),((4,3),true)}

def t2544 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2544 : Sem (PHP 5 4) (OrbitCatalog reps) t2544 c2544 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1203)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n1946)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n1928)

def c2545 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true),((3,3),true),((4,3),true)}

def t2545 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2545 : Sem (PHP 5 4) (OrbitCatalog reps) t2545 c2545 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1116)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1947)
  · exact (sem_grid_rename reps p5_03124 p4_3021 (by decide +kernel) (by decide +kernel) n1921)

def c2546 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),false),((2,3),true),((3,3),true),((4,3),true)}

def t2546 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2546 : Sem (PHP 5 4) (OrbitCatalog reps) t2546 c2546 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1204)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1948)
  · exact (sem_grid_rename reps p5_32014 p4_3021 (by decide +kernel) (by decide +kernel) n1929)

def c2547 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t2547 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2547 : Sem (PHP 5 4) (OrbitCatalog reps) t2547 c2547 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1117)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1949)
  · exact (sem_grid_rename reps p5_30124 p4_3021 (by decide +kernel) (by decide +kernel) n1922)

def c2548 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2548 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2548 : Sem (PHP 5 4) (OrbitCatalog reps) t2548 c2548 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3120 (by decide +kernel) (by decide +kernel) n1371)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n1953)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n1950)

def c2549 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2549 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2549 : Sem (PHP 5 4) (OrbitCatalog reps) t2549 c2549 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13402 p4_3120 (by decide +kernel) (by decide +kernel) n1376)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n1954)
  · exact (sem_grid_rename reps p5_01423 p4_2013 (by decide +kernel) (by decide +kernel) n1951)

def c2550 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2550 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2550 : Sem (PHP 5 4) (OrbitCatalog reps) t2550 c2550 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32410 p4_3201 (by decide +kernel) (by decide +kernel) n1737)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n1955)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n1952)

def c2551 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2551 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2551 : Sem (PHP 5 4) (OrbitCatalog reps) t2551 c2551 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2552 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2552 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2552 : Sem (PHP 5 4) (OrbitCatalog reps) t2552 c2552 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2553 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2553 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2553 : Sem (PHP 5 4) (OrbitCatalog reps) t2553 c2553 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2554 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2554 : List (Fin 5 × Fin 4) := [(0,0),(0,1)]

theorem n2554 : Sem (PHP 5 4) (OrbitCatalog reps) t2554 c2554 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3120 (by decide +kernel) (by decide +kernel) n1372)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n1957)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n1956)

def c2555 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2555 : List (Fin 5 × Fin 4) := [(0,0),(0,1)]

theorem n2555 : Sem (PHP 5 4) (OrbitCatalog reps) t2555 c2555 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2556 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2556 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2556 : Sem (PHP 5 4) (OrbitCatalog reps) t2556 c2556 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31240 p4_2310 (by decide +kernel) (by decide +kernel) n1381)
  · exact (sem_grid_rename reps p5_01243 p4_0213 (by decide +kernel) (by decide +kernel) n1959)
  · exact (sem_grid_rename reps p5_01243 p4_0213 (by decide +kernel) (by decide +kernel) n1958)

def c2557 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2557 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2557 : Sem (PHP 5 4) (OrbitCatalog reps) t2557 c2557 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2558 : Clause (Fin 5 × Fin 4) := {((4,2),true),((4,3),true)}

def t2558 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2558 : Sem (PHP 5 4) (OrbitCatalog reps) t2558 c2558 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1118)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2058)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1960)

def c2559 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,2),true),((4,3),true)}

def t2559 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2559 : Sem (PHP 5 4) (OrbitCatalog reps) t2559 c2559 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1119)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2059)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1961)

def c2560 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,2),true),((4,3),true)}

def t2560 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2560 : Sem (PHP 5 4) (OrbitCatalog reps) t2560 c2560 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1120)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2060)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1962)

def c2561 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,2),true),((4,3),true)}

def t2561 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2561 : Sem (PHP 5 4) (OrbitCatalog reps) t2561 c2561 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1121)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2061)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1963)

def c2562 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((4,2),true),((4,3),true)}

def t2562 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2562 : Sem (PHP 5 4) (OrbitCatalog reps) t2562 c2562 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1122)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2062)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1964)

def c2563 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2563 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2563 : Sem (PHP 5 4) (OrbitCatalog reps) t2563 c2563 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1123)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2063)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1965)

def c2564 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2564 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2564 : Sem (PHP 5 4) (OrbitCatalog reps) t2564 c2564 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n1209)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2064)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1982)

def c2565 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2565 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2565 : Sem (PHP 5 4) (OrbitCatalog reps) t2565 c2565 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1210)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2065)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n1983)

def c2566 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2566 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2566 : Sem (PHP 5 4) (OrbitCatalog reps) t2566 c2566 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1124)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2066)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1966)

def c2567 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2567 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2567 : Sem (PHP 5 4) (OrbitCatalog reps) t2567 c2567 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1211)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2067)
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n1984)

def c2568 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2568 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2568 : Sem (PHP 5 4) (OrbitCatalog reps) t2568 c2568 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1125)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2068)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1967)

def c2569 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,3),true),((4,2),true),((4,3),true)}

def t2569 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2569 : Sem (PHP 5 4) (OrbitCatalog reps) t2569 c2569 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1126)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2069)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1968)

def c2570 : Clause (Fin 5 × Fin 4) := {((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2570 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2570 : Sem (PHP 5 4) (OrbitCatalog reps) t2570 c2570 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1127)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2070)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1969)

def c2571 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2571 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2571 : Sem (PHP 5 4) (OrbitCatalog reps) t2571 c2571 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n1212)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2071)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n1985)

def c2572 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2572 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2572 : Sem (PHP 5 4) (OrbitCatalog reps) t2572 c2572 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3012 (by decide +kernel) (by decide +kernel) n1258)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2073)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n1995)

def c2573 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2573 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2573 : Sem (PHP 5 4) (OrbitCatalog reps) t2573 c2573 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n1278)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2075)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n1999)

def c2574 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2574 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2574 : Sem (PHP 5 4) (OrbitCatalog reps) t2574 c2574 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n1213)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n2072)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n1986)

def c2575 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2575 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2575 : Sem (PHP 5 4) (OrbitCatalog reps) t2575 c2575 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n1259)
  · exact (sem_grid_rename reps p5_12034 p4_1023 (by decide +kernel) (by decide +kernel) n2074)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n1996)

def c2576 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2576 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2576 : Sem (PHP 5 4) (OrbitCatalog reps) t2576 c2576 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n1349)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2076)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n2000)

def c2577 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2577 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2577 : Sem (PHP 5 4) (OrbitCatalog reps) t2577 c2577 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3012 (by decide +kernel) (by decide +kernel) n1515)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2077)
  · exact (sem_grid_rename reps p5_20314 p4_3012 (by decide +kernel) (by decide +kernel) n2003)

def c2578 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2578 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2578 : Sem (PHP 5 4) (OrbitCatalog reps) t2578 c2578 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3012 (by decide +kernel) (by decide +kernel) n1585)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2078)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2005)

def c2579 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2579 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2579 : Sem (PHP 5 4) (OrbitCatalog reps) t2579 c2579 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n1645)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2079)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2008)

def c2580 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2580 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2580 : Sem (PHP 5 4) (OrbitCatalog reps) t2580 c2580 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n1660)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2080)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2009)

def c2581 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2581 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2581 : Sem (PHP 5 4) (OrbitCatalog reps) t2581 c2581 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1128)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2081)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1970)

def c2582 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2582 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2582 : Sem (PHP 5 4) (OrbitCatalog reps) t2582 c2582 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n1214)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2082)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n1987)

def c2583 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2583 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2583 : Sem (PHP 5 4) (OrbitCatalog reps) t2583 c2583 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n1260)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2084)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n1997)

def c2584 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2584 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2584 : Sem (PHP 5 4) (OrbitCatalog reps) t2584 c2584 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1215)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2083)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n1988)

def c2585 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2585 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2585 : Sem (PHP 5 4) (OrbitCatalog reps) t2585 c2585 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n1350)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2085)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2001)

def c2586 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2586 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2586 : Sem (PHP 5 4) (OrbitCatalog reps) t2586 c2586 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n1516)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2086)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2004)

def c2587 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2587 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2587 : Sem (PHP 5 4) (OrbitCatalog reps) t2587 c2587 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n1586)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2087)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2006)

def c2588 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2588 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2588 : Sem (PHP 5 4) (OrbitCatalog reps) t2588 c2588 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1129)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2088)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1971)

def c2589 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2589 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2589 : Sem (PHP 5 4) (OrbitCatalog reps) t2589 c2589 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1216)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2089)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n1989)

def c2590 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2590 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2590 : Sem (PHP 5 4) (OrbitCatalog reps) t2590 c2590 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1351)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2090)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n2002)

def c2591 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2591 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2591 : Sem (PHP 5 4) (OrbitCatalog reps) t2591 c2591 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1130)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2091)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1972)

#print axioms n2591

end RUPResearch.KernelCoverage

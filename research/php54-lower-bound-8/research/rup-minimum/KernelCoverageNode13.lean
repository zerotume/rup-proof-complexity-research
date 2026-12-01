import KernelCoverageNode12

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c1568 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1568 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1568 : Sem (PHP 5 4) (OrbitCatalog reps) t1568 c1568 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0321 (by decide +kernel) (by decide +kernel) n102)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n735)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n729)

def c1569 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1569 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1569 : Sem (PHP 5 4) (OrbitCatalog reps) t1569 c1569 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0321 (by decide +kernel) (by decide +kernel) n103)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n736)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n730)

def c1570 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1570 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1570 : Sem (PHP 5 4) (OrbitCatalog reps) t1570 c1570 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0321 (by decide +kernel) (by decide +kernel) n125)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n737)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n731)

def c1571 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1571 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1571 : Sem (PHP 5 4) (OrbitCatalog reps) t1571 c1571 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n135)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n738)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n732)

def c1572 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1572 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1572 : Sem (PHP 5 4) (OrbitCatalog reps) t1572 c1572 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_1302 (by decide +kernel) (by decide +kernel) n489)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n739)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n733)

def c1573 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),false),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1573 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1573 : Sem (PHP 5 4) (OrbitCatalog reps) t1573 c1573 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1574 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),false),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1574 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1574 : Sem (PHP 5 4) (OrbitCatalog reps) t1574 c1574 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1575 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),false),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1575 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1575 : Sem (PHP 5 4) (OrbitCatalog reps) t1575 c1575 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1576 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),false),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1576 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1576 : Sem (PHP 5 4) (OrbitCatalog reps) t1576 c1576 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1577 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),false),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1577 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1577 : Sem (PHP 5 4) (OrbitCatalog reps) t1577 c1577 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1578 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,2),false),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1578 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1578 : Sem (PHP 5 4) (OrbitCatalog reps) t1578 c1578 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1579 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1579 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1579 : Sem (PHP 5 4) (OrbitCatalog reps) t1579 c1579 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0321 (by decide +kernel) (by decide +kernel) n104)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n741)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n740)

def c1580 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t1580 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1580 : Sem (PHP 5 4) (OrbitCatalog reps) t1580 c1580 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23140, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1581 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1581 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1581 : Sem (PHP 5 4) (OrbitCatalog reps) t1581 c1581 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n139)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n742)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n287)

def c1582 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1582 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1582 : Sem (PHP 5 4) (OrbitCatalog reps) t1582 c1582 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n140)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n743)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n445)

def c1583 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1583 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1583 : Sem (PHP 5 4) (OrbitCatalog reps) t1583 c1583 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n745)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n747)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n746)

def c1584 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1584 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1584 : Sem (PHP 5 4) (OrbitCatalog reps) t1584 c1584 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_1032 (by decide +kernel) (by decide +kernel) n746)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n749)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n748)

def c1585 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1585 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1585 : Sem (PHP 5 4) (OrbitCatalog reps) t1585 c1585 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n745)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n767)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n764)

def c1586 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1586 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1586 : Sem (PHP 5 4) (OrbitCatalog reps) t1586 c1586 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_1032 (by decide +kernel) (by decide +kernel) n746)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n768)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n765)

def c1587 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1587 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1587 : Sem (PHP 5 4) (OrbitCatalog reps) t1587 c1587 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n750)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n769)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n766)

def c1588 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1588 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1588 : Sem (PHP 5 4) (OrbitCatalog reps) t1588 c1588 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n59)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n770)
  · exact (sem_grid_rename reps p5_01423 p4_1032 (by decide +kernel) (by decide +kernel) n498)

def c1589 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1589 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1589 : Sem (PHP 5 4) (OrbitCatalog reps) t1589 c1589 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n60)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n771)
  · exact (sem_grid_rename reps p5_01423 p4_1032 (by decide +kernel) (by decide +kernel) n501)

def c1590 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1590 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1590 : Sem (PHP 5 4) (OrbitCatalog reps) t1590 c1590 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n61)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n772)
  · exact (sem_grid_rename reps p5_01423 p4_1032 (by decide +kernel) (by decide +kernel) n503)

def c1591 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1591 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1591 : Sem (PHP 5 4) (OrbitCatalog reps) t1591 c1591 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0321 (by decide +kernel) (by decide +kernel) n77)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n773)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n499)

def c1592 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1592 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1592 : Sem (PHP 5 4) (OrbitCatalog reps) t1592 c1592 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0321 (by decide +kernel) (by decide +kernel) n78)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n774)
  · exact (sem_grid_rename reps p5_10423 p4_1302 (by decide +kernel) (by decide +kernel) n502)

def c1593 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1593 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1593 : Sem (PHP 5 4) (OrbitCatalog reps) t1593 c1593 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_42301 p4_0321 (by decide +kernel) (by decide +kernel) n252)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n775)
  · exact (sem_grid_rename reps p5_03412 p4_1032 (by decide +kernel) (by decide +kernel) n679)

def c1594 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1594 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1594 : Sem (PHP 5 4) (OrbitCatalog reps) t1594 c1594 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_0321 (by decide +kernel) (by decide +kernel) n87)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n776)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n500)

def c1595 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1595 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1595 : Sem (PHP 5 4) (OrbitCatalog reps) t1595 c1595 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04312 p4_0321 (by decide +kernel) (by decide +kernel) n126)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n777)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n504)

def c1596 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1596 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1596 : Sem (PHP 5 4) (OrbitCatalog reps) t1596 c1596 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04312 p4_0321 (by decide +kernel) (by decide +kernel) n127)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n778)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n506)

def c1597 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1597 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1597 : Sem (PHP 5 4) (OrbitCatalog reps) t1597 c1597 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_43201 p4_0321 (by decide +kernel) (by decide +kernel) n281)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n779)
  · exact (sem_grid_rename reps p5_30412 p4_1302 (by decide +kernel) (by decide +kernel) n680)

def c1598 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1598 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1598 : Sem (PHP 5 4) (OrbitCatalog reps) t1598 c1598 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_43201 p4_0321 (by decide +kernel) (by decide +kernel) n434)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n780)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n744)

def c1599 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1599 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1599 : Sem (PHP 5 4) (OrbitCatalog reps) t1599 c1599 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_24301 p4_0321 (by decide +kernel) (by decide +kernel) n135)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n781)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n505)

def c1600 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1600 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1600 : Sem (PHP 5 4) (OrbitCatalog reps) t1600 c1600 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0312 (by decide +kernel) (by decide +kernel) n141)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n782)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n507)

def c1601 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1601 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1601 : Sem (PHP 5 4) (OrbitCatalog reps) t1601 c1601 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_14023 p4_1302 (by decide +kernel) (by decide +kernel) n505)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n783)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n748)

def c1602 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1602 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1602 : Sem (PHP 5 4) (OrbitCatalog reps) t1602 c1602 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_1302 (by decide +kernel) (by decide +kernel) n746)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n784)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n750)

def c1603 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1603 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1603 : Sem (PHP 5 4) (OrbitCatalog reps) t1603 c1603 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n105)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n785)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n751)

def c1604 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1604 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1604 : Sem (PHP 5 4) (OrbitCatalog reps) t1604 c1604 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n106)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n786)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n752)

def c1605 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1605 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1605 : Sem (PHP 5 4) (OrbitCatalog reps) t1605 c1605 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n107)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n787)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n753)

def c1606 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1606 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1606 : Sem (PHP 5 4) (OrbitCatalog reps) t1606 c1606 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0321 (by decide +kernel) (by decide +kernel) n126)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n788)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n754)

def c1607 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1607 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1607 : Sem (PHP 5 4) (OrbitCatalog reps) t1607 c1607 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0321 (by decide +kernel) (by decide +kernel) n127)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n789)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n755)

def c1608 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1608 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1608 : Sem (PHP 5 4) (OrbitCatalog reps) t1608 c1608 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_42301 p4_0321 (by decide +kernel) (by decide +kernel) n281)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n790)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n761)

def c1609 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1609 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1609 : Sem (PHP 5 4) (OrbitCatalog reps) t1609 c1609 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_0321 (by decide +kernel) (by decide +kernel) n135)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n791)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n756)

def c1610 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1610 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1610 : Sem (PHP 5 4) (OrbitCatalog reps) t1610 c1610 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n139)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n792)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n757)

def c1611 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1611 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1611 : Sem (PHP 5 4) (OrbitCatalog reps) t1611 c1611 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n140)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n793)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n758)

def c1612 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1612 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1612 : Sem (PHP 5 4) (OrbitCatalog reps) t1612 c1612 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n287)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n794)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n762)

def c1613 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1613 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1613 : Sem (PHP 5 4) (OrbitCatalog reps) t1613 c1613 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n445)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n795)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n763)

def c1614 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1614 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1614 : Sem (PHP 5 4) (OrbitCatalog reps) t1614 c1614 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n141)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n796)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n759)

def c1615 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1615 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1615 : Sem (PHP 5 4) (OrbitCatalog reps) t1615 c1615 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n142)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n797)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n760)

def c1616 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1616 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1616 : Sem (PHP 5 4) (OrbitCatalog reps) t1616 c1616 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n748)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n798)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n766)

def c1617 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1617 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1617 : Sem (PHP 5 4) (OrbitCatalog reps) t1617 c1617 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1618 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1618 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1618 : Sem (PHP 5 4) (OrbitCatalog reps) t1618 c1618 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1619 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1619 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1619 : Sem (PHP 5 4) (OrbitCatalog reps) t1619 c1619 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1620 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1620 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1620 : Sem (PHP 5 4) (OrbitCatalog reps) t1620 c1620 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1621 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1621 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1621 : Sem (PHP 5 4) (OrbitCatalog reps) t1621 c1621 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1622 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1622 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1622 : Sem (PHP 5 4) (OrbitCatalog reps) t1622 c1622 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1623 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1623 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1623 : Sem (PHP 5 4) (OrbitCatalog reps) t1623 c1623 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1624 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1624 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1624 : Sem (PHP 5 4) (OrbitCatalog reps) t1624 c1624 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1625 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1625 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1625 : Sem (PHP 5 4) (OrbitCatalog reps) t1625 c1625 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1626 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1626 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1626 : Sem (PHP 5 4) (OrbitCatalog reps) t1626 c1626 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1627 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1627 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1627 : Sem (PHP 5 4) (OrbitCatalog reps) t1627 c1627 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c1628 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1628 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1628 : Sem (PHP 5 4) (OrbitCatalog reps) t1628 c1628 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1629 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1629 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1629 : Sem (PHP 5 4) (OrbitCatalog reps) t1629 c1629 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1630 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1630 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1630 : Sem (PHP 5 4) (OrbitCatalog reps) t1630 c1630 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1631 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1631 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1631 : Sem (PHP 5 4) (OrbitCatalog reps) t1631 c1631 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1632 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1632 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1632 : Sem (PHP 5 4) (OrbitCatalog reps) t1632 c1632 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1633 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1633 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1633 : Sem (PHP 5 4) (OrbitCatalog reps) t1633 c1633 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1634 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1634 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1634 : Sem (PHP 5 4) (OrbitCatalog reps) t1634 c1634 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1635 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1635 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1635 : Sem (PHP 5 4) (OrbitCatalog reps) t1635 c1635 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1636 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1636 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1636 : Sem (PHP 5 4) (OrbitCatalog reps) t1636 c1636 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1637 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1637 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1637 : Sem (PHP 5 4) (OrbitCatalog reps) t1637 c1637 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1638 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1638 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1638 : Sem (PHP 5 4) (OrbitCatalog reps) t1638 c1638 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1639 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1639 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1639 : Sem (PHP 5 4) (OrbitCatalog reps) t1639 c1639 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1640 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1640 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1640 : Sem (PHP 5 4) (OrbitCatalog reps) t1640 c1640 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1641 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1641 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1641 : Sem (PHP 5 4) (OrbitCatalog reps) t1641 c1641 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c1642 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1642 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1642 : Sem (PHP 5 4) (OrbitCatalog reps) t1642 c1642 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1643 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1643 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1643 : Sem (PHP 5 4) (OrbitCatalog reps) t1643 c1643 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1644 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1644 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1644 : Sem (PHP 5 4) (OrbitCatalog reps) t1644 c1644 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1645 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1645 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1645 : Sem (PHP 5 4) (OrbitCatalog reps) t1645 c1645 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3120 (by decide +kernel) (by decide +kernel) n746)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n804)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n803)

def c1646 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1646 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1646 : Sem (PHP 5 4) (OrbitCatalog reps) t1646 c1646 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0321 (by decide +kernel) (by decide +kernel) n62)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n805)
  · exact (sem_grid_rename reps p5_04123 p4_1032 (by decide +kernel) (by decide +kernel) n512)

def c1647 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1647 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1647 : Sem (PHP 5 4) (OrbitCatalog reps) t1647 c1647 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_43012 p4_0321 (by decide +kernel) (by decide +kernel) n128)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n806)
  · exact (sem_grid_rename reps p5_04123 p4_1302 (by decide +kernel) (by decide +kernel) n513)

def c1648 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1648 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1648 : Sem (PHP 5 4) (OrbitCatalog reps) t1648 c1648 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0321 (by decide +kernel) (by decide +kernel) n108)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n807)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n799)

def c1649 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1649 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1649 : Sem (PHP 5 4) (OrbitCatalog reps) t1649 c1649 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0321 (by decide +kernel) (by decide +kernel) n109)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n808)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n800)

def c1650 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1650 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1650 : Sem (PHP 5 4) (OrbitCatalog reps) t1650 c1650 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0321 (by decide +kernel) (by decide +kernel) n128)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n809)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n801)

def c1651 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1651 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1651 : Sem (PHP 5 4) (OrbitCatalog reps) t1651 c1651 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0321 (by decide +kernel) (by decide +kernel) n141)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n810)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n802)

def c1652 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1652 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1652 : Sem (PHP 5 4) (OrbitCatalog reps) t1652 c1652 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1653 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1653 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1653 : Sem (PHP 5 4) (OrbitCatalog reps) t1653 c1653 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1654 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1654 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1654 : Sem (PHP 5 4) (OrbitCatalog reps) t1654 c1654 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1655 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1655 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1655 : Sem (PHP 5 4) (OrbitCatalog reps) t1655 c1655 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1656 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1656 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1656 : Sem (PHP 5 4) (OrbitCatalog reps) t1656 c1656 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1657 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1657 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1657 : Sem (PHP 5 4) (OrbitCatalog reps) t1657 c1657 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1658 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1658 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1658 : Sem (PHP 5 4) (OrbitCatalog reps) t1658 c1658 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0321 (by decide +kernel) (by decide +kernel) n110)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n812)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n811)

def c1659 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1659 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1659 : Sem (PHP 5 4) (OrbitCatalog reps) t1659 c1659 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1660 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1660 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1660 : Sem (PHP 5 4) (OrbitCatalog reps) t1660 c1660 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_1032 (by decide +kernel) (by decide +kernel) n750)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n818)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n817)

def c1661 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1661 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1661 : Sem (PHP 5 4) (OrbitCatalog reps) t1661 c1661 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0321 (by decide +kernel) (by decide +kernel) n63)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n819)
  · exact (sem_grid_rename reps p5_04123 p4_1032 (by decide +kernel) (by decide +kernel) n518)

def c1662 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1662 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1662 : Sem (PHP 5 4) (OrbitCatalog reps) t1662 c1662 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0321 (by decide +kernel) (by decide +kernel) n64)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n820)
  · exact (sem_grid_rename reps p5_04123 p4_1032 (by decide +kernel) (by decide +kernel) n520)

def c1663 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1663 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1663 : Sem (PHP 5 4) (OrbitCatalog reps) t1663 c1663 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0321 (by decide +kernel) (by decide +kernel) n79)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n821)
  · exact (sem_grid_rename reps p5_04123 p4_1302 (by decide +kernel) (by decide +kernel) n519)

def c1664 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1664 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1664 : Sem (PHP 5 4) (OrbitCatalog reps) t1664 c1664 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_43012 p4_0321 (by decide +kernel) (by decide +kernel) n129)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n822)
  · exact (sem_grid_rename reps p5_04123 p4_1302 (by decide +kernel) (by decide +kernel) n521)

def c1665 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1665 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1665 : Sem (PHP 5 4) (OrbitCatalog reps) t1665 c1665 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0321 (by decide +kernel) (by decide +kernel) n111)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n823)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n813)

def c1666 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1666 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1666 : Sem (PHP 5 4) (OrbitCatalog reps) t1666 c1666 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0321 (by decide +kernel) (by decide +kernel) n112)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n824)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n814)

def c1667 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1667 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1667 : Sem (PHP 5 4) (OrbitCatalog reps) t1667 c1667 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0321 (by decide +kernel) (by decide +kernel) n129)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n825)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n815)

def c1668 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1668 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1668 : Sem (PHP 5 4) (OrbitCatalog reps) t1668 c1668 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0321 (by decide +kernel) (by decide +kernel) n142)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n826)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n816)

def c1669 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1669 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1669 : Sem (PHP 5 4) (OrbitCatalog reps) t1669 c1669 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1670 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1670 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1670 : Sem (PHP 5 4) (OrbitCatalog reps) t1670 c1670 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1671 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1671 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1671 : Sem (PHP 5 4) (OrbitCatalog reps) t1671 c1671 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1672 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1672 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1672 : Sem (PHP 5 4) (OrbitCatalog reps) t1672 c1672 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1673 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1673 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1673 : Sem (PHP 5 4) (OrbitCatalog reps) t1673 c1673 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1674 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1674 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1674 : Sem (PHP 5 4) (OrbitCatalog reps) t1674 c1674 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1675 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1675 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1675 : Sem (PHP 5 4) (OrbitCatalog reps) t1675 c1675 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1676 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1676 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1676 : Sem (PHP 5 4) (OrbitCatalog reps) t1676 c1676 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1677 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1677 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1677 : Sem (PHP 5 4) (OrbitCatalog reps) t1677 c1677 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0321 (by decide +kernel) (by decide +kernel) n113)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n828)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n827)

def c1678 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1678 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1678 : Sem (PHP 5 4) (OrbitCatalog reps) t1678 c1678 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_1203, by decide +kernel⟩
  · decide +kernel

def c1679 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1679 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1679 : Sem (PHP 5 4) (OrbitCatalog reps) t1679 c1679 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0321 (by decide +kernel) (by decide +kernel) n65)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n830)
  · exact (sem_grid_rename reps p5_40123 p4_1032 (by decide +kernel) (by decide +kernel) n524)

def c1680 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1680 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1680 : Sem (PHP 5 4) (OrbitCatalog reps) t1680 c1680 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0321 (by decide +kernel) (by decide +kernel) n114)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n831)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n829)

def c1681 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1681 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1681 : Sem (PHP 5 4) (OrbitCatalog reps) t1681 c1681 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1682 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t1682 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1682 : Sem (PHP 5 4) (OrbitCatalog reps) t1682 c1682 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1683 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,0),false),((4,3),true)}

def t1683 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1683 : Sem (PHP 5 4) (OrbitCatalog reps) t1683 c1683 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_0321 (by decide +kernel) (by decide +kernel) n66)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n832)
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n575)

def c1684 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,0),false),((4,3),true)}

def t1684 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1684 : Sem (PHP 5 4) (OrbitCatalog reps) t1684 c1684 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_0321 (by decide +kernel) (by decide +kernel) n80)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n833)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n576)

def c1685 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,2),true),((4,0),false),((4,3),true)}

def t1685 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1685 : Sem (PHP 5 4) (OrbitCatalog reps) t1685 c1685 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04231 p4_0321 (by decide +kernel) (by decide +kernel) n253)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n834)
  · exact (sem_grid_rename reps p5_01342 p4_1032 (by decide +kernel) (by decide +kernel) n702)

def c1686 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,0),false),((4,3),true)}

def t1686 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1686 : Sem (PHP 5 4) (OrbitCatalog reps) t1686 c1686 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_0321 (by decide +kernel) (by decide +kernel) n88)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n835)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n577)

def c1687 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,2),true),((4,0),false),((4,3),true)}

def t1687 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1687 : Sem (PHP 5 4) (OrbitCatalog reps) t1687 c1687 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_41230 p4_0321 (by decide +kernel) (by decide +kernel) n258)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n836)
  · exact (sem_grid_rename reps p5_30142 p4_1302 (by decide +kernel) (by decide +kernel) n703)

def c1688 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((4,0),false),((4,3),true)}

def t1688 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1688 : Sem (PHP 5 4) (OrbitCatalog reps) t1688 c1688 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_0321 (by decide +kernel) (by decide +kernel) n93)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n837)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n578)

def c1689 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,0),false),((4,3),true)}

def t1689 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1689 : Sem (PHP 5 4) (OrbitCatalog reps) t1689 c1689 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n160)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n838)
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n297)

def c1690 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),false),((4,0),false),((4,3),true)}

def t1690 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1690 : Sem (PHP 5 4) (OrbitCatalog reps) t1690 c1690 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c1690 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c1691 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),false),((4,0),false),((4,3),true)}

def t1691 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1691 : Sem (PHP 5 4) (OrbitCatalog reps) t1691 c1691 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n832)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n839)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n833)

def c1692 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),true),((3,2),false),((4,0),false),((4,3),true)}

def t1692 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1692 : Sem (PHP 5 4) (OrbitCatalog reps) t1692 c1692 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c1692 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c1693 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,0),false),((4,3),true)}

def t1693 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1693 : Sem (PHP 5 4) (OrbitCatalog reps) t1693 c1693 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n160)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n840)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n832)

def c1694 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),false),((4,0),false),((4,3),true)}

def t1694 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1694 : Sem (PHP 5 4) (OrbitCatalog reps) t1694 c1694 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c1694 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c1695 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,2),false),((4,0),false),((4,3),true)}

def t1695 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1695 : Sem (PHP 5 4) (OrbitCatalog reps) t1695 c1695 := by
  apply sem_subhit (M := {((1,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02134, p4_3021, by decide +kernel⟩
  · decide +kernel

#print axioms n1695

end RUPResearch.KernelCoverage

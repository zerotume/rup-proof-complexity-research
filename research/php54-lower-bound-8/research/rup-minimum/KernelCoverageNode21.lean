import KernelCoverageNode20

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c2592 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2592 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2592 : Sem (PHP 5 4) (OrbitCatalog reps) t2592 c2592 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3102 (by decide +kernel) (by decide +kernel) n1412)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2092)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2010)

def c2593 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2593 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2593 : Sem (PHP 5 4) (OrbitCatalog reps) t2593 c2593 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3102 (by decide +kernel) (by decide +kernel) n1415)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2093)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2011)

def c2594 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2594 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2594 : Sem (PHP 5 4) (OrbitCatalog reps) t2594 c2594 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3102 (by decide +kernel) (by decide +kernel) n1417)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2094)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2012)

def c2595 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2595 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2595 : Sem (PHP 5 4) (OrbitCatalog reps) t2595 c2595 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3102 (by decide +kernel) (by decide +kernel) n1413)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2095)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2013)

def c2596 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2596 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2596 : Sem (PHP 5 4) (OrbitCatalog reps) t2596 c2596 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10423 p4_3102 (by decide +kernel) (by decide +kernel) n1416)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2096)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2014)

def c2597 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2597 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2597 : Sem (PHP 5 4) (OrbitCatalog reps) t2597 c2597 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3102 (by decide +kernel) (by decide +kernel) n1414)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2097)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2015)

def c2598 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2598 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2598 : Sem (PHP 5 4) (OrbitCatalog reps) t2598 c2598 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3102 (by decide +kernel) (by decide +kernel) n1418)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n2098)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n2016)

def c2599 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2599 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2599 : Sem (PHP 5 4) (OrbitCatalog reps) t2599 c2599 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3102 (by decide +kernel) (by decide +kernel) n1419)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n2099)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n2017)

def c2600 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2600 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2600 : Sem (PHP 5 4) (OrbitCatalog reps) t2600 c2600 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1131)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2100)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1973)

def c2601 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2601 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2601 : Sem (PHP 5 4) (OrbitCatalog reps) t2601 c2601 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1217)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2101)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n1990)

def c2602 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2602 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2602 : Sem (PHP 5 4) (OrbitCatalog reps) t2602 c2602 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1132)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2102)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1974)

def c2603 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2603 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2603 : Sem (PHP 5 4) (OrbitCatalog reps) t2603 c2603 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3102 (by decide +kernel) (by decide +kernel) n1420)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2103)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2018)

def c2604 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2604 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2604 : Sem (PHP 5 4) (OrbitCatalog reps) t2604 c2604 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3102 (by decide +kernel) (by decide +kernel) n1538)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2105)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2033)

def c2605 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2605 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2605 : Sem (PHP 5 4) (OrbitCatalog reps) t2605 c2605 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3102 (by decide +kernel) (by decide +kernel) n1422)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2104)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2019)

def c2606 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2606 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2606 : Sem (PHP 5 4) (OrbitCatalog reps) t2606 c2606 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3102 (by decide +kernel) (by decide +kernel) n1421)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2106)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2020)

def c2607 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2607 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2607 : Sem (PHP 5 4) (OrbitCatalog reps) t2607 c2607 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3102 (by decide +kernel) (by decide +kernel) n1423)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2107)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n2021)

def c2608 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2608 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2608 : Sem (PHP 5 4) (OrbitCatalog reps) t2608 c2608 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3102 (by decide +kernel) (by decide +kernel) n1424)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2108)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n2022)

def c2609 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2609 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2609 : Sem (PHP 5 4) (OrbitCatalog reps) t2609 c2609 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3201 (by decide +kernel) (by decide +kernel) n1749)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2114)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2038)

def c2610 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2610 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2610 : Sem (PHP 5 4) (OrbitCatalog reps) t2610 c2610 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13402 p4_3201 (by decide +kernel) (by decide +kernel) n1754)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2115)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2039)

def c2611 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2611 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2611 : Sem (PHP 5 4) (OrbitCatalog reps) t2611 c2611 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3201 (by decide +kernel) (by decide +kernel) n1750)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2116)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2040)

def c2612 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2612 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2612 : Sem (PHP 5 4) (OrbitCatalog reps) t2612 c2612 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02413 p4_3120 (by decide +kernel) (by decide +kernel) n1436)
  · exact (sem_grid_rename reps p5_02134 p4_1032 (by decide +kernel) (by decide +kernel) n2109)
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n2023)

def c2613 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2613 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2613 : Sem (PHP 5 4) (OrbitCatalog reps) t2613 c2613 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31402 p4_3120 (by decide +kernel) (by decide +kernel) n1542)
  · exact (sem_grid_rename reps p5_02134 p4_1032 (by decide +kernel) (by decide +kernel) n2110)
  · exact (sem_grid_rename reps p5_20314 p4_3021 (by decide +kernel) (by decide +kernel) n2034)

def c2614 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2614 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2614 : Sem (PHP 5 4) (OrbitCatalog reps) t2614 c2614 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3021 (by decide +kernel) (by decide +kernel) n1721)
  · exact (sem_grid_rename reps p5_02134 p4_1032 (by decide +kernel) (by decide +kernel) n2111)
  · exact (sem_grid_rename reps p5_02134 p4_2031 (by decide +kernel) (by decide +kernel) n2036)

def c2615 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2615 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2615 : Sem (PHP 5 4) (OrbitCatalog reps) t2615 c2615 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02413 p4_3120 (by decide +kernel) (by decide +kernel) n1437)
  · exact (sem_grid_rename reps p5_12034 p4_1032 (by decide +kernel) (by decide +kernel) n2112)
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n2024)

def c2616 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2616 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2616 : Sem (PHP 5 4) (OrbitCatalog reps) t2616 c2616 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31402 p4_3201 (by decide +kernel) (by decide +kernel) n1759)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2117)
  · exact (sem_grid_rename reps p5_10324 p4_2013 (by decide +kernel) (by decide +kernel) n2041)

def c2617 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2617 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2617 : Sem (PHP 5 4) (OrbitCatalog reps) t2617 c2617 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12403 p4_3120 (by decide +kernel) (by decide +kernel) n1442)
  · exact (sem_grid_rename reps p5_12034 p4_1032 (by decide +kernel) (by decide +kernel) n2113)
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n2025)

def c2618 : Clause (Fin 5 × Fin 4) := {((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2618 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2618 : Sem (PHP 5 4) (OrbitCatalog reps) t2618 c2618 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1133)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2118)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1975)

def c2619 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2619 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2619 : Sem (PHP 5 4) (OrbitCatalog reps) t2619 c2619 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n1218)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2119)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n1991)

def c2620 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2620 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2620 : Sem (PHP 5 4) (OrbitCatalog reps) t2620 c2620 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n1261)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2121)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n1998)

def c2621 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2621 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2621 : Sem (PHP 5 4) (OrbitCatalog reps) t2621 c2621 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1219)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2120)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n1992)

def c2622 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2622 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2622 : Sem (PHP 5 4) (OrbitCatalog reps) t2622 c2622 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n1587)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2122)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2007)

def c2623 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2623 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2623 : Sem (PHP 5 4) (OrbitCatalog reps) t2623 c2623 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1134)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2123)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1976)

def c2624 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2624 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2624 : Sem (PHP 5 4) (OrbitCatalog reps) t2624 c2624 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1220)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2124)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n1993)

def c2625 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2625 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2625 : Sem (PHP 5 4) (OrbitCatalog reps) t2625 c2625 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1135)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2125)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1977)

def c2626 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2626 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2626 : Sem (PHP 5 4) (OrbitCatalog reps) t2626 c2626 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3102 (by decide +kernel) (by decide +kernel) n1425)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2126)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2026)

def c2627 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2627 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2627 : Sem (PHP 5 4) (OrbitCatalog reps) t2627 c2627 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3102 (by decide +kernel) (by decide +kernel) n1539)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2128)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2035)

def c2628 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2628 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2628 : Sem (PHP 5 4) (OrbitCatalog reps) t2628 c2628 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3102 (by decide +kernel) (by decide +kernel) n1427)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2127)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2027)

def c2629 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2629 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2629 : Sem (PHP 5 4) (OrbitCatalog reps) t2629 c2629 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3102 (by decide +kernel) (by decide +kernel) n1426)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2129)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2028)

def c2630 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2630 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2630 : Sem (PHP 5 4) (OrbitCatalog reps) t2630 c2630 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3102 (by decide +kernel) (by decide +kernel) n1615)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2131)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2037)

def c2631 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2631 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2631 : Sem (PHP 5 4) (OrbitCatalog reps) t2631 c2631 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3102 (by decide +kernel) (by decide +kernel) n1428)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2130)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n2029)

def c2632 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2632 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2632 : Sem (PHP 5 4) (OrbitCatalog reps) t2632 c2632 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1136)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2132)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1978)

def c2633 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2633 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2633 : Sem (PHP 5 4) (OrbitCatalog reps) t2633 c2633 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3102 (by decide +kernel) (by decide +kernel) n1429)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2133)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n2030)

def c2634 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2634 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2634 : Sem (PHP 5 4) (OrbitCatalog reps) t2634 c2634 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3201 (by decide +kernel) (by decide +kernel) n1751)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2135)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2042)

def c2635 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2635 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2635 : Sem (PHP 5 4) (OrbitCatalog reps) t2635 c2635 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_24013 p4_3120 (by decide +kernel) (by decide +kernel) n1438)
  · exact (sem_grid_rename reps p5_10234 p4_1032 (by decide +kernel) (by decide +kernel) n2134)
  · exact (sem_grid_rename reps p5_03124 p4_3021 (by decide +kernel) (by decide +kernel) n2031)

def c2636 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2636 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2636 : Sem (PHP 5 4) (OrbitCatalog reps) t2636 c2636 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1137)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2136)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1979)

def c2637 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2637 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2637 : Sem (PHP 5 4) (OrbitCatalog reps) t2637 c2637 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1221)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2137)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n1994)

def c2638 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2638 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2638 : Sem (PHP 5 4) (OrbitCatalog reps) t2638 c2638 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1138)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2138)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1980)

def c2639 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2639 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2639 : Sem (PHP 5 4) (OrbitCatalog reps) t2639 c2639 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3102 (by decide +kernel) (by decide +kernel) n1430)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2139)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n2032)

def c2640 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2640 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2640 : Sem (PHP 5 4) (OrbitCatalog reps) t2640 c2640 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1139)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2140)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1981)

def c2641 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2641 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2641 : Sem (PHP 5 4) (OrbitCatalog reps) t2641 c2641 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3201 (by decide +kernel) (by decide +kernel) n1839)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2141)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2043)

def c2642 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2642 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2642 : Sem (PHP 5 4) (OrbitCatalog reps) t2642 c2642 := by
  apply sem_subhit (M := {((2,2),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01243, p4_1032, by decide +kernel⟩
  · decide +kernel

def c2643 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2643 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2643 : Sem (PHP 5 4) (OrbitCatalog reps) t2643 c2643 := by
  apply sem_subhit (M := {((1,2),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_02143, p4_1032, by decide +kernel⟩
  · decide +kernel

def c2644 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2644 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2644 : Sem (PHP 5 4) (OrbitCatalog reps) t2644 c2644 := by
  apply sem_subhit (M := {((0,2),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_12043, p4_1032, by decide +kernel⟩
  · decide +kernel

def c2645 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2645 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2645 : Sem (PHP 5 4) (OrbitCatalog reps) t2645 c2645 := by
  apply sem_subhit (M := {((1,2),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_02143, p4_1032, by decide +kernel⟩
  · decide +kernel

def c2646 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,3),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2646 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2646 : Sem (PHP 5 4) (OrbitCatalog reps) t2646 c2646 := by
  apply sem_subhit (M := {((1,2),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_02143, p4_1032, by decide +kernel⟩
  · decide +kernel

def c2647 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)}

def t2647 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2647 : Sem (PHP 5 4) (OrbitCatalog reps) t2647 c2647 := by
  apply sem_subhit (M := {((0,2),true),((3,0),true),((3,2),true),((3,3),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_12043, p4_1032, by decide +kernel⟩
  · decide +kernel

def c2648 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,2),false),((4,3),true)}

def t2648 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2648 : Sem (PHP 5 4) (OrbitCatalog reps) t2648 c2648 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1140)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2142)
  · exact (sem_grid_rename reps p5_01243 p4_3021 (by decide +kernel) (by decide +kernel) n1923)

def c2649 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,3),true),((4,2),false),((4,3),true)}

def t2649 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2649 : Sem (PHP 5 4) (OrbitCatalog reps) t2649 c2649 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n1222)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2143)
  · exact (sem_grid_rename reps p5_01342 p4_3021 (by decide +kernel) (by decide +kernel) n1930)

def c2650 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,3),true),((4,2),false),((4,3),true)}

def t2650 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2650 : Sem (PHP 5 4) (OrbitCatalog reps) t2650 c2650 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3012 (by decide +kernel) (by decide +kernel) n1262)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2145)
  · exact (sem_grid_rename reps p5_02341 p4_3021 (by decide +kernel) (by decide +kernel) n1935)

def c2651 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,3),true),((4,2),false),((4,3),true)}

def t2651 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2651 : Sem (PHP 5 4) (OrbitCatalog reps) t2651 c2651 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n1279)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2147)
  · exact (sem_grid_rename reps p5_12340 p4_3021 (by decide +kernel) (by decide +kernel) n1938)

def c2652 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,3),true),((4,2),false),((4,3),true)}

def t2652 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2652 : Sem (PHP 5 4) (OrbitCatalog reps) t2652 c2652 := by
  apply sem_subhit (M := {((2,0),false),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01342, p4_1023, by decide +kernel⟩
  · decide +kernel

def c2653 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,3),true),((4,2),false),((4,3),true)}

def t2653 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2653 : Sem (PHP 5 4) (OrbitCatalog reps) t2653 c2653 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n1223)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n2144)
  · exact (sem_grid_rename reps p5_03142 p4_3021 (by decide +kernel) (by decide +kernel) n1931)

def c2654 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,3),true),((4,2),false),((4,3),true)}

def t2654 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2654 : Sem (PHP 5 4) (OrbitCatalog reps) t2654 c2654 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n1263)
  · exact (sem_grid_rename reps p5_12034 p4_1023 (by decide +kernel) (by decide +kernel) n2146)
  · exact (sem_grid_rename reps p5_23041 p4_3021 (by decide +kernel) (by decide +kernel) n1936)

def c2655 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((3,3),true),((4,2),false),((4,3),true)}

def t2655 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2655 : Sem (PHP 5 4) (OrbitCatalog reps) t2655 c2655 := by
  apply sem_subhit (M := {((2,0),false),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01342, p4_1023, by decide +kernel⟩
  · decide +kernel

def c2656 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2656 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2656 : Sem (PHP 5 4) (OrbitCatalog reps) t2656 c2656 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1141)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2148)
  · exact (sem_grid_rename reps p5_01243 p4_3021 (by decide +kernel) (by decide +kernel) n1924)

def c2657 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2657 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2657 : Sem (PHP 5 4) (OrbitCatalog reps) t2657 c2657 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n1224)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2149)
  · exact (sem_grid_rename reps p5_03142 p4_3021 (by decide +kernel) (by decide +kernel) n1932)

def c2658 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2658 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2658 : Sem (PHP 5 4) (OrbitCatalog reps) t2658 c2658 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n1264)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2151)
  · exact (sem_grid_rename reps p5_23041 p4_3021 (by decide +kernel) (by decide +kernel) n1937)

def c2659 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2659 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2659 : Sem (PHP 5 4) (OrbitCatalog reps) t2659 c2659 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1225)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2150)
  · exact (sem_grid_rename reps p5_30142 p4_3021 (by decide +kernel) (by decide +kernel) n1933)

def c2660 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2660 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2660 : Sem (PHP 5 4) (OrbitCatalog reps) t2660 c2660 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1142)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2152)
  · exact (sem_grid_rename reps p5_01243 p4_3021 (by decide +kernel) (by decide +kernel) n1925)

def c2661 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2661 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2661 : Sem (PHP 5 4) (OrbitCatalog reps) t2661 c2661 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1226)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2153)
  · exact (sem_grid_rename reps p5_30142 p4_3021 (by decide +kernel) (by decide +kernel) n1934)

def c2662 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2662 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2662 : Sem (PHP 5 4) (OrbitCatalog reps) t2662 c2662 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1143)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2154)
  · exact (sem_grid_rename reps p5_01243 p4_3021 (by decide +kernel) (by decide +kernel) n1926)

def c2663 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2663 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2663 : Sem (PHP 5 4) (OrbitCatalog reps) t2663 c2663 := by
  apply sem_subhit (M := {((2,0),false),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01342, p4_1023, by decide +kernel⟩
  · decide +kernel

def c2664 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2664 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2664 : Sem (PHP 5 4) (OrbitCatalog reps) t2664 c2664 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n1880)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2155)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2044)

def c2665 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2665 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2665 : Sem (PHP 5 4) (OrbitCatalog reps) t2665 c2665 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n1884)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2156)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2045)

def c2666 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2666 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2666 : Sem (PHP 5 4) (OrbitCatalog reps) t2666 c2666 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n1887)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2157)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2046)

def c2667 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2667 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2667 : Sem (PHP 5 4) (OrbitCatalog reps) t2667 c2667 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n1889)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2158)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2047)

def c2668 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2668 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2668 : Sem (PHP 5 4) (OrbitCatalog reps) t2668 c2668 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n1881)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2159)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2048)

def c2669 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2669 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2669 : Sem (PHP 5 4) (OrbitCatalog reps) t2669 c2669 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3201 (by decide +kernel) (by decide +kernel) n1898)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2160)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2054)

def c2670 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2670 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2670 : Sem (PHP 5 4) (OrbitCatalog reps) t2670 c2670 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3201 (by decide +kernel) (by decide +kernel) n1885)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2161)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2049)

def c2671 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2671 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2671 : Sem (PHP 5 4) (OrbitCatalog reps) t2671 c2671 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31024 p4_3201 (by decide +kernel) (by decide +kernel) n1901)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2162)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n2055)

def c2672 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2672 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2672 : Sem (PHP 5 4) (OrbitCatalog reps) t2672 c2672 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3201 (by decide +kernel) (by decide +kernel) n1888)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2163)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2050)

def c2673 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2673 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2673 : Sem (PHP 5 4) (OrbitCatalog reps) t2673 c2673 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n1882)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2164)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2051)

def c2674 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2674 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2674 : Sem (PHP 5 4) (OrbitCatalog reps) t2674 c2674 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3201 (by decide +kernel) (by decide +kernel) n1899)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2165)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n2056)

def c2675 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2675 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2675 : Sem (PHP 5 4) (OrbitCatalog reps) t2675 c2675 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3201 (by decide +kernel) (by decide +kernel) n1886)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2166)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2052)

def c2676 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2676 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2676 : Sem (PHP 5 4) (OrbitCatalog reps) t2676 c2676 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n1883)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2167)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2053)

def c2677 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2677 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2677 : Sem (PHP 5 4) (OrbitCatalog reps) t2677 c2677 := by
  apply sem_subhit (M := {((2,0),true),((2,3),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2678 : Clause (Fin 5 × Fin 4) := {((4,2),false),((4,3),true)}

def t2678 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2678 : Sem (PHP 5 4) (OrbitCatalog reps) t2678 c2678 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1144)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2170)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2058)

def c2679 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,2),false),((4,3),true)}

def t2679 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2679 : Sem (PHP 5 4) (OrbitCatalog reps) t2679 c2679 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1145)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2171)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2059)

def c2680 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2680 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2680 : Sem (PHP 5 4) (OrbitCatalog reps) t2680 c2680 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2680 ((2,2),true) [({((3,2),false),((4,2),false)},((3,2),false)),({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2681 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2681 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2681 : Sem (PHP 5 4) (OrbitCatalog reps) t2681 c2681 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2681 ((2,2),true) [({((3,2),false),((4,2),false)},((3,2),false)),({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2682 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2682 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2682 : Sem (PHP 5 4) (OrbitCatalog reps) t2682 c2682 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2682 ((2,2),true) [({((3,2),false),((4,2),false)},((3,2),false)),({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2683 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2683 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2683 : Sem (PHP 5 4) (OrbitCatalog reps) t2683 c2683 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1146)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2172)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2060)

def c2684 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2684 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2684 : Sem (PHP 5 4) (OrbitCatalog reps) t2684 c2684 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c2684 ((1,2),true) [({((3,2),false),((4,2),false)},((3,2),false)),({((2,2),false),((4,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c2685 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2685 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2685 : Sem (PHP 5 4) (OrbitCatalog reps) t2685 c2685 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c2685 ((1,2),true) [({((3,2),false),((4,2),false)},((3,2),false)),({((2,2),false),((4,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c2686 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2686 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2686 : Sem (PHP 5 4) (OrbitCatalog reps) t2686 c2686 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c2686 ((0,2),true) [({((3,2),false),((4,2),false)},((3,2),false)),({((2,2),false),((4,2),false)},((2,2),false)),({((0,2),false),((4,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c2687 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2687 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2687 : Sem (PHP 5 4) (OrbitCatalog reps) t2687 c2687 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1147)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2173)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2061)

def c2688 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2688 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2688 : Sem (PHP 5 4) (OrbitCatalog reps) t2688 c2688 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c2688 ((0,2),true) [({((3,2),false),((4,2),false)},((3,2),false)),({((2,2),false),((4,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((1,2),false)),({((0,2),false),((4,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c2689 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,3),true),((4,2),false),((4,3),true)}

def t2689 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2689 : Sem (PHP 5 4) (OrbitCatalog reps) t2689 c2689 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1148)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2174)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2062)

def c2690 : Clause (Fin 5 × Fin 4) := {((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2690 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2690 : Sem (PHP 5 4) (OrbitCatalog reps) t2690 c2690 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2690 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2691 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2691 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2691 : Sem (PHP 5 4) (OrbitCatalog reps) t2691 c2691 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2691 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2692 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2692 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2692 : Sem (PHP 5 4) (OrbitCatalog reps) t2692 c2692 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2692 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2693 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2693 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2693 : Sem (PHP 5 4) (OrbitCatalog reps) t2693 c2693 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2693 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2694 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2694 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2694 : Sem (PHP 5 4) (OrbitCatalog reps) t2694 c2694 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2694 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2695 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2695 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2695 : Sem (PHP 5 4) (OrbitCatalog reps) t2695 c2695 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2695 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2696 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2696 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2696 : Sem (PHP 5 4) (OrbitCatalog reps) t2696 c2696 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2696 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2697 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2697 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2697 : Sem (PHP 5 4) (OrbitCatalog reps) t2697 c2697 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_3210, by decide +kernel⟩
  · decide +kernel

def c2698 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2698 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2698 : Sem (PHP 5 4) (OrbitCatalog reps) t2698 c2698 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_3210, by decide +kernel⟩
  · decide +kernel

def c2699 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2699 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2699 : Sem (PHP 5 4) (OrbitCatalog reps) t2699 c2699 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_3210, by decide +kernel⟩
  · decide +kernel

def c2700 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2700 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2700 : Sem (PHP 5 4) (OrbitCatalog reps) t2700 c2700 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_3210, by decide +kernel⟩
  · decide +kernel

def c2701 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2701 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2701 : Sem (PHP 5 4) (OrbitCatalog reps) t2701 c2701 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2701 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2702 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2702 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2702 : Sem (PHP 5 4) (OrbitCatalog reps) t2702 c2702 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2702 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2703 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2703 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2703 : Sem (PHP 5 4) (OrbitCatalog reps) t2703 c2703 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2703 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2704 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2704 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2704 : Sem (PHP 5 4) (OrbitCatalog reps) t2704 c2704 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2704 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2705 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2705 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2705 : Sem (PHP 5 4) (OrbitCatalog reps) t2705 c2705 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c2705 ((2,3),true) [({((2,2),false),((4,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((1,2),false)),({((0,2),false),((4,2),false)},((0,2),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c2706 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2706 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2706 : Sem (PHP 5 4) (OrbitCatalog reps) t2706 c2706 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_3210, by decide +kernel⟩
  · decide +kernel

def c2707 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2707 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2707 : Sem (PHP 5 4) (OrbitCatalog reps) t2707 c2707 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_3210, by decide +kernel⟩
  · decide +kernel

def c2708 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2708 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2708 : Sem (PHP 5 4) (OrbitCatalog reps) t2708 c2708 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c2708 ((1,2),true) [({((2,2),false),((4,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c2709 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2709 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2709 : Sem (PHP 5 4) (OrbitCatalog reps) t2709 c2709 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c2709 ((1,2),true) [({((2,2),false),((4,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c2710 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2710 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2710 : Sem (PHP 5 4) (OrbitCatalog reps) t2710 c2710 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2710 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2711 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2711 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2711 : Sem (PHP 5 4) (OrbitCatalog reps) t2711 c2711 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2711 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2712 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,3),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2712 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2712 : Sem (PHP 5 4) (OrbitCatalog reps) t2712 c2712 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c2712 ((1,3),true) [({((2,2),false),((4,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((1,2),false)),({((0,2),false),((4,2),false)},((0,2),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c2713 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2713 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2713 : Sem (PHP 5 4) (OrbitCatalog reps) t2713 c2713 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c2713 ((0,2),true) [({((2,2),false),((4,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((1,2),false)),({((0,2),false),((4,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c2714 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2714 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2714 : Sem (PHP 5 4) (OrbitCatalog reps) t2714 c2714 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2714 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2715 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2715 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2715 : Sem (PHP 5 4) (OrbitCatalog reps) t2715 c2715 := by
  apply sem_subhit (M := {((2,0),true),((2,3),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2716 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2716 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2716 : Sem (PHP 5 4) (OrbitCatalog reps) t2716 c2716 := by
  apply sem_subhit (M := {((2,0),true),((2,3),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2717 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2717 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2717 : Sem (PHP 5 4) (OrbitCatalog reps) t2717 c2717 := by
  apply sem_subhit (M := {((2,0),true),((2,3),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2718 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2718 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2718 : Sem (PHP 5 4) (OrbitCatalog reps) t2718 c2718 := by
  apply sem_subhit (M := {((2,0),true),((2,3),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2719 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2719 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2719 : Sem (PHP 5 4) (OrbitCatalog reps) t2719 c2719 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_1230, by decide +kernel⟩
  · decide +kernel

#print axioms n2719

end RUPResearch.KernelCoverage

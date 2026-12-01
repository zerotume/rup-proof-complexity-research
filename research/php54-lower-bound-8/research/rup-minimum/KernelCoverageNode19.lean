import KernelCoverageNode18

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c2336 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),false),((3,3),true),((4,0),true),((4,3),true)}

def t2336 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2336 : Sem (PHP 5 4) (OrbitCatalog reps) t2336 c2336 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2337 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2337 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2337 : Sem (PHP 5 4) (OrbitCatalog reps) t2337 c2337 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1311)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1573)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1567)

def c2338 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2338 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2338 : Sem (PHP 5 4) (OrbitCatalog reps) t2338 c2338 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1090)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1574)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1568)

def c2339 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2339 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2339 : Sem (PHP 5 4) (OrbitCatalog reps) t2339 c2339 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1091)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1575)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1569)

def c2340 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2340 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2340 : Sem (PHP 5 4) (OrbitCatalog reps) t2340 c2340 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1186)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1576)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1570)

def c2341 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2341 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2341 : Sem (PHP 5 4) (OrbitCatalog reps) t2341 c2341 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1312)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1577)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1571)

def c2342 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2342 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2342 : Sem (PHP 5 4) (OrbitCatalog reps) t2342 c2342 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_1302 (by decide +kernel) (by decide +kernel) n1336)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1578)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1572)

def c2343 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2343 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2343 : Sem (PHP 5 4) (OrbitCatalog reps) t2343 c2343 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2343 ((4,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((1,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2344 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2344 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2344 : Sem (PHP 5 4) (OrbitCatalog reps) t2344 c2344 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c2344 ((0,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c2345 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2345 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2345 : Sem (PHP 5 4) (OrbitCatalog reps) t2345 c2345 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2345 ((4,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((1,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2346 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2346 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2346 : Sem (PHP 5 4) (OrbitCatalog reps) t2346 c2346 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c2346 ((2,3),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c2347 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2347 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2347 : Sem (PHP 5 4) (OrbitCatalog reps) t2347 c2347 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1092)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1580)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1579)

def c2348 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2348 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2348 : Sem (PHP 5 4) (OrbitCatalog reps) t2348 c2348 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2348 ((4,0),true) [({((0,0),false),((1,0),false)},((1,0),false)),({((0,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2349 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2349 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2349 : Sem (PHP 5 4) (OrbitCatalog reps) t2349 c2349 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1093)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1617)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1588)

def c2350 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2350 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2350 : Sem (PHP 5 4) (OrbitCatalog reps) t2350 c2350 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1094)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1618)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1589)

def c2351 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2351 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2351 : Sem (PHP 5 4) (OrbitCatalog reps) t2351 c2351 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1095)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1619)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1590)

def c2352 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2352 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2352 : Sem (PHP 5 4) (OrbitCatalog reps) t2352 c2352 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1187)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1620)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1591)

def c2353 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2353 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2353 : Sem (PHP 5 4) (OrbitCatalog reps) t2353 c2353 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1188)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1621)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1592)

def c2354 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2354 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2354 : Sem (PHP 5 4) (OrbitCatalog reps) t2354 c2354 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n1247)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1623)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1594)

def c2355 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2355 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2355 : Sem (PHP 5 4) (OrbitCatalog reps) t2355 c2355 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1313)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1624)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1595)

def c2356 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2356 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2356 : Sem (PHP 5 4) (OrbitCatalog reps) t2356 c2356 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1314)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1625)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1596)

def c2357 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2357 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2357 : Sem (PHP 5 4) (OrbitCatalog reps) t2357 c2357 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n1510)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1628)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1599)

def c2358 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2358 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2358 : Sem (PHP 5 4) (OrbitCatalog reps) t2358 c2358 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n1581)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1629)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1600)

def c2359 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2359 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2359 : Sem (PHP 5 4) (OrbitCatalog reps) t2359 c2359 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1189)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1622)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1593)

def c2360 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2360 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2360 : Sem (PHP 5 4) (OrbitCatalog reps) t2360 c2360 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1315)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1626)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1597)

def c2361 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2361 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2361 : Sem (PHP 5 4) (OrbitCatalog reps) t2361 c2361 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1316)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1627)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1598)

def c2362 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2362 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2362 : Sem (PHP 5 4) (OrbitCatalog reps) t2362 c2362 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_1302 (by decide +kernel) (by decide +kernel) n1583)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1630)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1602)

def c2363 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2363 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2363 : Sem (PHP 5 4) (OrbitCatalog reps) t2363 c2363 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1096)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1631)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1603)

def c2364 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2364 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2364 : Sem (PHP 5 4) (OrbitCatalog reps) t2364 c2364 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1097)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1632)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1604)

def c2365 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2365 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2365 : Sem (PHP 5 4) (OrbitCatalog reps) t2365 c2365 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1098)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1633)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1605)

def c2366 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2366 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2366 : Sem (PHP 5 4) (OrbitCatalog reps) t2366 c2366 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1190)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1634)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1606)

def c2367 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2367 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2367 : Sem (PHP 5 4) (OrbitCatalog reps) t2367 c2367 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1191)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1635)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1607)

def c2368 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2368 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2368 : Sem (PHP 5 4) (OrbitCatalog reps) t2368 c2368 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n1248)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1637)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1609)

def c2369 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2369 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2369 : Sem (PHP 5 4) (OrbitCatalog reps) t2369 c2369 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1317)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1638)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1610)

def c2370 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2370 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2370 : Sem (PHP 5 4) (OrbitCatalog reps) t2370 c2370 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1318)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1639)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1611)

def c2371 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2371 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2371 : Sem (PHP 5 4) (OrbitCatalog reps) t2371 c2371 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n1511)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1642)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1614)

def c2372 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2372 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2372 : Sem (PHP 5 4) (OrbitCatalog reps) t2372 c2372 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n1582)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1643)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1615)

def c2373 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2373 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2373 : Sem (PHP 5 4) (OrbitCatalog reps) t2373 c2373 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1192)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1636)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1608)

def c2374 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2374 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2374 : Sem (PHP 5 4) (OrbitCatalog reps) t2374 c2374 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1319)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1640)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1612)

def c2375 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2375 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2375 : Sem (PHP 5 4) (OrbitCatalog reps) t2375 c2375 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1320)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1641)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1613)

def c2376 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2376 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2376 : Sem (PHP 5 4) (OrbitCatalog reps) t2376 c2376 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_1302 (by decide +kernel) (by decide +kernel) n1584)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1644)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1616)

def c2377 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2377 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2377 : Sem (PHP 5 4) (OrbitCatalog reps) t2377 c2377 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c2377 ((3,0),true) [({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c2378 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2378 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2378 : Sem (PHP 5 4) (OrbitCatalog reps) t2378 c2378 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c2378 ((3,0),true) [({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c2379 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2379 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2379 : Sem (PHP 5 4) (OrbitCatalog reps) t2379 c2379 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c2379 ((3,0),true) [({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c2380 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2380 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2380 : Sem (PHP 5 4) (OrbitCatalog reps) t2380 c2380 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c2380 ((3,0),true) [({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c2381 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),false),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2381 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2381 : Sem (PHP 5 4) (OrbitCatalog reps) t2381 c2381 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2382 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2382 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2382 : Sem (PHP 5 4) (OrbitCatalog reps) t2382 c2382 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1099)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1652)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1646)

def c2383 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2383 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2383 : Sem (PHP 5 4) (OrbitCatalog reps) t2383 c2383 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1321)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1653)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1647)

def c2384 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2384 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2384 : Sem (PHP 5 4) (OrbitCatalog reps) t2384 c2384 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1100)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1654)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1648)

def c2385 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2385 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2385 : Sem (PHP 5 4) (OrbitCatalog reps) t2385 c2385 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1101)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1655)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1649)

def c2386 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2386 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2386 : Sem (PHP 5 4) (OrbitCatalog reps) t2386 c2386 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1193)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1656)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1650)

def c2387 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2387 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2387 : Sem (PHP 5 4) (OrbitCatalog reps) t2387 c2387 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1322)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1657)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1651)

def c2388 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2388 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2388 : Sem (PHP 5 4) (OrbitCatalog reps) t2388 c2388 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c2388 ((3,0),true) [({((1,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c2389 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2389 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2389 : Sem (PHP 5 4) (OrbitCatalog reps) t2389 c2389 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c2389 ((0,0),true) [({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c2390 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2390 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2390 : Sem (PHP 5 4) (OrbitCatalog reps) t2390 c2390 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c2390 ((3,0),true) [({((1,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c2391 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2391 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2391 : Sem (PHP 5 4) (OrbitCatalog reps) t2391 c2391 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1102)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1659)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1658)

def c2392 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2392 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2392 : Sem (PHP 5 4) (OrbitCatalog reps) t2392 c2392 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c2392 ((3,0),true) [({((0,0),false),((1,0),false)},((1,0),false)),({((0,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c2393 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2393 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2393 : Sem (PHP 5 4) (OrbitCatalog reps) t2393 c2393 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1103)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1669)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1661)

def c2394 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2394 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2394 : Sem (PHP 5 4) (OrbitCatalog reps) t2394 c2394 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1104)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1670)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1662)

def c2395 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2395 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2395 : Sem (PHP 5 4) (OrbitCatalog reps) t2395 c2395 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1194)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1671)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1663)

def c2396 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2396 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2396 : Sem (PHP 5 4) (OrbitCatalog reps) t2396 c2396 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1323)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1672)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1664)

def c2397 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2397 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2397 : Sem (PHP 5 4) (OrbitCatalog reps) t2397 c2397 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1105)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1673)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1665)

def c2398 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2398 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2398 : Sem (PHP 5 4) (OrbitCatalog reps) t2398 c2398 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1106)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1674)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1666)

def c2399 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2399 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2399 : Sem (PHP 5 4) (OrbitCatalog reps) t2399 c2399 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1195)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1675)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1667)

def c2400 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2400 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2400 : Sem (PHP 5 4) (OrbitCatalog reps) t2400 c2400 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1324)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1676)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1668)

def c2401 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2401 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2401 : Sem (PHP 5 4) (OrbitCatalog reps) t2401 c2401 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c2401 ((2,0),true) [({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c2402 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2402 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2402 : Sem (PHP 5 4) (OrbitCatalog reps) t2402 c2402 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c2402 ((2,0),true) [({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c2403 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2403 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2403 : Sem (PHP 5 4) (OrbitCatalog reps) t2403 c2403 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1107)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1678)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1677)

def c2404 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2404 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2404 : Sem (PHP 5 4) (OrbitCatalog reps) t2404 c2404 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c2404 ((2,0),true) [({((0,0),false),((1,0),false)},((1,0),false)),({((0,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c2405 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2405 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2405 : Sem (PHP 5 4) (OrbitCatalog reps) t2405 c2405 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1108)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1681)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1679)

def c2406 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2406 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2406 : Sem (PHP 5 4) (OrbitCatalog reps) t2406 c2406 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1109)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1682)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1680)

def c2407 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2407 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2407 : Sem (PHP 5 4) (OrbitCatalog reps) t2407 c2407 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c2407 ((1,0),true) [({((0,0),false),((1,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c2408 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,3),true)}

def t2408 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2408 : Sem (PHP 5 4) (OrbitCatalog reps) t2408 c2408 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1110)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1693)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1683)

def c2409 : Clause (Fin 5 × Fin 4) := {((2,1),true),((4,0),false),((4,3),true)}

def t2409 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2409 : Sem (PHP 5 4) (OrbitCatalog reps) t2409 c2409 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n1196)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1694)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1684)

def c2410 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((4,0),false),((4,3),true)}

def t2410 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2410 : Sem (PHP 5 4) (OrbitCatalog reps) t2410 c2410 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0312 (by decide +kernel) (by decide +kernel) n1249)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1696)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1686)

def c2411 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((4,0),false),((4,3),true)}

def t2411 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2411 : Sem (PHP 5 4) (OrbitCatalog reps) t2411 c2411 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_0312 (by decide +kernel) (by decide +kernel) n1274)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1698)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1688)

def c2412 : Clause (Fin 5 × Fin 4) := {((2,1),false),((4,0),false),((4,3),true)}

def t2412 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2412 : Sem (PHP 5 4) (OrbitCatalog reps) t2412 c2412 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1689)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1699)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1690)

def c2413 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((4,0),false),((4,3),true)}

def t2413 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2413 : Sem (PHP 5 4) (OrbitCatalog reps) t2413 c2413 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1197)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1695)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1685)

def c2414 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((4,0),false),((4,3),true)}

def t2414 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2414 : Sem (PHP 5 4) (OrbitCatalog reps) t2414 c2414 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n1250)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n1697)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n1687)

def c2415 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((4,0),false),((4,3),true)}

def t2415 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2415 : Sem (PHP 5 4) (OrbitCatalog reps) t2415 c2415 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1691)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1700)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1692)

def c2416 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),false),((4,3),true)}

def t2416 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2416 : Sem (PHP 5 4) (OrbitCatalog reps) t2416 c2416 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1111)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1705)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1701)

def c2417 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,3),true),((4,0),false),((4,3),true)}

def t2417 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2417 : Sem (PHP 5 4) (OrbitCatalog reps) t2417 c2417 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1198)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1706)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1702)

def c2418 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,3),true),((4,0),false),((4,3),true)}

def t2418 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2418 : Sem (PHP 5 4) (OrbitCatalog reps) t2418 c2418 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n1251)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1708)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1704)

def c2419 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((3,3),true),((4,0),false),((4,3),true)}

def t2419 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2419 : Sem (PHP 5 4) (OrbitCatalog reps) t2419 c2419 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1199)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1707)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1703)

def c2420 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true),((4,0),false),((4,3),true)}

def t2420 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2420 : Sem (PHP 5 4) (OrbitCatalog reps) t2420 c2420 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1112)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1711)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1709)

def c2421 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,3),true),((3,3),true),((4,0),false),((4,3),true)}

def t2421 : List (Fin 5 × Fin 4) := [(1,1),(1,2)]

theorem n2421 : Sem (PHP 5 4) (OrbitCatalog reps) t2421 c2421 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1200)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1712)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1710)

def c2422 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true),((4,0),false),((4,3),true)}

def t2422 : List (Fin 5 × Fin 4) := [(0,1),(0,2)]

theorem n2422 : Sem (PHP 5 4) (OrbitCatalog reps) t2422 c2422 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1113)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1714)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1713)

def c2423 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2423 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2423 : Sem (PHP 5 4) (OrbitCatalog reps) t2423 c2423 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1725)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1739)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1730)

def c2424 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2424 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2424 : Sem (PHP 5 4) (OrbitCatalog reps) t2424 c2424 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1726)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1740)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1732)

def c2425 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2425 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2425 : Sem (PHP 5 4) (OrbitCatalog reps) t2425 c2425 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1728)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1741)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1734)

def c2426 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2426 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2426 : Sem (PHP 5 4) (OrbitCatalog reps) t2426 c2426 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03142 p4_3210 (by decide +kernel) (by decide +kernel) n1337)
  · exact (sem_grid_rename reps p5_03214 p4_2301 (by decide +kernel) (by decide +kernel) n1722)
  · exact (sem_grid_rename reps p5_03124 p4_2301 (by decide +kernel) (by decide +kernel) n1718)

def c2427 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2427 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2427 : Sem (PHP 5 4) (OrbitCatalog reps) t2427 c2427 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32041 p4_3210 (by decide +kernel) (by decide +kernel) n1513)
  · exact (sem_grid_rename reps p5_03214 p4_2301 (by decide +kernel) (by decide +kernel) n1723)
  · exact (sem_grid_rename reps p5_03124 p4_2301 (by decide +kernel) (by decide +kernel) n1719)

def c2428 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2428 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2428 : Sem (PHP 5 4) (OrbitCatalog reps) t2428 c2428 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13042 p4_3210 (by decide +kernel) (by decide +kernel) n1338)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1742)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1736)

def c2429 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2429 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2429 : Sem (PHP 5 4) (OrbitCatalog reps) t2429 c2429 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1729)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1743)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1737)

def c2430 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2430 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2430 : Sem (PHP 5 4) (OrbitCatalog reps) t2430 c2430 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13024 p4_2301 (by decide +kernel) (by decide +kernel) n1717)
  · exact (sem_grid_rename reps p5_03214 p4_2301 (by decide +kernel) (by decide +kernel) n1724)
  · exact (sem_grid_rename reps p5_03124 p4_2301 (by decide +kernel) (by decide +kernel) n1720)

def c2431 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2431 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2431 : Sem (PHP 5 4) (OrbitCatalog reps) t2431 c2431 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23041 p4_3210 (by decide +kernel) (by decide +kernel) n1346)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1744)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1738)

def c2432 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2432 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2432 : Sem (PHP 5 4) (OrbitCatalog reps) t2432 c2432 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3210 (by decide +kernel) (by decide +kernel) n1365)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1763)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1745)

def c2433 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2433 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2433 : Sem (PHP 5 4) (OrbitCatalog reps) t2433 c2433 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3210 (by decide +kernel) (by decide +kernel) n1373)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1764)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1746)

def c2434 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2434 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2434 : Sem (PHP 5 4) (OrbitCatalog reps) t2434 c2434 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30241 p4_3210 (by decide +kernel) (by decide +kernel) n1524)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1765)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1748)

def c2435 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2435 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2435 : Sem (PHP 5 4) (OrbitCatalog reps) t2435 c2435 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3210 (by decide +kernel) (by decide +kernel) n1377)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1766)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1747)

def c2436 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2436 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2436 : Sem (PHP 5 4) (OrbitCatalog reps) t2436 c2436 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1730)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1767)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1749)

def c2437 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2437 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2437 : Sem (PHP 5 4) (OrbitCatalog reps) t2437 c2437 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1731)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1768)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1750)

def c2438 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2438 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2438 : Sem (PHP 5 4) (OrbitCatalog reps) t2438 c2438 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3210 (by decide +kernel) (by decide +kernel) n1368)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1769)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1752)

def c2439 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2439 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2439 : Sem (PHP 5 4) (OrbitCatalog reps) t2439 c2439 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10342 p4_3210 (by decide +kernel) (by decide +kernel) n1375)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1770)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1753)

def c2440 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2440 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2440 : Sem (PHP 5 4) (OrbitCatalog reps) t2440 c2440 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1734)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1771)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1754)

def c2441 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2441 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2441 : Sem (PHP 5 4) (OrbitCatalog reps) t2441 c2441 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3210 (by decide +kernel) (by decide +kernel) n1370)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1772)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1755)

def c2442 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2442 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2442 : Sem (PHP 5 4) (OrbitCatalog reps) t2442 c2442 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3210 (by decide +kernel) (by decide +kernel) n1389)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1773)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1756)

def c2443 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2443 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2443 : Sem (PHP 5 4) (OrbitCatalog reps) t2443 c2443 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31240 p4_3210 (by decide +kernel) (by decide +kernel) n1526)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1774)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1758)

def c2444 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2444 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2444 : Sem (PHP 5 4) (OrbitCatalog reps) t2444 c2444 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3210 (by decide +kernel) (by decide +kernel) n1392)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1775)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1757)

def c2445 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2445 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2445 : Sem (PHP 5 4) (OrbitCatalog reps) t2445 c2445 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1735)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1776)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1759)

def c2446 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2446 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2446 : Sem (PHP 5 4) (OrbitCatalog reps) t2446 c2446 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3210 (by decide +kernel) (by decide +kernel) n1391)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1777)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1760)

def c2447 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2447 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2447 : Sem (PHP 5 4) (OrbitCatalog reps) t2447 c2447 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_3201 (by decide +kernel) (by decide +kernel) n1720)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1778)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1762)

def c2448 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2448 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2448 : Sem (PHP 5 4) (OrbitCatalog reps) t2448 c2448 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3210 (by decide +kernel) (by decide +kernel) n1397)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1779)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1761)

def c2449 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2449 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2449 : Sem (PHP 5 4) (OrbitCatalog reps) t2449 c2449 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2450 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2450 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2450 : Sem (PHP 5 4) (OrbitCatalog reps) t2450 c2450 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2451 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2451 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2451 : Sem (PHP 5 4) (OrbitCatalog reps) t2451 c2451 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2452 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2452 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2452 : Sem (PHP 5 4) (OrbitCatalog reps) t2452 c2452 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2453 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2453 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2453 : Sem (PHP 5 4) (OrbitCatalog reps) t2453 c2453 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2454 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2454 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2454 : Sem (PHP 5 4) (OrbitCatalog reps) t2454 c2454 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2455 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2455 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2455 : Sem (PHP 5 4) (OrbitCatalog reps) t2455 c2455 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2456 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2456 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2456 : Sem (PHP 5 4) (OrbitCatalog reps) t2456 c2456 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2457 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2457 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2457 : Sem (PHP 5 4) (OrbitCatalog reps) t2457 c2457 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2458 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2458 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2458 : Sem (PHP 5 4) (OrbitCatalog reps) t2458 c2458 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2459 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2459 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2459 : Sem (PHP 5 4) (OrbitCatalog reps) t2459 c2459 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2460 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2460 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2460 : Sem (PHP 5 4) (OrbitCatalog reps) t2460 c2460 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3102, by decide +kernel⟩
  · decide +kernel

def c2461 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2461 : List (Fin 5 × Fin 4) := [(2,0),(2,2)]

theorem n2461 : Sem (PHP 5 4) (OrbitCatalog reps) t2461 c2461 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2462 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2462 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2462 : Sem (PHP 5 4) (OrbitCatalog reps) t2462 c2462 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03142 p4_3210 (by decide +kernel) (by decide +kernel) n1366)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1785)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1780)

def c2463 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2463 : List (Fin 5 × Fin 4) := [(1,0),(1,2)]

theorem n2463 : Sem (PHP 5 4) (OrbitCatalog reps) t2463 c2463 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13042 p4_3210 (by decide +kernel) (by decide +kernel) n1374)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1786)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n1781)

#print axioms n2463

end RUPResearch.KernelCoverage

import KernelCoverageNode10

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c1312 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1312 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1312 : Sem (PHP 5 4) (OrbitCatalog reps) t1312 c1312 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n103)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n444)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n412)

def c1313 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1313 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1313 : Sem (PHP 5 4) (OrbitCatalog reps) t1313 c1313 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n105)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n446)
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n266)

def c1314 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1314 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1314 : Sem (PHP 5 4) (OrbitCatalog reps) t1314 c1314 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0312 (by decide +kernel) (by decide +kernel) n106)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n447)
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n267)

def c1315 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1315 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1315 : Sem (PHP 5 4) (OrbitCatalog reps) t1315 c1315 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n266)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n448)
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n355)

def c1316 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1316 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1316 : Sem (PHP 5 4) (OrbitCatalog reps) t1316 c1316 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n413)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n449)
  · exact (sem_grid_rename reps p5_32014 p4_0213 (by decide +kernel) (by decide +kernel) n434)

def c1317 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1317 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1317 : Sem (PHP 5 4) (OrbitCatalog reps) t1317 c1317 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n106)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n450)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n413)

def c1318 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1318 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1318 : Sem (PHP 5 4) (OrbitCatalog reps) t1318 c1318 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n107)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n451)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n414)

def c1319 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1319 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1319 : Sem (PHP 5 4) (OrbitCatalog reps) t1319 c1319 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n267)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n452)
  · exact (sem_grid_rename reps p5_23014 p4_0213 (by decide +kernel) (by decide +kernel) n434)

def c1320 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1320 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1320 : Sem (PHP 5 4) (OrbitCatalog reps) t1320 c1320 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n414)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n453)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n445)

def c1321 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1321 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1321 : Sem (PHP 5 4) (OrbitCatalog reps) t1321 c1321 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n108)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n454)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n268)

def c1322 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1322 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1322 : Sem (PHP 5 4) (OrbitCatalog reps) t1322 c1322 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n109)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n455)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n415)

def c1323 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1323 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1323 : Sem (PHP 5 4) (OrbitCatalog reps) t1323 c1323 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n111)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n456)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n269)

def c1324 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1324 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1324 : Sem (PHP 5 4) (OrbitCatalog reps) t1324 c1324 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n112)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n457)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n416)

def c1325 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1325 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1325 : Sem (PHP 5 4) (OrbitCatalog reps) t1325 c1325 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n458)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n462)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n459)

def c1326 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1326 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1326 : Sem (PHP 5 4) (OrbitCatalog reps) t1326 c1326 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n459)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n465)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n463)

def c1327 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1327 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1327 : Sem (PHP 5 4) (OrbitCatalog reps) t1327 c1327 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n460)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n466)
  · exact (sem_grid_rename reps p5_20143 p4_1032 (by decide +kernel) (by decide +kernel) n464)

def c1328 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1328 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1328 : Sem (PHP 5 4) (OrbitCatalog reps) t1328 c1328 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n459)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n474)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n467)

def c1329 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1329 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1329 : Sem (PHP 5 4) (OrbitCatalog reps) t1329 c1329 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n460)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n475)
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n468)

def c1330 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1330 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1330 : Sem (PHP 5 4) (OrbitCatalog reps) t1330 c1330 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n461)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n476)
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n469)

def c1331 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1331 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1331 : Sem (PHP 5 4) (OrbitCatalog reps) t1331 c1331 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n477)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n484)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n480)

def c1332 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1332 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1332 : Sem (PHP 5 4) (OrbitCatalog reps) t1332 c1332 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n463)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n485)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n478)

def c1333 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1333 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1333 : Sem (PHP 5 4) (OrbitCatalog reps) t1333 c1333 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0123 (by decide +kernel) (by decide +kernel) n477)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n486)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n479)

def c1334 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1334 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1334 : Sem (PHP 5 4) (OrbitCatalog reps) t1334 c1334 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n464)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n487)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n481)

def c1335 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1335 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1335 : Sem (PHP 5 4) (OrbitCatalog reps) t1335 c1335 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0123 (by decide +kernel) (by decide +kernel) n478)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n488)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n482)

def c1336 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1336 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1336 : Sem (PHP 5 4) (OrbitCatalog reps) t1336 c1336 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n479)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n490)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n489)

def c1337 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1337 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1337 : Sem (PHP 5 4) (OrbitCatalog reps) t1337 c1337 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n467)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n495)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n480)

def c1338 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1338 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1338 : Sem (PHP 5 4) (OrbitCatalog reps) t1338 c1338 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n468)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n496)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n482)

def c1339 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1339 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1339 : Sem (PHP 5 4) (OrbitCatalog reps) t1339 c1339 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n471)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n497)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n483)

def c1340 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1340 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1340 : Sem (PHP 5 4) (OrbitCatalog reps) t1340 c1340 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n498)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n508)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n501)

def c1341 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1341 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1341 : Sem (PHP 5 4) (OrbitCatalog reps) t1341 c1341 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0123 (by decide +kernel) (by decide +kernel) n499)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n509)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n502)

def c1342 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1342 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1342 : Sem (PHP 5 4) (OrbitCatalog reps) t1342 c1342 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n499)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n510)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n504)

def c1343 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1343 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1343 : Sem (PHP 5 4) (OrbitCatalog reps) t1343 c1343 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n500)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n511)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n505)

def c1344 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1344 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1344 : Sem (PHP 5 4) (OrbitCatalog reps) t1344 c1344 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n501)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n514)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n512)

def c1345 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1345 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1345 : Sem (PHP 5 4) (OrbitCatalog reps) t1345 c1345 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n502)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n515)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n513)

def c1346 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1346 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1346 : Sem (PHP 5 4) (OrbitCatalog reps) t1346 c1346 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n504)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n517)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n513)

def c1347 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1347 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1347 : Sem (PHP 5 4) (OrbitCatalog reps) t1347 c1347 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n518)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n522)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n520)

def c1348 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1348 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1348 : Sem (PHP 5 4) (OrbitCatalog reps) t1348 c1348 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n519)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n523)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n521)

def c1349 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1349 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1349 : Sem (PHP 5 4) (OrbitCatalog reps) t1349 c1349 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n498)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n572)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n557)

def c1350 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1350 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1350 : Sem (PHP 5 4) (OrbitCatalog reps) t1350 c1350 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n501)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n573)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n560)

def c1351 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),true),((4,3),true)}

def t1351 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1351 : Sem (PHP 5 4) (OrbitCatalog reps) t1351 c1351 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n503)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n574)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n562)

def c1352 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,0),true),((4,3),true)}

def t1352 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1352 : Sem (PHP 5 4) (OrbitCatalog reps) t1352 c1352 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_0321 (by decide +kernel) (by decide +kernel) n53)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n575)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n458)

def c1353 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1353 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1353 : Sem (PHP 5 4) (OrbitCatalog reps) t1353 c1353 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_0321 (by decide +kernel) (by decide +kernel) n54)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n576)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n459)

def c1354 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1354 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1354 : Sem (PHP 5 4) (OrbitCatalog reps) t1354 c1354 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_0321 (by decide +kernel) (by decide +kernel) n55)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n577)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n460)

def c1355 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1355 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1355 : Sem (PHP 5 4) (OrbitCatalog reps) t1355 c1355 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_0321 (by decide +kernel) (by decide +kernel) n56)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n578)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n461)

def c1356 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1356 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1356 : Sem (PHP 5 4) (OrbitCatalog reps) t1356 c1356 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_0321 (by decide +kernel) (by decide +kernel) n73)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n579)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n459)

def c1357 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1357 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1357 : Sem (PHP 5 4) (OrbitCatalog reps) t1357 c1357 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_0321 (by decide +kernel) (by decide +kernel) n74)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n580)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n463)

def c1358 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1358 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1358 : Sem (PHP 5 4) (OrbitCatalog reps) t1358 c1358 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_0321 (by decide +kernel) (by decide +kernel) n75)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n581)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n464)

def c1359 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1359 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1359 : Sem (PHP 5 4) (OrbitCatalog reps) t1359 c1359 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04231 p4_0321 (by decide +kernel) (by decide +kernel) n250)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n582)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n477)

def c1360 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1360 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1360 : Sem (PHP 5 4) (OrbitCatalog reps) t1360 c1360 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04231 p4_0321 (by decide +kernel) (by decide +kernel) n251)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n583)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n478)

def c1361 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1361 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1361 : Sem (PHP 5 4) (OrbitCatalog reps) t1361 c1361 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_0321 (by decide +kernel) (by decide +kernel) n85)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n584)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n460)

def c1362 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1362 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1362 : Sem (PHP 5 4) (OrbitCatalog reps) t1362 c1362 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_0321 (by decide +kernel) (by decide +kernel) n86)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n585)
  · exact (sem_grid_rename reps p5_20143 p4_1302 (by decide +kernel) (by decide +kernel) n464)

def c1363 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1363 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1363 : Sem (PHP 5 4) (OrbitCatalog reps) t1363 c1363 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_41230 p4_0321 (by decide +kernel) (by decide +kernel) n257)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n586)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n479)

def c1364 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1364 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1364 : Sem (PHP 5 4) (OrbitCatalog reps) t1364 c1364 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_0321 (by decide +kernel) (by decide +kernel) n92)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n587)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n461)

def c1365 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1365 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1365 : Sem (PHP 5 4) (OrbitCatalog reps) t1365 c1365 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0312 (by decide +kernel) (by decide +kernel) n99)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n588)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n467)

def c1366 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1366 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1366 : Sem (PHP 5 4) (OrbitCatalog reps) t1366 c1366 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0312 (by decide +kernel) (by decide +kernel) n100)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n589)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n468)

def c1367 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1367 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1367 : Sem (PHP 5 4) (OrbitCatalog reps) t1367 c1367 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0312 (by decide +kernel) (by decide +kernel) n101)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n590)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n469)

def c1368 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1368 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1368 : Sem (PHP 5 4) (OrbitCatalog reps) t1368 c1368 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04213 p4_0312 (by decide +kernel) (by decide +kernel) n263)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n591)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n480)

def c1369 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1369 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1369 : Sem (PHP 5 4) (OrbitCatalog reps) t1369 c1369 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04213 p4_0312 (by decide +kernel) (by decide +kernel) n264)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n592)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n481)

def c1370 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1370 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1370 : Sem (PHP 5 4) (OrbitCatalog reps) t1370 c1370 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34102 p4_0312 (by decide +kernel) (by decide +kernel) n354)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n593)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n489)

def c1371 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1371 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1371 : Sem (PHP 5 4) (OrbitCatalog reps) t1371 c1371 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03214 p4_0213 (by decide +kernel) (by decide +kernel) n410)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n594)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n491)

def c1372 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1372 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1372 : Sem (PHP 5 4) (OrbitCatalog reps) t1372 c1372 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03214 p4_0213 (by decide +kernel) (by decide +kernel) n411)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n595)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n492)

def c1373 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1373 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1373 : Sem (PHP 5 4) (OrbitCatalog reps) t1373 c1373 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0312 (by decide +kernel) (by decide +kernel) n102)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n596)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n468)

def c1374 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1374 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1374 : Sem (PHP 5 4) (OrbitCatalog reps) t1374 c1374 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0312 (by decide +kernel) (by decide +kernel) n103)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n597)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n470)

def c1375 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1375 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1375 : Sem (PHP 5 4) (OrbitCatalog reps) t1375 c1375 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40213 p4_0312 (by decide +kernel) (by decide +kernel) n265)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n598)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n482)

def c1376 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1376 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1376 : Sem (PHP 5 4) (OrbitCatalog reps) t1376 c1376 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30214 p4_0213 (by decide +kernel) (by decide +kernel) n412)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n599)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n493)

def c1377 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1377 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1377 : Sem (PHP 5 4) (OrbitCatalog reps) t1377 c1377 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0312 (by decide +kernel) (by decide +kernel) n104)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n600)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n469)

def c1378 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1378 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1378 : Sem (PHP 5 4) (OrbitCatalog reps) t1378 c1378 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0312 (by decide +kernel) (by decide +kernel) n108)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n601)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n471)

def c1379 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1379 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1379 : Sem (PHP 5 4) (OrbitCatalog reps) t1379 c1379 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0312 (by decide +kernel) (by decide +kernel) n109)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n602)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n472)

def c1380 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1380 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1380 : Sem (PHP 5 4) (OrbitCatalog reps) t1380 c1380 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_41203 p4_0312 (by decide +kernel) (by decide +kernel) n268)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n603)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n483)

def c1381 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1381 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1381 : Sem (PHP 5 4) (OrbitCatalog reps) t1381 c1381 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31204 p4_0213 (by decide +kernel) (by decide +kernel) n415)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n604)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n494)

def c1382 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1382 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1382 : Sem (PHP 5 4) (OrbitCatalog reps) t1382 c1382 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0312 (by decide +kernel) (by decide +kernel) n110)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n605)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n472)

def c1383 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1383 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1383 : Sem (PHP 5 4) (OrbitCatalog reps) t1383 c1383 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0312 (by decide +kernel) (by decide +kernel) n113)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n606)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n473)

def c1384 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1384 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1384 : Sem (PHP 5 4) (OrbitCatalog reps) t1384 c1384 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n459)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n607)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n498)

def c1385 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1385 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1385 : Sem (PHP 5 4) (OrbitCatalog reps) t1385 c1385 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n463)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n608)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n499)

def c1386 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1386 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1386 : Sem (PHP 5 4) (OrbitCatalog reps) t1386 c1386 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n464)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n609)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n500)

def c1387 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1387 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1387 : Sem (PHP 5 4) (OrbitCatalog reps) t1387 c1387 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20413 p4_1302 (by decide +kernel) (by decide +kernel) n464)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n610)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n502)

def c1388 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1388 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1388 : Sem (PHP 5 4) (OrbitCatalog reps) t1388 c1388 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_0213 (by decide +kernel) (by decide +kernel) n479)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n611)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n512)

def c1389 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1389 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1389 : Sem (PHP 5 4) (OrbitCatalog reps) t1389 c1389 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02413 p4_1302 (by decide +kernel) (by decide +kernel) n468)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n612)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n504)

def c1390 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1390 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1390 : Sem (PHP 5 4) (OrbitCatalog reps) t1390 c1390 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n470)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n613)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n505)

def c1391 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1391 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1391 : Sem (PHP 5 4) (OrbitCatalog reps) t1391 c1391 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_21304 p4_0213 (by decide +kernel) (by decide +kernel) n482)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n614)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n513)

def c1392 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1392 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1392 : Sem (PHP 5 4) (OrbitCatalog reps) t1392 c1392 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02413 p4_1302 (by decide +kernel) (by decide +kernel) n469)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n615)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n506)

def c1393 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1393 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1393 : Sem (PHP 5 4) (OrbitCatalog reps) t1393 c1393 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12403 p4_1302 (by decide +kernel) (by decide +kernel) n472)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n616)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n507)

def c1394 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1394 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1394 : Sem (PHP 5 4) (OrbitCatalog reps) t1394 c1394 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n501)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n617)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n518)

def c1395 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1395 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1395 : Sem (PHP 5 4) (OrbitCatalog reps) t1395 c1395 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n502)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n618)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n519)

def c1396 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1396 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1396 : Sem (PHP 5 4) (OrbitCatalog reps) t1396 c1396 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n503)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n619)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n520)

def c1397 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1397 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1397 : Sem (PHP 5 4) (OrbitCatalog reps) t1397 c1397 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0213 (by decide +kernel) (by decide +kernel) n506)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n620)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n521)

def c1398 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((4,0),true),((4,3),true)}

def t1398 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1398 : Sem (PHP 5 4) (OrbitCatalog reps) t1398 c1398 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0213 (by decide +kernel) (by decide +kernel) n520)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n621)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n524)

def c1399 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1399 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1399 : Sem (PHP 5 4) (OrbitCatalog reps) t1399 c1399 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n95)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n622)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n525)

def c1400 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1400 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1400 : Sem (PHP 5 4) (OrbitCatalog reps) t1400 c1400 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n96)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n623)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n526)

def c1401 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1401 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1401 : Sem (PHP 5 4) (OrbitCatalog reps) t1401 c1401 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n97)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n624)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n527)

def c1402 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1402 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1402 : Sem (PHP 5 4) (OrbitCatalog reps) t1402 c1402 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n98)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n625)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n528)

def c1403 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1403 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1403 : Sem (PHP 5 4) (OrbitCatalog reps) t1403 c1403 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n99)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n626)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n529)

def c1404 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1404 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1404 : Sem (PHP 5 4) (OrbitCatalog reps) t1404 c1404 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n100)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n627)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n530)

def c1405 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1405 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1405 : Sem (PHP 5 4) (OrbitCatalog reps) t1405 c1405 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n101)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n628)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n531)

def c1406 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1406 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1406 : Sem (PHP 5 4) (OrbitCatalog reps) t1406 c1406 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n263)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n629)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n545)

def c1407 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1407 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1407 : Sem (PHP 5 4) (OrbitCatalog reps) t1407 c1407 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n264)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n630)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n546)

def c1408 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1408 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1408 : Sem (PHP 5 4) (OrbitCatalog reps) t1408 c1408 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n102)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n631)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n532)

def c1409 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1409 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1409 : Sem (PHP 5 4) (OrbitCatalog reps) t1409 c1409 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n103)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n632)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n533)

def c1410 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1410 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1410 : Sem (PHP 5 4) (OrbitCatalog reps) t1410 c1410 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n265)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n633)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n547)

def c1411 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1411 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1411 : Sem (PHP 5 4) (OrbitCatalog reps) t1411 c1411 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n104)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n634)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n534)

def c1412 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1412 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1412 : Sem (PHP 5 4) (OrbitCatalog reps) t1412 c1412 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n105)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n635)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n535)

def c1413 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1413 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1413 : Sem (PHP 5 4) (OrbitCatalog reps) t1413 c1413 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n106)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n636)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n536)

def c1414 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1414 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1414 : Sem (PHP 5 4) (OrbitCatalog reps) t1414 c1414 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n107)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n637)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n537)

def c1415 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1415 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1415 : Sem (PHP 5 4) (OrbitCatalog reps) t1415 c1415 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n266)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n638)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n548)

def c1416 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1416 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1416 : Sem (PHP 5 4) (OrbitCatalog reps) t1416 c1416 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n267)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n639)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n549)

def c1417 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1417 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1417 : Sem (PHP 5 4) (OrbitCatalog reps) t1417 c1417 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n355)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n640)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n552)

def c1418 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1418 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1418 : Sem (PHP 5 4) (OrbitCatalog reps) t1418 c1418 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n413)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n641)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n553)

def c1419 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1419 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1419 : Sem (PHP 5 4) (OrbitCatalog reps) t1419 c1419 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n414)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n642)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n554)

def c1420 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1420 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1420 : Sem (PHP 5 4) (OrbitCatalog reps) t1420 c1420 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n108)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n643)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n538)

def c1421 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1421 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1421 : Sem (PHP 5 4) (OrbitCatalog reps) t1421 c1421 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n109)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n644)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n539)

def c1422 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1422 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1422 : Sem (PHP 5 4) (OrbitCatalog reps) t1422 c1422 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n268)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n645)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n550)

def c1423 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1423 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1423 : Sem (PHP 5 4) (OrbitCatalog reps) t1423 c1423 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n415)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n646)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n555)

def c1424 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1424 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1424 : Sem (PHP 5 4) (OrbitCatalog reps) t1424 c1424 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n110)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n647)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n540)

def c1425 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1425 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1425 : Sem (PHP 5 4) (OrbitCatalog reps) t1425 c1425 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n111)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n648)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n541)

def c1426 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1426 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1426 : Sem (PHP 5 4) (OrbitCatalog reps) t1426 c1426 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n112)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n649)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n542)

def c1427 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1427 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1427 : Sem (PHP 5 4) (OrbitCatalog reps) t1427 c1427 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n269)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n650)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n551)

def c1428 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1428 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1428 : Sem (PHP 5 4) (OrbitCatalog reps) t1428 c1428 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n416)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n651)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n556)

def c1429 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1429 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1429 : Sem (PHP 5 4) (OrbitCatalog reps) t1429 c1429 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n113)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n652)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n543)

def c1430 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1430 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1430 : Sem (PHP 5 4) (OrbitCatalog reps) t1430 c1430 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n114)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n653)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n544)

def c1431 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1431 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1431 : Sem (PHP 5 4) (OrbitCatalog reps) t1431 c1431 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n467)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n654)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n557)

def c1432 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1432 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1432 : Sem (PHP 5 4) (OrbitCatalog reps) t1432 c1432 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n468)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n655)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n558)

def c1433 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1433 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1433 : Sem (PHP 5 4) (OrbitCatalog reps) t1433 c1433 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n469)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n656)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n559)

def c1434 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1434 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1434 : Sem (PHP 5 4) (OrbitCatalog reps) t1434 c1434 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n470)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n657)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n561)

def c1435 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1435 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1435 : Sem (PHP 5 4) (OrbitCatalog reps) t1435 c1435 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_0213 (by decide +kernel) (by decide +kernel) n482)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n658)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n566)

def c1436 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1436 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1436 : Sem (PHP 5 4) (OrbitCatalog reps) t1436 c1436 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n471)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n659)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n563)

def c1437 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1437 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1437 : Sem (PHP 5 4) (OrbitCatalog reps) t1437 c1437 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n472)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n660)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n564)

def c1438 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1438 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1438 : Sem (PHP 5 4) (OrbitCatalog reps) t1438 c1438 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n473)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n661)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n565)

def c1439 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1439 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1439 : Sem (PHP 5 4) (OrbitCatalog reps) t1439 c1439 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n504)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n662)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n567)

#print axioms n1439

end RUPResearch.KernelCoverage

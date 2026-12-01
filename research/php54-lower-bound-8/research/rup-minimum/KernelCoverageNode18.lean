import KernelCoverageNode17

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c2208 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,2),false),((4,3),true)}

def t2208 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2208 : Sem (PHP 5 4) (OrbitCatalog reps) t2208 c2208 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n1161)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n1236)
  · exact (sem_grid_rename reps p5_20314 p4_2013 (by decide +kernel) (by decide +kernel) n1203)

def c2209 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,3),true)}

def t2209 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2209 : Sem (PHP 5 4) (OrbitCatalog reps) t2209 c2209 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1064)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1237)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1227)

def c2210 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),false),((4,3),true)}

def t2210 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2210 : Sem (PHP 5 4) (OrbitCatalog reps) t2210 c2210 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2210 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2211 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,2),false),((4,3),true)}

def t2211 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2211 : Sem (PHP 5 4) (OrbitCatalog reps) t2211 c2211 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2211 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2212 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,2),false),((4,3),true)}

def t2212 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2212 : Sem (PHP 5 4) (OrbitCatalog reps) t2212 c2212 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2212 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2213 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,3),true),((4,3),true)}

def t2213 : List (Fin 5 × Fin 4) := [(0,0),(0,1)]

theorem n2213 : Sem (PHP 5 4) (OrbitCatalog reps) t2213 c2213 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1065)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1239)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1238)

def c2214 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,3),true),((4,3),true)}

def t2214 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2214 : Sem (PHP 5 4) (OrbitCatalog reps) t2214 c2214 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1066)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1265)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1254)

def c2215 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,3),true),((4,3),true)}

def t2215 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2215 : Sem (PHP 5 4) (OrbitCatalog reps) t2215 c2215 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1067)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1266)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1255)

def c2216 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,3),true),((4,3),true)}

def t2216 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2216 : Sem (PHP 5 4) (OrbitCatalog reps) t2216 c2216 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1166)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1267)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1257)

def c2217 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,3),true),((4,3),true)}

def t2217 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2217 : Sem (PHP 5 4) (OrbitCatalog reps) t2217 c2217 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1068)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1268)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1256)

def c2218 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,3),true),((4,3),true)}

def t2218 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2218 : Sem (PHP 5 4) (OrbitCatalog reps) t2218 c2218 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1069)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1269)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n1252)

def c2219 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,2),false),((3,3),true),((4,3),true)}

def t2219 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2219 : Sem (PHP 5 4) (OrbitCatalog reps) t2219 c2219 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n1167)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1270)
  · exact (sem_grid_rename reps p5_12034 p4_2013 (by decide +kernel) (by decide +kernel) n1253)

def c2220 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,3),true),((4,3),true)}

def t2220 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2220 : Sem (PHP 5 4) (OrbitCatalog reps) t2220 c2220 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1070)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1271)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1265)

def c2221 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),false),((3,3),true),((4,3),true)}

def t2221 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2221 : Sem (PHP 5 4) (OrbitCatalog reps) t2221 c2221 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c2221 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c2222 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),false),((3,3),true),((4,3),true)}

def t2222 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2222 : Sem (PHP 5 4) (OrbitCatalog reps) t2222 c2222 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c2222 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c2223 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),false),((3,3),true),((4,3),true)}

def t2223 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2223 : Sem (PHP 5 4) (OrbitCatalog reps) t2223 c2223 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c2223 ((0,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c2224 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t2224 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2224 : Sem (PHP 5 4) (OrbitCatalog reps) t2224 c2224 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1071)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1280)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1276)

def c2225 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t2225 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2225 : Sem (PHP 5 4) (OrbitCatalog reps) t2225 c2225 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1072)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1281)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1277)

def c2226 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true),((3,3),true),((4,3),true)}

def t2226 : List (Fin 5 × Fin 4) := [(0,0),(0,1)]

theorem n2226 : Sem (PHP 5 4) (OrbitCatalog reps) t2226 c2226 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1073)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1282)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n1275)

def c2227 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true),((3,3),true),((4,3),true)}

def t2227 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2227 : Sem (PHP 5 4) (OrbitCatalog reps) t2227 c2227 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1074)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1283)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1280)

def c2228 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,3),true),((3,3),true),((4,3),true)}

def t2228 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2228 : Sem (PHP 5 4) (OrbitCatalog reps) t2228 c2228 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c2228 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c2229 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t2229 : List (Fin 5 × Fin 4) := [(0,0),(0,1)]

theorem n2229 : Sem (PHP 5 4) (OrbitCatalog reps) t2229 c2229 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1075)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1285)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1284)

def c2230 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t2230 : List (Fin 5 × Fin 4) := [(0,0),(0,1)]

theorem n2230 : Sem (PHP 5 4) (OrbitCatalog reps) t2230 c2230 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1076)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1286)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1285)

def c2231 : Clause (Fin 5 × Fin 4) := {((4,0),true),((4,3),true)}

def t2231 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2231 : Sem (PHP 5 4) (OrbitCatalog reps) t2231 c2231 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1077)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1447)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1352)

def c2232 : Clause (Fin 5 × Fin 4) := {((2,0),true),((4,0),true),((4,3),true)}

def t2232 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2232 : Sem (PHP 5 4) (OrbitCatalog reps) t2232 c2232 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1078)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1448)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1353)

def c2233 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((4,0),true),((4,3),true)}

def t2233 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2233 : Sem (PHP 5 4) (OrbitCatalog reps) t2233 c2233 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1079)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1449)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1354)

def c2234 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((4,0),true),((4,3),true)}

def t2234 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2234 : Sem (PHP 5 4) (OrbitCatalog reps) t2234 c2234 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1080)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1450)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1355)

def c2235 : Clause (Fin 5 × Fin 4) := {((2,1),true),((4,0),true),((4,3),true)}

def t2235 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2235 : Sem (PHP 5 4) (OrbitCatalog reps) t2235 c2235 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n1172)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1451)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1356)

def c2236 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((4,0),true),((4,3),true)}

def t2236 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2236 : Sem (PHP 5 4) (OrbitCatalog reps) t2236 c2236 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n1173)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1452)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1357)

def c2237 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((4,0),true),((4,3),true)}

def t2237 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2237 : Sem (PHP 5 4) (OrbitCatalog reps) t2237 c2237 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n1174)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1453)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1358)

def c2238 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((4,0),true),((4,3),true)}

def t2238 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2238 : Sem (PHP 5 4) (OrbitCatalog reps) t2238 c2238 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0312 (by decide +kernel) (by decide +kernel) n1240)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1456)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1361)

def c2239 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((4,0),true),((4,3),true)}

def t2239 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2239 : Sem (PHP 5 4) (OrbitCatalog reps) t2239 c2239 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0312 (by decide +kernel) (by decide +kernel) n1241)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1457)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1362)

def c2240 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((4,0),true),((4,3),true)}

def t2240 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2240 : Sem (PHP 5 4) (OrbitCatalog reps) t2240 c2240 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_0312 (by decide +kernel) (by decide +kernel) n1272)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1459)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1364)

def c2241 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((4,0),true),((4,3),true)}

def t2241 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2241 : Sem (PHP 5 4) (OrbitCatalog reps) t2241 c2241 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1287)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1460)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1365)

def c2242 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((4,0),true),((4,3),true)}

def t2242 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2242 : Sem (PHP 5 4) (OrbitCatalog reps) t2242 c2242 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1288)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1461)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1366)

def c2243 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((4,0),true),((4,3),true)}

def t2243 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2243 : Sem (PHP 5 4) (OrbitCatalog reps) t2243 c2243 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1289)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1462)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1367)

def c2244 : Clause (Fin 5 × Fin 4) := {((2,1),false),((4,0),true),((4,3),true)}

def t2244 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2244 : Sem (PHP 5 4) (OrbitCatalog reps) t2244 c2244 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1444)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1477)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1445)

def c2245 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2245 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2245 : Sem (PHP 5 4) (OrbitCatalog reps) t2245 c2245 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1175)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1454)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1359)

def c2246 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2246 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2246 : Sem (PHP 5 4) (OrbitCatalog reps) t2246 c2246 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1176)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1455)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1360)

def c2247 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2247 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2247 : Sem (PHP 5 4) (OrbitCatalog reps) t2247 c2247 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n1242)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n1458)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n1363)

def c2248 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2248 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2248 : Sem (PHP 5 4) (OrbitCatalog reps) t2248 c2248 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n1290)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1463)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1368)

def c2249 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2249 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2249 : Sem (PHP 5 4) (OrbitCatalog reps) t2249 c2249 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n1291)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1464)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1369)

def c2250 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((4,0),true),((4,3),true)}

def t2250 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2250 : Sem (PHP 5 4) (OrbitCatalog reps) t2250 c2250 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n1292)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n1465)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n1370)

def c2251 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((4,0),true),((4,3),true)}

def t2251 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2251 : Sem (PHP 5 4) (OrbitCatalog reps) t2251 c2251 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n1293)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1466)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1371)

def c2252 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((4,0),true),((4,3),true)}

def t2252 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2252 : Sem (PHP 5 4) (OrbitCatalog reps) t2252 c2252 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n1294)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1467)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1372)

def c2253 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2253 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2253 : Sem (PHP 5 4) (OrbitCatalog reps) t2253 c2253 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n1325)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1468)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1384)

def c2254 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2254 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2254 : Sem (PHP 5 4) (OrbitCatalog reps) t2254 c2254 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02413 p4_1302 (by decide +kernel) (by decide +kernel) n1326)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1469)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1385)

def c2255 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2255 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2255 : Sem (PHP 5 4) (OrbitCatalog reps) t2255 c2255 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12403 p4_1302 (by decide +kernel) (by decide +kernel) n1327)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1470)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1386)

def c2256 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2256 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2256 : Sem (PHP 5 4) (OrbitCatalog reps) t2256 c2256 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n1332)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1471)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1387)

def c2257 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2257 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2257 : Sem (PHP 5 4) (OrbitCatalog reps) t2257 c2257 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_0213 (by decide +kernel) (by decide +kernel) n1333)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1472)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1388)

def c2258 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2258 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2258 : Sem (PHP 5 4) (OrbitCatalog reps) t2258 c2258 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n1340)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1473)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1394)

def c2259 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2259 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2259 : Sem (PHP 5 4) (OrbitCatalog reps) t2259 c2259 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n1341)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1474)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1395)

def c2260 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2260 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2260 : Sem (PHP 5 4) (OrbitCatalog reps) t2260 c2260 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0213 (by decide +kernel) (by decide +kernel) n1344)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1475)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1396)

def c2261 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2261 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2261 : Sem (PHP 5 4) (OrbitCatalog reps) t2261 c2261 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0213 (by decide +kernel) (by decide +kernel) n1347)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1476)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1398)

def c2262 : Clause (Fin 5 × Fin 4) := {((3,0),true),((4,0),true),((4,3),true)}

def t2262 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2262 : Sem (PHP 5 4) (OrbitCatalog reps) t2262 c2262 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1081)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1478)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1399)

def c2263 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((4,0),true),((4,3),true)}

def t2263 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2263 : Sem (PHP 5 4) (OrbitCatalog reps) t2263 c2263 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1082)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1479)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1400)

def c2264 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,3),true)}

def t2264 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2264 : Sem (PHP 5 4) (OrbitCatalog reps) t2264 c2264 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1083)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1480)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1401)

def c2265 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,3),true)}

def t2265 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2265 : Sem (PHP 5 4) (OrbitCatalog reps) t2265 c2265 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1084)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1481)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1402)

def c2266 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),true),((4,0),true),((4,3),true)}

def t2266 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2266 : Sem (PHP 5 4) (OrbitCatalog reps) t2266 c2266 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n1177)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1482)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1403)

def c2267 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((4,0),true),((4,3),true)}

def t2267 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2267 : Sem (PHP 5 4) (OrbitCatalog reps) t2267 c2267 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n1178)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1483)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1404)

def c2268 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((4,0),true),((4,3),true)}

def t2268 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2268 : Sem (PHP 5 4) (OrbitCatalog reps) t2268 c2268 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n1179)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1484)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1405)

def c2269 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),true),((4,0),true),((4,3),true)}

def t2269 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2269 : Sem (PHP 5 4) (OrbitCatalog reps) t2269 c2269 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0312 (by decide +kernel) (by decide +kernel) n1243)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1487)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1408)

def c2270 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,0),true),((4,0),true),((4,3),true)}

def t2270 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2270 : Sem (PHP 5 4) (OrbitCatalog reps) t2270 c2270 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0312 (by decide +kernel) (by decide +kernel) n1244)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1488)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1409)

def c2271 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),true),((4,0),true),((4,3),true)}

def t2271 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2271 : Sem (PHP 5 4) (OrbitCatalog reps) t2271 c2271 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_0312 (by decide +kernel) (by decide +kernel) n1273)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1490)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1411)

def c2272 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((4,0),true),((4,3),true)}

def t2272 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2272 : Sem (PHP 5 4) (OrbitCatalog reps) t2272 c2272 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1295)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1491)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1412)

def c2273 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((4,0),true),((4,3),true)}

def t2273 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2273 : Sem (PHP 5 4) (OrbitCatalog reps) t2273 c2273 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1296)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1492)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1413)

def c2274 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((4,0),true),((4,3),true)}

def t2274 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2274 : Sem (PHP 5 4) (OrbitCatalog reps) t2274 c2274 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n1297)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1493)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1414)

def c2275 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),true),((4,0),true),((4,3),true)}

def t2275 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2275 : Sem (PHP 5 4) (OrbitCatalog reps) t2275 c2275 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2276 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2276 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2276 : Sem (PHP 5 4) (OrbitCatalog reps) t2276 c2276 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1180)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1485)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1406)

def c2277 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2277 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2277 : Sem (PHP 5 4) (OrbitCatalog reps) t2277 c2277 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1181)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1486)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1407)

def c2278 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2278 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2278 : Sem (PHP 5 4) (OrbitCatalog reps) t2278 c2278 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n1245)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n1489)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n1410)

def c2279 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2279 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2279 : Sem (PHP 5 4) (OrbitCatalog reps) t2279 c2279 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n1298)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1494)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1415)

def c2280 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2280 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2280 : Sem (PHP 5 4) (OrbitCatalog reps) t2280 c2280 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n1299)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1495)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1416)

def c2281 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2281 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2281 : Sem (PHP 5 4) (OrbitCatalog reps) t2281 c2281 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n1300)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n1496)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n1417)

def c2282 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2282 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2282 : Sem (PHP 5 4) (OrbitCatalog reps) t2282 c2282 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n1301)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1497)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1418)

def c2283 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2283 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2283 : Sem (PHP 5 4) (OrbitCatalog reps) t2283 c2283 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n1302)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1498)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n1419)

def c2284 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2284 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2284 : Sem (PHP 5 4) (OrbitCatalog reps) t2284 c2284 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n1328)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1499)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1431)

def c2285 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2285 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2285 : Sem (PHP 5 4) (OrbitCatalog reps) t2285 c2285 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n1329)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1500)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1432)

def c2286 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2286 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2286 : Sem (PHP 5 4) (OrbitCatalog reps) t2286 c2286 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n1330)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1501)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1433)

def c2287 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2287 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2287 : Sem (PHP 5 4) (OrbitCatalog reps) t2287 c2287 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n1334)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1502)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1434)

def c2288 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2288 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2288 : Sem (PHP 5 4) (OrbitCatalog reps) t2288 c2288 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_0213 (by decide +kernel) (by decide +kernel) n1335)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1503)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1435)

def c2289 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2289 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2289 : Sem (PHP 5 4) (OrbitCatalog reps) t2289 c2289 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n1342)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1504)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1439)

def c2290 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2290 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2290 : Sem (PHP 5 4) (OrbitCatalog reps) t2290 c2290 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n1343)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1505)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1440)

def c2291 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2291 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2291 : Sem (PHP 5 4) (OrbitCatalog reps) t2291 c2291 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0213 (by decide +kernel) (by decide +kernel) n1345)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1506)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1441)

def c2292 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((4,0),true),((4,3),true)}

def t2292 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2292 : Sem (PHP 5 4) (OrbitCatalog reps) t2292 c2292 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0213 (by decide +kernel) (by decide +kernel) n1348)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1507)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1443)

def c2293 : Clause (Fin 5 × Fin 4) := {((3,0),false),((4,0),true),((4,3),true)}

def t2293 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2293 : Sem (PHP 5 4) (OrbitCatalog reps) t2293 c2293 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2293 ((4,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2294 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),false),((4,0),true),((4,3),true)}

def t2294 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2294 : Sem (PHP 5 4) (OrbitCatalog reps) t2294 c2294 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2294 ((4,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2295 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),false),((4,0),true),((4,3),true)}

def t2295 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2295 : Sem (PHP 5 4) (OrbitCatalog reps) t2295 c2295 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2295 ((4,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2296 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),false),((4,0),true),((4,3),true)}

def t2296 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2296 : Sem (PHP 5 4) (OrbitCatalog reps) t2296 c2296 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2296 ((4,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2297 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),false),((4,0),true),((4,3),true)}

def t2297 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2297 : Sem (PHP 5 4) (OrbitCatalog reps) t2297 c2297 := by
  apply sem_subhit (M := {((2,1),false),((3,0),false),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01423, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2298 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),false),((4,0),true),((4,3),true)}

def t2298 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2298 : Sem (PHP 5 4) (OrbitCatalog reps) t2298 c2298 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2298 ((4,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2299 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,0),false),((4,0),true),((4,3),true)}

def t2299 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2299 : Sem (PHP 5 4) (OrbitCatalog reps) t2299 c2299 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2299 ((4,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2300 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),false),((4,0),true),((4,3),true)}

def t2300 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2300 : Sem (PHP 5 4) (OrbitCatalog reps) t2300 c2300 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2300 ((4,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2301 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((4,0),true),((4,3),true)}

def t2301 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2301 : Sem (PHP 5 4) (OrbitCatalog reps) t2301 c2301 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2302 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((4,0),true),((4,3),true)}

def t2302 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2302 : Sem (PHP 5 4) (OrbitCatalog reps) t2302 c2302 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2303 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((4,0),true),((4,3),true)}

def t2303 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2303 : Sem (PHP 5 4) (OrbitCatalog reps) t2303 c2303 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2304 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((4,0),true),((4,3),true)}

def t2304 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2304 : Sem (PHP 5 4) (OrbitCatalog reps) t2304 c2304 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2305 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2305 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2305 : Sem (PHP 5 4) (OrbitCatalog reps) t2305 c2305 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1085)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1544)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1517)

def c2306 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2306 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2306 : Sem (PHP 5 4) (OrbitCatalog reps) t2306 c2306 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1086)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1545)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1518)

def c2307 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,3),true),((4,0),true),((4,3),true)}

def t2307 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2307 : Sem (PHP 5 4) (OrbitCatalog reps) t2307 c2307 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1182)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1546)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1519)

def c2308 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((3,3),true),((4,0),true),((4,3),true)}

def t2308 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2308 : Sem (PHP 5 4) (OrbitCatalog reps) t2308 c2308 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1303)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1547)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1520)

def c2309 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((3,3),true),((4,0),true),((4,3),true)}

def t2309 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2309 : Sem (PHP 5 4) (OrbitCatalog reps) t2309 c2309 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1304)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1548)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1521)

def c2310 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((3,3),true),((4,0),true),((4,3),true)}

def t2310 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2310 : Sem (PHP 5 4) (OrbitCatalog reps) t2310 c2310 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n1508)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1551)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1524)

def c2311 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t2311 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2311 : Sem (PHP 5 4) (OrbitCatalog reps) t2311 c2311 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1305)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1549)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1522)

def c2312 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t2312 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2312 : Sem (PHP 5 4) (OrbitCatalog reps) t2312 c2312 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1306)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1550)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1523)

def c2313 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2313 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2313 : Sem (PHP 5 4) (OrbitCatalog reps) t2313 c2313 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1087)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1552)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1527)

def c2314 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2314 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2314 : Sem (PHP 5 4) (OrbitCatalog reps) t2314 c2314 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1088)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1553)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1528)

def c2315 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2315 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2315 : Sem (PHP 5 4) (OrbitCatalog reps) t2315 c2315 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1089)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1554)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1529)

def c2316 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2316 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2316 : Sem (PHP 5 4) (OrbitCatalog reps) t2316 c2316 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1183)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1555)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1530)

def c2317 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2317 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2317 : Sem (PHP 5 4) (OrbitCatalog reps) t2317 c2317 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1184)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1556)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1531)

def c2318 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2318 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2318 : Sem (PHP 5 4) (OrbitCatalog reps) t2318 c2318 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n1246)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1558)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1533)

def c2319 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2319 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2319 : Sem (PHP 5 4) (OrbitCatalog reps) t2319 c2319 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1307)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1559)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1534)

def c2320 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2320 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2320 : Sem (PHP 5 4) (OrbitCatalog reps) t2320 c2320 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n1308)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1560)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1535)

def c2321 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2321 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2321 : Sem (PHP 5 4) (OrbitCatalog reps) t2321 c2321 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n1509)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1563)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1538)

def c2322 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2322 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2322 : Sem (PHP 5 4) (OrbitCatalog reps) t2322 c2322 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1185)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1557)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1532)

def c2323 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2323 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2323 : Sem (PHP 5 4) (OrbitCatalog reps) t2323 c2323 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1309)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1561)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1536)

def c2324 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2324 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2324 : Sem (PHP 5 4) (OrbitCatalog reps) t2324 c2324 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n1310)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1562)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n1537)

def c2325 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2325 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2325 : Sem (PHP 5 4) (OrbitCatalog reps) t2325 c2325 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_1302 (by decide +kernel) (by decide +kernel) n1331)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1564)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1540)

def c2326 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2326 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2326 : Sem (PHP 5 4) (OrbitCatalog reps) t2326 c2326 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_1302 (by decide +kernel) (by decide +kernel) n1512)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1565)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1541)

def c2327 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2327 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2327 : Sem (PHP 5 4) (OrbitCatalog reps) t2327 c2327 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n1514)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1566)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n1543)

def c2328 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,3),true),((4,0),true),((4,3),true)}

def t2328 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2328 : Sem (PHP 5 4) (OrbitCatalog reps) t2328 c2328 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2328 ((4,0),true) [({((2,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2329 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),false),((3,3),true),((4,0),true),((4,3),true)}

def t2329 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2329 : Sem (PHP 5 4) (OrbitCatalog reps) t2329 c2329 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c2329 ((1,0),true) [({((1,0),false),((2,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c2330 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((3,3),true),((4,0),true),((4,3),true)}

def t2330 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2330 : Sem (PHP 5 4) (OrbitCatalog reps) t2330 c2330 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2330 ((4,0),true) [({((2,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2331 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),false),((3,3),true),((4,0),true),((4,3),true)}

def t2331 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2331 : Sem (PHP 5 4) (OrbitCatalog reps) t2331 c2331 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c2331 ((0,0),true) [({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((2,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c2332 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((3,3),true),((4,0),true),((4,3),true)}

def t2332 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2332 : Sem (PHP 5 4) (OrbitCatalog reps) t2332 c2332 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2332 ((4,0),true) [({((2,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2333 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),false),((3,3),true),((4,0),true),((4,3),true)}

def t2333 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2333 : Sem (PHP 5 4) (OrbitCatalog reps) t2333 c2333 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2333 ((4,0),true) [({((2,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2334 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),false),((3,3),true),((4,0),true),((4,3),true)}

def t2334 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2334 : Sem (PHP 5 4) (OrbitCatalog reps) t2334 c2334 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c2334 ((3,3),true) [({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((2,0),false)},((0,0),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false)),({((0,3),false),((1,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c2335 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),false),((3,3),true),((4,0),true),((4,3),true)}

def t2335 : List (Fin 5 × Fin 4) := [(2,1),(2,2)]

theorem n2335 : Sem (PHP 5 4) (OrbitCatalog reps) t2335 c2335 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

#print axioms n2335

end RUPResearch.KernelCoverage

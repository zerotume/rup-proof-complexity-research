import KernelCoverageNode9

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c1184 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1184 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1184 : Sem (PHP 5 4) (OrbitCatalog reps) t1184 c1184 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n58)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n284)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n264)

def c1185 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1185 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1185 : Sem (PHP 5 4) (OrbitCatalog reps) t1185 c1185 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n239)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n285)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n280)

def c1186 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1186 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1186 : Sem (PHP 5 4) (OrbitCatalog reps) t1186 c1186 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_1302 (by decide +kernel) (by decide +kernel) n58)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n286)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n265)

def c1187 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1187 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1187 : Sem (PHP 5 4) (OrbitCatalog reps) t1187 c1187 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n59)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n288)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n240)

def c1188 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1188 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1188 : Sem (PHP 5 4) (OrbitCatalog reps) t1188 c1188 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0312 (by decide +kernel) (by decide +kernel) n60)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n289)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n241)

def c1189 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1189 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1189 : Sem (PHP 5 4) (OrbitCatalog reps) t1189 c1189 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n240)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n290)
  · exact (sem_grid_rename reps p5_23014 p4_0213 (by decide +kernel) (by decide +kernel) n252)

def c1190 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1190 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1190 : Sem (PHP 5 4) (OrbitCatalog reps) t1190 c1190 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n60)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n291)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n266)

def c1191 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1191 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1191 : Sem (PHP 5 4) (OrbitCatalog reps) t1191 c1191 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n61)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n292)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n267)

def c1192 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1192 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1192 : Sem (PHP 5 4) (OrbitCatalog reps) t1192 c1192 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n241)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n293)
  · exact (sem_grid_rename reps p5_23014 p4_0213 (by decide +kernel) (by decide +kernel) n281)

def c1193 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1193 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1193 : Sem (PHP 5 4) (OrbitCatalog reps) t1193 c1193 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n62)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n294)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n268)

def c1194 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1194 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1194 : Sem (PHP 5 4) (OrbitCatalog reps) t1194 c1194 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n63)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n295)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n242)

def c1195 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1195 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1195 : Sem (PHP 5 4) (OrbitCatalog reps) t1195 c1195 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n64)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n296)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n269)

def c1196 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,2),true),((4,3),true)}

def t1196 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1196 : Sem (PHP 5 4) (OrbitCatalog reps) t1196 c1196 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n66)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n297)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n243)

def c1197 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,0),false),((3,2),true),((4,3),true)}

def t1197 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1197 : Sem (PHP 5 4) (OrbitCatalog reps) t1197 c1197 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n243)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n298)
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n253)

def c1198 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),false),((3,2),true),((4,3),true)}

def t1198 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1198 : Sem (PHP 5 4) (OrbitCatalog reps) t1198 c1198 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n67)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n299)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n244)

def c1199 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,2),true),((3,0),false),((3,2),true),((4,3),true)}

def t1199 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1199 : Sem (PHP 5 4) (OrbitCatalog reps) t1199 c1199 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n244)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n301)
  · exact (sem_grid_rename reps p5_23014 p4_0213 (by decide +kernel) (by decide +kernel) n254)

def c1200 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),false),((3,2),true),((4,3),true)}

def t1200 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1200 : Sem (PHP 5 4) (OrbitCatalog reps) t1200 c1200 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n68)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n302)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n246)

def c1201 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),true),((4,3),true)}

def t1201 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1201 : Sem (PHP 5 4) (OrbitCatalog reps) t1201 c1201 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n49)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n297)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n270)

def c1202 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,2),true),((4,3),true)}

def t1202 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1202 : Sem (PHP 5 4) (OrbitCatalog reps) t1202 c1202 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n51)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n299)
  · exact (sem_grid_rename reps p5_02134 p4_2103 (by decide +kernel) (by decide +kernel) n271)

def c1203 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,2),true),((3,2),true),((4,3),true)}

def t1203 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1203 : Sem (PHP 5 4) (OrbitCatalog reps) t1203 c1203 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n235)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n300)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n282)

def c1204 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,2),true),((4,3),true)}

def t1204 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1204 : Sem (PHP 5 4) (OrbitCatalog reps) t1204 c1204 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n52)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n302)
  · exact (sem_grid_rename reps p5_20134 p4_2103 (by decide +kernel) (by decide +kernel) n272)

def c1205 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),true),((4,3),true)}

def t1205 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1205 : Sem (PHP 5 4) (OrbitCatalog reps) t1205 c1205 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n53)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n323)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n306)

def c1206 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((3,2),true),((4,3),true)}

def t1206 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1206 : Sem (PHP 5 4) (OrbitCatalog reps) t1206 c1206 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n54)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n324)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n307)

def c1207 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,3),true)}

def t1207 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1207 : Sem (PHP 5 4) (OrbitCatalog reps) t1207 c1207 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n55)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n325)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n308)

def c1208 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,3),true)}

def t1208 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1208 : Sem (PHP 5 4) (OrbitCatalog reps) t1208 c1208 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n56)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n326)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n309)

def c1209 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1209 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1209 : Sem (PHP 5 4) (OrbitCatalog reps) t1209 c1209 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n57)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n327)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n310)

def c1210 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1210 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1210 : Sem (PHP 5 4) (OrbitCatalog reps) t1210 c1210 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n239)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n328)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n319)

def c1211 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1211 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1211 : Sem (PHP 5 4) (OrbitCatalog reps) t1211 c1211 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n58)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n329)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n311)

def c1212 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1212 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1212 : Sem (PHP 5 4) (OrbitCatalog reps) t1212 c1212 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n59)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n330)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n312)

def c1213 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1213 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1213 : Sem (PHP 5 4) (OrbitCatalog reps) t1213 c1213 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n240)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n331)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n320)

def c1214 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1214 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1214 : Sem (PHP 5 4) (OrbitCatalog reps) t1214 c1214 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n60)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n332)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n313)

def c1215 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1215 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1215 : Sem (PHP 5 4) (OrbitCatalog reps) t1215 c1215 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n241)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n333)
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n321)

def c1216 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1216 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1216 : Sem (PHP 5 4) (OrbitCatalog reps) t1216 c1216 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n61)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n334)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n314)

def c1217 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1217 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1217 : Sem (PHP 5 4) (OrbitCatalog reps) t1217 c1217 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n62)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n335)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n315)

def c1218 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1218 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1218 : Sem (PHP 5 4) (OrbitCatalog reps) t1218 c1218 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n63)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n336)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n316)

def c1219 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1219 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1219 : Sem (PHP 5 4) (OrbitCatalog reps) t1219 c1219 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n242)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n337)
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n322)

def c1220 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1220 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1220 : Sem (PHP 5 4) (OrbitCatalog reps) t1220 c1220 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n64)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n338)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n317)

def c1221 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t1221 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1221 : Sem (PHP 5 4) (OrbitCatalog reps) t1221 c1221 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n65)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n339)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n318)

def c1222 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t1222 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1222 : Sem (PHP 5 4) (OrbitCatalog reps) t1222 c1222 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n67)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n340)
  · exact (sem_grid_rename reps p5_01324 p4_2103 (by decide +kernel) (by decide +kernel) n275)

def c1223 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t1223 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1223 : Sem (PHP 5 4) (OrbitCatalog reps) t1223 c1223 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n244)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n341)
  · exact (sem_grid_rename reps p5_02314 p4_2103 (by decide +kernel) (by decide +kernel) n283)

def c1224 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t1224 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1224 : Sem (PHP 5 4) (OrbitCatalog reps) t1224 c1224 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n68)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n342)
  · exact (sem_grid_rename reps p5_01324 p4_2103 (by decide +kernel) (by decide +kernel) n276)

def c1225 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t1225 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1225 : Sem (PHP 5 4) (OrbitCatalog reps) t1225 c1225 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n246)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n343)
  · exact (sem_grid_rename reps p5_20314 p4_2103 (by decide +kernel) (by decide +kernel) n284)

def c1226 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t1226 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1226 : Sem (PHP 5 4) (OrbitCatalog reps) t1226 c1226 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n69)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n344)
  · exact (sem_grid_rename reps p5_01324 p4_2103 (by decide +kernel) (by decide +kernel) n277)

def c1227 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),true),((4,3),true)}

def t1227 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1227 : Sem (PHP 5 4) (OrbitCatalog reps) t1227 c1227 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n66)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n345)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n323)

def c1228 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t1228 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1228 : Sem (PHP 5 4) (OrbitCatalog reps) t1228 c1228 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n67)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n346)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n324)

def c1229 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t1229 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1229 : Sem (PHP 5 4) (OrbitCatalog reps) t1229 c1229 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c1229 ((1,1),true) [({((1,1),false),((3,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c1230 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t1230 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1230 : Sem (PHP 5 4) (OrbitCatalog reps) t1230 c1230 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c1230 ((1,1),true) [({((1,1),false),((3,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c1231 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t1231 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1231 : Sem (PHP 5 4) (OrbitCatalog reps) t1231 c1231 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n68)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n347)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n325)

def c1232 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t1232 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1232 : Sem (PHP 5 4) (OrbitCatalog reps) t1232 c1232 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c1232 ((0,1),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c1233 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t1233 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1233 : Sem (PHP 5 4) (OrbitCatalog reps) t1233 c1233 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n69)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n348)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n326)

def c1234 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),false),((4,3),true)}

def t1234 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1234 : Sem (PHP 5 4) (OrbitCatalog reps) t1234 c1234 := by
  apply sem_subhit (M := {((2,1),false),((3,2),false),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01432, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1235 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),false),((3,2),false),((4,3),true)}

def t1235 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1235 : Sem (PHP 5 4) (OrbitCatalog reps) t1235 c1235 := by
  apply sem_subhit (M := {((2,1),false),((3,2),false),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01432, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1236 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),false),((3,2),false),((4,3),true)}

def t1236 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1236 : Sem (PHP 5 4) (OrbitCatalog reps) t1236 c1236 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c1237 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),false),((4,3),true)}

def t1237 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1237 : Sem (PHP 5 4) (OrbitCatalog reps) t1237 c1237 := by
  apply sem_subhit (M := {((3,1),false),((3,2),false),((4,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01243, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1238 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,3),true),((4,3),true)}

def t1238 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1238 : Sem (PHP 5 4) (OrbitCatalog reps) t1238 c1238 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3201 (by decide +kernel) (by decide +kernel) n50)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n350)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n349)

def c1239 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,3),true),((4,3),true)}

def t1239 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1239 : Sem (PHP 5 4) (OrbitCatalog reps) t1239 c1239 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n72)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n351)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n350)

def c1240 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t1240 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1240 : Sem (PHP 5 4) (OrbitCatalog reps) t1240 c1240 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n73)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n356)
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n250)

def c1241 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t1241 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1241 : Sem (PHP 5 4) (OrbitCatalog reps) t1241 c1241 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0312 (by decide +kernel) (by decide +kernel) n74)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n357)
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n251)

def c1242 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t1242 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1242 : Sem (PHP 5 4) (OrbitCatalog reps) t1242 c1242 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n250)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n358)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n349)

def c1243 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t1243 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1243 : Sem (PHP 5 4) (OrbitCatalog reps) t1243 c1243 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n74)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n359)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n352)

def c1244 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t1244 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1244 : Sem (PHP 5 4) (OrbitCatalog reps) t1244 c1244 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n75)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n360)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n353)

def c1245 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t1245 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1245 : Sem (PHP 5 4) (OrbitCatalog reps) t1245 c1245 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n251)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n361)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n354)

def c1246 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t1246 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1246 : Sem (PHP 5 4) (OrbitCatalog reps) t1246 c1246 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n76)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n362)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n354)

def c1247 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t1247 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1247 : Sem (PHP 5 4) (OrbitCatalog reps) t1247 c1247 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n77)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n363)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n252)

def c1248 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t1248 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1248 : Sem (PHP 5 4) (OrbitCatalog reps) t1248 c1248 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n78)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n364)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n355)

def c1249 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,2),true),((3,3),true),((4,3),true)}

def t1249 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1249 : Sem (PHP 5 4) (OrbitCatalog reps) t1249 c1249 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n80)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n365)
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n253)

def c1250 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),false),((2,2),true),((3,3),true),((4,3),true)}

def t1250 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1250 : Sem (PHP 5 4) (OrbitCatalog reps) t1250 c1250 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n253)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n366)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n350)

def c1251 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),false),((2,2),true),((3,3),true),((4,3),true)}

def t1251 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1251 : Sem (PHP 5 4) (OrbitCatalog reps) t1251 c1251 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n81)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n367)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n254)

def c1252 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t1252 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1252 : Sem (PHP 5 4) (OrbitCatalog reps) t1252 c1252 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3021 (by decide +kernel) (by decide +kernel) n51)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n365)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n356)

def c1253 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,3),true),((4,3),true)}

def t1253 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1253 : Sem (PHP 5 4) (OrbitCatalog reps) t1253 c1253 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n72)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n367)
  · exact (sem_grid_rename reps p5_10234 p4_2103 (by decide +kernel) (by decide +kernel) n357)

def c1254 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t1254 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1254 : Sem (PHP 5 4) (OrbitCatalog reps) t1254 c1254 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n73)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n377)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n369)

def c1255 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t1255 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1255 : Sem (PHP 5 4) (OrbitCatalog reps) t1255 c1255 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n74)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n378)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n370)

def c1256 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t1256 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1256 : Sem (PHP 5 4) (OrbitCatalog reps) t1256 c1256 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n75)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n379)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n371)

def c1257 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t1257 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1257 : Sem (PHP 5 4) (OrbitCatalog reps) t1257 c1257 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n76)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n380)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n372)

def c1258 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t1258 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1258 : Sem (PHP 5 4) (OrbitCatalog reps) t1258 c1258 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n77)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n381)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n373)

def c1259 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t1259 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1259 : Sem (PHP 5 4) (OrbitCatalog reps) t1259 c1259 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n252)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n382)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n376)

def c1260 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t1260 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1260 : Sem (PHP 5 4) (OrbitCatalog reps) t1260 c1260 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n78)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n383)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n374)

def c1261 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t1261 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1261 : Sem (PHP 5 4) (OrbitCatalog reps) t1261 c1261 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n79)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n384)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n375)

def c1262 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t1262 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1262 : Sem (PHP 5 4) (OrbitCatalog reps) t1262 c1262 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n81)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n385)
  · exact (sem_grid_rename reps p5_02134 p4_2103 (by decide +kernel) (by decide +kernel) n359)

def c1263 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t1263 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1263 : Sem (PHP 5 4) (OrbitCatalog reps) t1263 c1263 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n254)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n386)
  · exact (sem_grid_rename reps p5_12034 p4_2103 (by decide +kernel) (by decide +kernel) n362)

def c1264 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t1264 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1264 : Sem (PHP 5 4) (OrbitCatalog reps) t1264 c1264 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n82)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n387)
  · exact (sem_grid_rename reps p5_02134 p4_2103 (by decide +kernel) (by decide +kernel) n360)

def c1265 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t1265 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1265 : Sem (PHP 5 4) (OrbitCatalog reps) t1265 c1265 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n80)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n388)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n377)

def c1266 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t1266 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1266 : Sem (PHP 5 4) (OrbitCatalog reps) t1266 c1266 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n81)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n389)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n378)

def c1267 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t1267 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1267 : Sem (PHP 5 4) (OrbitCatalog reps) t1267 c1267 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c1267 ((0,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c1268 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t1268 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1268 : Sem (PHP 5 4) (OrbitCatalog reps) t1268 c1268 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n82)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n390)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n379)

def c1269 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),false),((3,3),true),((4,3),true)}

def t1269 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1269 : Sem (PHP 5 4) (OrbitCatalog reps) t1269 c1269 := by
  apply sem_subhit (M := {((1,1),false),((2,2),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1270 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,2),false),((3,3),true),((4,3),true)}

def t1270 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1270 : Sem (PHP 5 4) (OrbitCatalog reps) t1270 c1270 := by
  apply sem_subhit (M := {((1,1),false),((2,2),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1271 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),false),((3,3),true),((4,3),true)}

def t1271 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1271 : Sem (PHP 5 4) (OrbitCatalog reps) t1271 c1271 := by
  apply sem_subhit (M := {((2,1),false),((2,2),false),((3,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1272 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t1272 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1272 : Sem (PHP 5 4) (OrbitCatalog reps) t1272 c1272 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n85)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n392)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n257)

def c1273 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t1273 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1273 : Sem (PHP 5 4) (OrbitCatalog reps) t1273 c1273 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n86)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n393)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n391)

def c1274 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t1274 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1274 : Sem (PHP 5 4) (OrbitCatalog reps) t1274 c1274 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n88)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n394)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n258)

def c1275 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t1275 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1275 : Sem (PHP 5 4) (OrbitCatalog reps) t1275 c1275 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3021 (by decide +kernel) (by decide +kernel) n52)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n394)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n392)

def c1276 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t1276 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1276 : Sem (PHP 5 4) (OrbitCatalog reps) t1276 c1276 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n85)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n398)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n395)

def c1277 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t1277 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1277 : Sem (PHP 5 4) (OrbitCatalog reps) t1277 c1277 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n86)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n399)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n396)

def c1278 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t1278 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1278 : Sem (PHP 5 4) (OrbitCatalog reps) t1278 c1278 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n87)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n400)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n397)

def c1279 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t1279 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1279 : Sem (PHP 5 4) (OrbitCatalog reps) t1279 c1279 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n89)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n401)
  · exact (sem_grid_rename reps p5_10234 p4_2103 (by decide +kernel) (by decide +kernel) n393)

def c1280 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t1280 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1280 : Sem (PHP 5 4) (OrbitCatalog reps) t1280 c1280 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n88)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n402)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n398)

def c1281 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t1281 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1281 : Sem (PHP 5 4) (OrbitCatalog reps) t1281 c1281 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n89)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n403)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n399)

def c1282 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),false),((2,3),true),((3,3),true),((4,3),true)}

def t1282 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1282 : Sem (PHP 5 4) (OrbitCatalog reps) t1282 c1282 := by
  apply sem_subhit (M := {((0,1),false),((1,2),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1283 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),false),((2,3),true),((3,3),true),((4,3),true)}

def t1283 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1283 : Sem (PHP 5 4) (OrbitCatalog reps) t1283 c1283 := by
  apply sem_subhit (M := {((1,1),false),((1,2),false),((2,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1284 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t1284 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1284 : Sem (PHP 5 4) (OrbitCatalog reps) t1284 c1284 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n92)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n405)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n404)

def c1285 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t1285 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1285 : Sem (PHP 5 4) (OrbitCatalog reps) t1285 c1285 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n93)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n406)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n405)

def c1286 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false),((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t1286 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1286 : Sem (PHP 5 4) (OrbitCatalog reps) t1286 c1286 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((1,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1287 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1287 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1287 : Sem (PHP 5 4) (OrbitCatalog reps) t1287 c1287 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n95)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n417)
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n260)

def c1288 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1288 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1288 : Sem (PHP 5 4) (OrbitCatalog reps) t1288 c1288 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0312 (by decide +kernel) (by decide +kernel) n96)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n418)
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n261)

def c1289 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1289 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1289 : Sem (PHP 5 4) (OrbitCatalog reps) t1289 c1289 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0312 (by decide +kernel) (by decide +kernel) n97)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n419)
  · exact (sem_grid_rename reps p5_01423 p4_0312 (by decide +kernel) (by decide +kernel) n262)

def c1290 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1290 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1290 : Sem (PHP 5 4) (OrbitCatalog reps) t1290 c1290 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n260)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n420)
  · exact (sem_grid_rename reps p5_03412 p4_0312 (by decide +kernel) (by decide +kernel) n352)

def c1291 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1291 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1291 : Sem (PHP 5 4) (OrbitCatalog reps) t1291 c1291 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_14023 p4_0312 (by decide +kernel) (by decide +kernel) n261)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n421)
  · exact (sem_grid_rename reps p5_03412 p4_0312 (by decide +kernel) (by decide +kernel) n353)

def c1292 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1292 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1292 : Sem (PHP 5 4) (OrbitCatalog reps) t1292 c1292 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n352)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n422)
  · exact (sem_grid_rename reps p5_23401 p4_0312 (by decide +kernel) (by decide +kernel) n391)

def c1293 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1293 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1293 : Sem (PHP 5 4) (OrbitCatalog reps) t1293 c1293 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0123 (by decide +kernel) (by decide +kernel) n407)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n423)
  · exact (sem_grid_rename reps p5_02134 p4_0123 (by decide +kernel) (by decide +kernel) n410)

def c1294 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1294 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1294 : Sem (PHP 5 4) (OrbitCatalog reps) t1294 c1294 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0123 (by decide +kernel) (by decide +kernel) n408)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n424)
  · exact (sem_grid_rename reps p5_02134 p4_0123 (by decide +kernel) (by decide +kernel) n411)

def c1295 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1295 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1295 : Sem (PHP 5 4) (OrbitCatalog reps) t1295 c1295 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n96)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n425)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n407)

def c1296 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1296 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1296 : Sem (PHP 5 4) (OrbitCatalog reps) t1296 c1296 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n97)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n426)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n408)

def c1297 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1297 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1297 : Sem (PHP 5 4) (OrbitCatalog reps) t1297 c1297 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n98)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n427)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n409)

def c1298 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1298 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1298 : Sem (PHP 5 4) (OrbitCatalog reps) t1298 c1298 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n261)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n428)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n410)

def c1299 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1299 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1299 : Sem (PHP 5 4) (OrbitCatalog reps) t1299 c1299 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n262)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n429)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n411)

def c1300 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1300 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1300 : Sem (PHP 5 4) (OrbitCatalog reps) t1300 c1300 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n353)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n430)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n412)

def c1301 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1301 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1301 : Sem (PHP 5 4) (OrbitCatalog reps) t1301 c1301 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0123 (by decide +kernel) (by decide +kernel) n408)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n431)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n413)

def c1302 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1302 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1302 : Sem (PHP 5 4) (OrbitCatalog reps) t1302 c1302 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0123 (by decide +kernel) (by decide +kernel) n409)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n432)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n414)

def c1303 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1303 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1303 : Sem (PHP 5 4) (OrbitCatalog reps) t1303 c1303 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n99)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n435)
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n263)

def c1304 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1304 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1304 : Sem (PHP 5 4) (OrbitCatalog reps) t1304 c1304 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0312 (by decide +kernel) (by decide +kernel) n100)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n436)
  · exact (sem_grid_rename reps p5_04123 p4_0312 (by decide +kernel) (by decide +kernel) n264)

def c1305 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1305 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1305 : Sem (PHP 5 4) (OrbitCatalog reps) t1305 c1305 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n263)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n437)
  · exact (sem_grid_rename reps p5_34012 p4_0312 (by decide +kernel) (by decide +kernel) n354)

def c1306 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1306 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1306 : Sem (PHP 5 4) (OrbitCatalog reps) t1306 c1306 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n410)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n438)
  · exact (sem_grid_rename reps p5_10234 p4_0123 (by decide +kernel) (by decide +kernel) n433)

def c1307 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1307 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1307 : Sem (PHP 5 4) (OrbitCatalog reps) t1307 c1307 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n100)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n439)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n410)

def c1308 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1308 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1308 : Sem (PHP 5 4) (OrbitCatalog reps) t1308 c1308 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n101)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n440)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n411)

def c1309 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1309 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1309 : Sem (PHP 5 4) (OrbitCatalog reps) t1309 c1309 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n264)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n441)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n433)

def c1310 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1310 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1310 : Sem (PHP 5 4) (OrbitCatalog reps) t1310 c1310 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n411)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n442)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n434)

def c1311 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t1311 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1311 : Sem (PHP 5 4) (OrbitCatalog reps) t1311 c1311 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n102)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n443)
  · exact (sem_grid_rename reps p5_40123 p4_0312 (by decide +kernel) (by decide +kernel) n265)

#print axioms n1311

end RUPResearch.KernelCoverage

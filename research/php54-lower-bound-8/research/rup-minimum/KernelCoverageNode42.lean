import KernelCoverageNode41

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c5280 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true)}

def t5280 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5280 : Sem (PHP 5 4) (OrbitCatalog reps) t5280 c5280 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5216)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5232)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5231)

def c5281 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true)}

def t5281 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5281 : Sem (PHP 5 4) (OrbitCatalog reps) t5281 c5281 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5217)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5233)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5232)

def c5282 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true)}

def t5282 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5282 : Sem (PHP 5 4) (OrbitCatalog reps) t5282 c5282 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n5218)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5236)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5234)

def c5283 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true)}

def t5283 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5283 : Sem (PHP 5 4) (OrbitCatalog reps) t5283 c5283 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n5219)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5237)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5235)

def c5284 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),true),((1,3),true)}

def t5284 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5284 : Sem (PHP 5 4) (OrbitCatalog reps) t5284 c5284 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c5284 ((1,0),true) [({((0,0),false),((1,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c5285 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),true)}

def t5285 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5285 : Sem (PHP 5 4) (OrbitCatalog reps) t5285 c5285 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n5220)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5239)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5238)

def c5286 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,3),true)}

def t5286 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5286 : Sem (PHP 5 4) (OrbitCatalog reps) t5286 c5286 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5241)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5243)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5242)

def c5287 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((1,3),true)}

def t5287 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5287 : Sem (PHP 5 4) (OrbitCatalog reps) t5287 c5287 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5242)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5245)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5244)

def c5288 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,1),true),((1,3),true)}

def t5288 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5288 : Sem (PHP 5 4) (OrbitCatalog reps) t5288 c5288 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c5288 ((1,1),true) [({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c5289 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,3),true)}

def t5289 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5289 : Sem (PHP 5 4) (OrbitCatalog reps) t5289 c5289 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5246)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5248)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5247)

def c5290 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true)}

def t5290 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5290 : Sem (PHP 5 4) (OrbitCatalog reps) t5290 c5290 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5221)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5252)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5249)

def c5291 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true)}

def t5291 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5291 : Sem (PHP 5 4) (OrbitCatalog reps) t5291 c5291 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5222)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5259)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5253)

def c5292 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((1,3),true)}

def t5292 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5292 : Sem (PHP 5 4) (OrbitCatalog reps) t5292 c5292 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5223)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5260)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5254)

def c5293 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,2),true),((1,3),true)}

def t5293 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5293 : Sem (PHP 5 4) (OrbitCatalog reps) t5293 c5293 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5224)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5261)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5255)

def c5294 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((0,3),true),((1,2),true),((1,3),true)}

def t5294 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5294 : Sem (PHP 5 4) (OrbitCatalog reps) t5294 c5294 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3201 (by decide +kernel) (by decide +kernel) n5244)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5262)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5256)

def c5295 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,2),false),((1,3),true)}

def t5295 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5295 : Sem (PHP 5 4) (OrbitCatalog reps) t5295 c5295 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5225)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5263)
  · exact (sem_grid_rename reps p5_10234 p4_3021 (by decide +kernel) (by decide +kernel) n5250)

def c5296 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,2),false),((1,3),true)}

def t5296 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5296 : Sem (PHP 5 4) (OrbitCatalog reps) t5296 c5296 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n5247)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5264)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5257)

def c5297 : Clause (Fin 5 × Fin 4) := {((1,2),false),((1,3),true)}

def t5297 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5297 : Sem (PHP 5 4) (OrbitCatalog reps) t5297 c5297 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5226)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5267)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5259)

def c5298 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,2),false),((1,3),true)}

def t5298 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5298 : Sem (PHP 5 4) (OrbitCatalog reps) t5298 c5298 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5227)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5268)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5260)

def c5299 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,2),false),((1,3),true)}

def t5299 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5299 : Sem (PHP 5 4) (OrbitCatalog reps) t5299 c5299 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c5299 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c5300 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((0,3),true),((1,2),false),((1,3),true)}

def t5300 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5300 : Sem (PHP 5 4) (OrbitCatalog reps) t5300 c5300 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c5300 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c5301 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),false)}

def t5301 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5301 : Sem (PHP 5 4) (OrbitCatalog reps) t5301 c5301 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5228)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5269)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5252)

def c5302 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),true),((1,3),false)}

def t5302 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5302 : Sem (PHP 5 4) (OrbitCatalog reps) t5302 c5302 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c5302 ((1,0),true) [({((0,0),false),((1,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c5303 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),false)}

def t5303 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5303 : Sem (PHP 5 4) (OrbitCatalog reps) t5303 c5303 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n5229)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5270)
  · exact (sem_grid_rename reps p5_10234 p4_1302 (by decide +kernel) (by decide +kernel) n5240)

def c5304 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((1,3),false)}

def t5304 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5304 : Sem (PHP 5 4) (OrbitCatalog reps) t5304 c5304 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c5304 ((0,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c5305 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),false),((1,3),false)}

def t5305 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5305 : Sem (PHP 5 4) (OrbitCatalog reps) t5305 c5305 := by
  apply sem_subhit (M := {((0,0),false),((1,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5306 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,1),true),((1,3),false)}

def t5306 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5306 : Sem (PHP 5 4) (OrbitCatalog reps) t5306 c5306 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c5306 ((1,1),true) [({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false)),({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,3),false),((1,3),false)},((0,3),false)),({((0,1),false),((1,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c5307 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,3),false)}

def t5307 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5307 : Sem (PHP 5 4) (OrbitCatalog reps) t5307 c5307 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0321 (by decide +kernel) (by decide +kernel) n5251)
  · exact (sem_grid_rename reps p5_10234 p4_1302 (by decide +kernel) (by decide +kernel) n5271)
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n5265)

def c5308 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((1,1),true),((1,3),false)}

def t5308 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5308 : Sem (PHP 5 4) (OrbitCatalog reps) t5308 c5308 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c5308 ((0,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c5309 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),false),((1,1),true),((1,3),false)}

def t5309 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5309 : Sem (PHP 5 4) (OrbitCatalog reps) t5309 c5309 := by
  apply sem_subhit (M := {((0,0),false),((1,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5310 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,2),true),((1,3),false)}

def t5310 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5310 : Sem (PHP 5 4) (OrbitCatalog reps) t5310 c5310 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0321 (by decide +kernel) (by decide +kernel) n5258)
  · exact (sem_grid_rename reps p5_10234 p4_1302 (by decide +kernel) (by decide +kernel) n5272)
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n5266)

def c5311 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((1,1),true),((1,2),true),((1,3),false)}

def t5311 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5311 : Sem (PHP 5 4) (OrbitCatalog reps) t5311 c5311 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c5311 ((0,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c5312 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),false),((1,1),true),((1,2),true),((1,3),false)}

def t5312 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5312 : Sem (PHP 5 4) (OrbitCatalog reps) t5312 c5312 := by
  apply sem_subhit (M := {((0,0),false),((1,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5313 : Clause (Fin 5 × Fin 4) := {((1,2),false),((1,3),false)}

def t5313 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5313 : Sem (PHP 5 4) (OrbitCatalog reps) t5313 c5313 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5230)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5273)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5267)

def c5314 : Clause (Fin 5 × Fin 4) := ∅

def t5314 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5314 : Sem (PHP 5 4) (OrbitCatalog reps) t5314 c5314 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5274)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5279)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5276)

def c5315 : Clause (Fin 5 × Fin 4) := {((1,3),true)}

def t5315 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5315 : Sem (PHP 5 4) (OrbitCatalog reps) t5315 c5315 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5275)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5281)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5280)

def c5316 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true)}

def t5316 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5316 : Sem (PHP 5 4) (OrbitCatalog reps) t5316 c5316 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5282)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5284)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5283)

def c5317 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,3),true)}

def t5317 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5317 : Sem (PHP 5 4) (OrbitCatalog reps) t5317 c5317 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5286)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5288)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5287)

def c5318 : Clause (Fin 5 × Fin 4) := {((1,3),true)}

def t5318 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5318 : Sem (PHP 5 4) (OrbitCatalog reps) t5318 c5318 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5276)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5297)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5291)

def c5319 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true)}

def t5319 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5319 : Sem (PHP 5 4) (OrbitCatalog reps) t5319 c5319 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5277)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5298)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5292)

def c5320 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,3),true)}

def t5320 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5320 : Sem (PHP 5 4) (OrbitCatalog reps) t5320 c5320 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3120 (by decide +kernel) (by decide +kernel) n5283)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5299)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5293)

def c5321 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,3),true),((1,3),true)}

def t5321 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5321 : Sem (PHP 5 4) (OrbitCatalog reps) t5321 c5321 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3021 (by decide +kernel) (by decide +kernel) n5287)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5300)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5294)

def c5322 : Clause (Fin 5 × Fin 4) := {((1,3),false)}

def t5322 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5322 : Sem (PHP 5 4) (OrbitCatalog reps) t5322 c5322 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5278)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5301)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5290)

def c5323 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),false)}

def t5323 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5323 : Sem (PHP 5 4) (OrbitCatalog reps) t5323 c5323 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5323 ((0,3),true) [({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false)),({((0,3),false),((1,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5324 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),false)}

def t5324 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5324 : Sem (PHP 5 4) (OrbitCatalog reps) t5324 c5324 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n5285)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5302)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5295)

def c5325 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),false)}

def t5325 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5325 : Sem (PHP 5 4) (OrbitCatalog reps) t5325 c5325 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5325 ((0,3),true) [({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false)),({((0,3),false),((1,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5326 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),false)}

def t5326 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5326 : Sem (PHP 5 4) (OrbitCatalog reps) t5326 c5326 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5303)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5305)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5304)

def c5327 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),false),((1,3),false)}

def t5327 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5327 : Sem (PHP 5 4) (OrbitCatalog reps) t5327 c5327 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5327 ((0,3),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((0,3),false),((1,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5328 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,3),false)}

def t5328 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5328 : Sem (PHP 5 4) (OrbitCatalog reps) t5328 c5328 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n5289)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5306)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5296)

def c5329 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,1),true),((1,3),false)}

def t5329 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5329 : Sem (PHP 5 4) (OrbitCatalog reps) t5329 c5329 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5329 ((0,3),true) [({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false)),({((0,3),false),((1,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5330 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,3),false)}

def t5330 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5330 : Sem (PHP 5 4) (OrbitCatalog reps) t5330 c5330 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5307)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5309)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5308)

def c5331 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),false),((1,1),true),((1,3),false)}

def t5331 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5331 : Sem (PHP 5 4) (OrbitCatalog reps) t5331 c5331 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5331 ((0,3),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((0,3),false),((1,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5332 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,2),true),((1,3),false)}

def t5332 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5332 : Sem (PHP 5 4) (OrbitCatalog reps) t5332 c5332 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5310)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5312)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5311)

def c5333 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),false),((1,1),true),((1,2),true),((1,3),false)}

def t5333 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5333 : Sem (PHP 5 4) (OrbitCatalog reps) t5333 c5333 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5333 ((0,3),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((0,3),false),((1,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5334 : Clause (Fin 5 × Fin 4) := {((1,3),false)}

def t5334 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5334 : Sem (PHP 5 4) (OrbitCatalog reps) t5334 c5334 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5279)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5313)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5297)

def c5335 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),false)}

def t5335 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5335 : Sem (PHP 5 4) (OrbitCatalog reps) t5335 c5335 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5335 ((0,3),true) [({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false)),({((0,3),false),((1,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5336 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,3),false)}

def t5336 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5336 : Sem (PHP 5 4) (OrbitCatalog reps) t5336 c5336 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5336 ((0,3),true) [({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false)),({((0,3),false),((1,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5337 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,3),true),((1,3),false)}

def t5337 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5337 : Sem (PHP 5 4) (OrbitCatalog reps) t5337 c5337 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5337 ((0,3),true) [({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false)),({((0,3),false),((1,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5338 : Clause (Fin 5 × Fin 4) := {((0,3),false),((1,3),false)}

def t5338 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5338 : Sem (PHP 5 4) (OrbitCatalog reps) t5338 c5338 := by
  apply sem_subhit (M := {((0,3),false),((1,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5339 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),false),((1,3),false)}

def t5339 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5339 : Sem (PHP 5 4) (OrbitCatalog reps) t5339 c5339 := by
  apply sem_subhit (M := {((0,3),false),((1,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5340 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,3),false),((1,3),false)}

def t5340 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5340 : Sem (PHP 5 4) (OrbitCatalog reps) t5340 c5340 := by
  apply sem_subhit (M := {((0,3),false),((1,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5341 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,3),false),((1,3),false)}

def t5341 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5341 : Sem (PHP 5 4) (OrbitCatalog reps) t5341 c5341 := by
  apply sem_subhit (M := {((0,3),false),((1,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5342 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((0,3),false),((1,3),false)}

def t5342 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5342 : Sem (PHP 5 4) (OrbitCatalog reps) t5342 c5342 := by
  apply sem_subhit (M := {((0,3),false),((1,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5343 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((0,2),true),((0,3),false),((1,3),false)}

def t5343 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5343 : Sem (PHP 5 4) (OrbitCatalog reps) t5343 c5343 := by
  apply sem_subhit (M := {((0,3),false),((1,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5344 : Clause (Fin 5 × Fin 4) := ∅

def t5344 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5344 : Sem (PHP 5 4) (OrbitCatalog reps) t5344 c5344 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5314)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5334)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5318)

def c5345 : Clause (Fin 5 × Fin 4) := {((0,0),true)}

def t5345 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5345 : Sem (PHP 5 4) (OrbitCatalog reps) t5345 c5345 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5315)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5335)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5319)

def c5346 : Clause (Fin 5 × Fin 4) := {((0,0),false)}

def t5346 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5346 : Sem (PHP 5 4) (OrbitCatalog reps) t5346 c5346 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5322)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5338)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5323)

def c5347 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true)}

def t5347 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5347 : Sem (PHP 5 4) (OrbitCatalog reps) t5347 c5347 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5316)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5336)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5320)

def c5348 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true)}

def t5348 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5348 : Sem (PHP 5 4) (OrbitCatalog reps) t5348 c5348 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5324)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5339)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5325)

def c5349 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false)}

def t5349 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5349 : Sem (PHP 5 4) (OrbitCatalog reps) t5349 c5349 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5326)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5340)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5327)

def c5350 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true)}

def t5350 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5350 : Sem (PHP 5 4) (OrbitCatalog reps) t5350 c5350 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5317)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5337)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5321)

def c5351 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((0,2),true)}

def t5351 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5351 : Sem (PHP 5 4) (OrbitCatalog reps) t5351 c5351 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5328)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5341)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5329)

def c5352 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((0,2),true)}

def t5352 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5352 : Sem (PHP 5 4) (OrbitCatalog reps) t5352 c5352 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5330)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5342)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5331)

def c5353 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((0,2),false)}

def t5353 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5353 : Sem (PHP 5 4) (OrbitCatalog reps) t5353 c5353 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((0,2),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_12340, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5354 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((0,3),true)}

def t5354 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5354 : Sem (PHP 5 4) (OrbitCatalog reps) t5354 c5354 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((0,2),true),((0,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_01234, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5355 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((0,2),true),((0,3),true)}

def t5355 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5355 : Sem (PHP 5 4) (OrbitCatalog reps) t5355 c5355 := by
  apply sem_redundant (l := ((0,0),false)) (by decide +kernel)
  exact php_redundant_trace c5355 ((0,0),false) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,0),true))] (by decide +kernel) (by decide +kernel)

def c5356 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((0,2),true),((0,3),true)}

def t5356 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5356 : Sem (PHP 5 4) (OrbitCatalog reps) t5356 c5356 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5332)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5343)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5333)

def c5357 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((0,2),false),((0,3),true)}

def t5357 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5357 : Sem (PHP 5 4) (OrbitCatalog reps) t5357 c5357 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((0,2),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_12340, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5358 : Clause (Fin 5 × Fin 4) := ∅

def t5358 : List (Fin 5 × Fin 4) := [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5358 : Sem (PHP 5 4) (OrbitCatalog reps) t5358 c5358 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5344)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5346)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5345)

def c5359 : Clause (Fin 5 × Fin 4) := {((0,1),true)}

def t5359 : List (Fin 5 × Fin 4) := [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5359 : Sem (PHP 5 4) (OrbitCatalog reps) t5359 c5359 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5345)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5348)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5347)

def c5360 : Clause (Fin 5 × Fin 4) := {((0,1),false)}

def t5360 : List (Fin 5 × Fin 4) := [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5360 : Sem (PHP 5 4) (OrbitCatalog reps) t5360 c5360 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5346)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5349)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5348)

def c5361 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true)}

def t5361 : List (Fin 5 × Fin 4) := [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5361 : Sem (PHP 5 4) (OrbitCatalog reps) t5361 c5361 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5347)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5351)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5350)

def c5362 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true)}

def t5362 : List (Fin 5 × Fin 4) := [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5362 : Sem (PHP 5 4) (OrbitCatalog reps) t5362 c5362 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5348)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5352)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5351)

def c5363 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false)}

def t5363 : List (Fin 5 × Fin 4) := [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5363 : Sem (PHP 5 4) (OrbitCatalog reps) t5363 c5363 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5349)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5353)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5352)

def c5364 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((0,3),true)}

def t5364 : List (Fin 5 × Fin 4) := [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5364 : Sem (PHP 5 4) (OrbitCatalog reps) t5364 c5364 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5350)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5355)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5354)

def c5365 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((0,3),true)}

def t5365 : List (Fin 5 × Fin 4) := [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5365 : Sem (PHP 5 4) (OrbitCatalog reps) t5365 c5365 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5351)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5356)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5355)

def c5366 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false),((0,3),true)}

def t5366 : List (Fin 5 × Fin 4) := [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5366 : Sem (PHP 5 4) (OrbitCatalog reps) t5366 c5366 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5352)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5357)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5356)

def c5367 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false),((0,3),false)}

def t5367 : List (Fin 5 × Fin 4) := [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5367 : Sem (PHP 5 4) (OrbitCatalog reps) t5367 c5367 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((0,3),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_12340, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5368 : Clause (Fin 5 × Fin 4) := ∅

def t5368 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5368 : Sem (PHP 5 4) (OrbitCatalog reps) t5368 c5368 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5358)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5360)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5359)

def c5369 : Clause (Fin 5 × Fin 4) := {((0,2),true)}

def t5369 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5369 : Sem (PHP 5 4) (OrbitCatalog reps) t5369 c5369 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5359)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5362)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5361)

def c5370 : Clause (Fin 5 × Fin 4) := {((0,2),false)}

def t5370 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5370 : Sem (PHP 5 4) (OrbitCatalog reps) t5370 c5370 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5360)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5363)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5362)

def c5371 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true)}

def t5371 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5371 : Sem (PHP 5 4) (OrbitCatalog reps) t5371 c5371 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5361)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5365)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5364)

def c5372 : Clause (Fin 5 × Fin 4) := {((0,2),false),((0,3),true)}

def t5372 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5372 : Sem (PHP 5 4) (OrbitCatalog reps) t5372 c5372 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5362)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5366)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5365)

def c5373 : Clause (Fin 5 × Fin 4) := {((0,2),false),((0,3),false)}

def t5373 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5373 : Sem (PHP 5 4) (OrbitCatalog reps) t5373 c5373 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5363)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5367)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5366)

def c5374 : Clause (Fin 5 × Fin 4) := ∅

def t5374 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5374 : Sem (PHP 5 4) (OrbitCatalog reps) t5374 c5374 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5368)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5370)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5369)

def c5375 : Clause (Fin 5 × Fin 4) := {((0,3),true)}

def t5375 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5375 : Sem (PHP 5 4) (OrbitCatalog reps) t5375 c5375 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5369)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5372)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5371)

def c5376 : Clause (Fin 5 × Fin 4) := {((0,3),false)}

def t5376 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5376 : Sem (PHP 5 4) (OrbitCatalog reps) t5376 c5376 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5370)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5373)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5372)

def c5377 : Clause (Fin 5 × Fin 4) := ∅

def t5377 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5377 : Sem (PHP 5 4) (OrbitCatalog reps) t5377 c5377 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5374)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5376)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5375)

#print axioms n5377

end RUPResearch.KernelCoverage

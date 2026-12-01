import KernelCoverageNode2

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c288 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t288 : List (Fin 5 × Fin 4) := []

theorem n288 : Sem (PHP 5 4) (OrbitCatalog reps) t288 c288 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c289 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t289 : List (Fin 5 × Fin 4) := []

theorem n289 : Sem (PHP 5 4) (OrbitCatalog reps) t289 c289 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c290 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t290 : List (Fin 5 × Fin 4) := []

theorem n290 : Sem (PHP 5 4) (OrbitCatalog reps) t290 c290 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c291 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t291 : List (Fin 5 × Fin 4) := []

theorem n291 : Sem (PHP 5 4) (OrbitCatalog reps) t291 c291 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c292 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t292 : List (Fin 5 × Fin 4) := []

theorem n292 : Sem (PHP 5 4) (OrbitCatalog reps) t292 c292 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c293 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t293 : List (Fin 5 × Fin 4) := []

theorem n293 : Sem (PHP 5 4) (OrbitCatalog reps) t293 c293 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c294 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t294 : List (Fin 5 × Fin 4) := []

theorem n294 : Sem (PHP 5 4) (OrbitCatalog reps) t294 c294 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

def c295 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t295 : List (Fin 5 × Fin 4) := []

theorem n295 : Sem (PHP 5 4) (OrbitCatalog reps) t295 c295 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c296 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t296 : List (Fin 5 × Fin 4) := []

theorem n296 : Sem (PHP 5 4) (OrbitCatalog reps) t296 c296 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c297 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),false),((3,2),true),((4,3),true)}

def t297 : List (Fin 5 × Fin 4) := []

theorem n297 : Sem (PHP 5 4) (OrbitCatalog reps) t297 c297 := by
  apply sem_subhit (M := {((2,1),false),((3,0),false),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01423, p4_2013, by decide +kernel⟩
  · decide +kernel

def c298 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),false),((3,0),false),((3,2),true),((4,3),true)}

def t298 : List (Fin 5 × Fin 4) := []

theorem n298 : Sem (PHP 5 4) (OrbitCatalog reps) t298 c298 := by
  apply sem_subhit (M := {((2,1),false),((3,0),false),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01423, p4_2013, by decide +kernel⟩
  · decide +kernel

def c299 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,0),false),((3,2),true),((4,3),true)}

def t299 : List (Fin 5 × Fin 4) := []

theorem n299 : Sem (PHP 5 4) (OrbitCatalog reps) t299 c299 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_3012, by decide +kernel⟩
  · decide +kernel

def c300 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,2),true),((3,0),false),((3,2),true),((4,3),true)}

def t300 : List (Fin 5 × Fin 4) := []

theorem n300 : Sem (PHP 5 4) (OrbitCatalog reps) t300 c300 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_3012, by decide +kernel⟩
  · decide +kernel

def c301 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,2),true),((3,0),false),((3,2),true),((4,3),true)}

def t301 : List (Fin 5 × Fin 4) := []

theorem n301 : Sem (PHP 5 4) (OrbitCatalog reps) t301 c301 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_3012, by decide +kernel⟩
  · decide +kernel

def c302 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,0),false),((3,2),true),((4,3),true)}

def t302 : List (Fin 5 × Fin 4) := []

theorem n302 : Sem (PHP 5 4) (OrbitCatalog reps) t302 c302 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_24103, p4_3012, by decide +kernel⟩
  · decide +kernel

def c303 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t303 : List (Fin 5 × Fin 4) := []

theorem n303 : Sem (PHP 5 4) (OrbitCatalog reps) t303 c303 := by
  apply sem_leaf
  exact php_safe c303 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c304 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t304 : List (Fin 5 × Fin 4) := []

theorem n304 : Sem (PHP 5 4) (OrbitCatalog reps) t304 c304 := by
  apply sem_leaf
  exact php_safe c304 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c305 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true),((4,3),true)}

def t305 : List (Fin 5 × Fin 4) := []

theorem n305 : Sem (PHP 5 4) (OrbitCatalog reps) t305 c305 := by
  apply sem_leaf
  exact php_safe c305 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u559019067914 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,1),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good559019067914) (by decide +kernel)

def c306 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t306 : List (Fin 5 × Fin 4) := []

theorem n306 : Sem (PHP 5 4) (OrbitCatalog reps) t306 c306 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c306 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c307 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t307 : List (Fin 5 × Fin 4) := []

theorem n307 : Sem (PHP 5 4) (OrbitCatalog reps) t307 c307 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c307 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c308 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t308 : List (Fin 5 × Fin 4) := []

theorem n308 : Sem (PHP 5 4) (OrbitCatalog reps) t308 c308 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c308 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c309 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t309 : List (Fin 5 × Fin 4) := []

theorem n309 : Sem (PHP 5 4) (OrbitCatalog reps) t309 c309 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c309 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c310 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t310 : List (Fin 5 × Fin 4) := []

theorem n310 : Sem (PHP 5 4) (OrbitCatalog reps) t310 c310 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c310 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c311 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t311 : List (Fin 5 × Fin 4) := []

theorem n311 : Sem (PHP 5 4) (OrbitCatalog reps) t311 c311 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c311 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c312 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t312 : List (Fin 5 × Fin 4) := []

theorem n312 : Sem (PHP 5 4) (OrbitCatalog reps) t312 c312 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c312 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c313 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t313 : List (Fin 5 × Fin 4) := []

theorem n313 : Sem (PHP 5 4) (OrbitCatalog reps) t313 c313 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04123, p4_3210, by decide +kernel⟩
  · decide +kernel

def c314 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t314 : List (Fin 5 × Fin 4) := []

theorem n314 : Sem (PHP 5 4) (OrbitCatalog reps) t314 c314 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_3210, by decide +kernel⟩
  · decide +kernel

def c315 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t315 : List (Fin 5 × Fin 4) := []

theorem n315 : Sem (PHP 5 4) (OrbitCatalog reps) t315 c315 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_3210, by decide +kernel⟩
  · decide +kernel

def c316 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t316 : List (Fin 5 × Fin 4) := []

theorem n316 : Sem (PHP 5 4) (OrbitCatalog reps) t316 c316 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04213, p4_3210, by decide +kernel⟩
  · decide +kernel

def c317 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t317 : List (Fin 5 × Fin 4) := []

theorem n317 : Sem (PHP 5 4) (OrbitCatalog reps) t317 c317 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_3210, by decide +kernel⟩
  · decide +kernel

def c318 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t318 : List (Fin 5 × Fin 4) := []

theorem n318 : Sem (PHP 5 4) (OrbitCatalog reps) t318 c318 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_3210, by decide +kernel⟩
  · decide +kernel

def c319 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t319 : List (Fin 5 × Fin 4) := []

theorem n319 : Sem (PHP 5 4) (OrbitCatalog reps) t319 c319 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c319 ((4,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c320 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t320 : List (Fin 5 × Fin 4) := []

theorem n320 : Sem (PHP 5 4) (OrbitCatalog reps) t320 c320 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c320 ((2,2),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,2),true)),({((1,2),false),((2,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c321 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t321 : List (Fin 5 × Fin 4) := []

theorem n321 : Sem (PHP 5 4) (OrbitCatalog reps) t321 c321 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_3210, by decide +kernel⟩
  · decide +kernel

def c322 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((4,3),true)}

def t322 : List (Fin 5 × Fin 4) := []

theorem n322 : Sem (PHP 5 4) (OrbitCatalog reps) t322 c322 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_3210, by decide +kernel⟩
  · decide +kernel

def c323 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t323 : List (Fin 5 × Fin 4) := []

theorem n323 : Sem (PHP 5 4) (OrbitCatalog reps) t323 c323 := by
  apply sem_leaf
  exact php_safe c323 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01243 p4_0132 u726420556298 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good726420556298) (by decide +kernel)

def c324 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t324 : List (Fin 5 × Fin 4) := []

theorem n324 : Sem (PHP 5 4) (OrbitCatalog reps) t324 c324 := by
  apply sem_leaf
  exact php_safe c324 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01243 p4_0132 u726420556298 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good726420556298) (by decide +kernel)

def c325 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t325 : List (Fin 5 × Fin 4) := []

theorem n325 : Sem (PHP 5 4) (OrbitCatalog reps) t325 c325 := by
  apply sem_leaf
  exact php_safe c325 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01243 p4_0132 u726420556298 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good726420556298) (by decide +kernel)

def c326 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t326 : List (Fin 5 × Fin 4) := []

theorem n326 : Sem (PHP 5 4) (OrbitCatalog reps) t326 c326 := by
  apply sem_leaf
  exact php_safe c326 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01243 p4_0132 u726420556298 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good726420556298) (by decide +kernel)

def c327 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t327 : List (Fin 5 × Fin 4) := []

theorem n327 : Sem (PHP 5 4) (OrbitCatalog reps) t327 c327 := by
  apply sem_leaf
  exact php_safe c327 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u561183328778 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good561183328778) (by decide +kernel)

def c328 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t328 : List (Fin 5 × Fin 4) := []

theorem n328 : Sem (PHP 5 4) (OrbitCatalog reps) t328 c328 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c328 ((0,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c329 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t329 : List (Fin 5 × Fin 4) := []

theorem n329 : Sem (PHP 5 4) (OrbitCatalog reps) t329 c329 := by
  apply sem_leaf
  exact php_safe c329 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u561183328778 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good561183328778) (by decide +kernel)

def c330 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t330 : List (Fin 5 × Fin 4) := []

theorem n330 : Sem (PHP 5 4) (OrbitCatalog reps) t330 c330 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c330 ((4,3),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((2,3),false),((3,3),false)},((3,3),false)),({((2,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c331 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t331 : List (Fin 5 × Fin 4) := []

theorem n331 : Sem (PHP 5 4) (OrbitCatalog reps) t331 c331 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c331 ((1,0),true) [({((1,0),false),((3,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c332 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t332 : List (Fin 5 × Fin 4) := []

theorem n332 : Sem (PHP 5 4) (OrbitCatalog reps) t332 c332 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3021, by decide +kernel⟩
  · decide +kernel

def c333 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t333 : List (Fin 5 × Fin 4) := []

theorem n333 : Sem (PHP 5 4) (OrbitCatalog reps) t333 c333 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3021, by decide +kernel⟩
  · decide +kernel

def c334 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t334 : List (Fin 5 × Fin 4) := []

theorem n334 : Sem (PHP 5 4) (OrbitCatalog reps) t334 c334 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c335 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t335 : List (Fin 5 × Fin 4) := []

theorem n335 : Sem (PHP 5 4) (OrbitCatalog reps) t335 c335 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c336 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t336 : List (Fin 5 × Fin 4) := []

theorem n336 : Sem (PHP 5 4) (OrbitCatalog reps) t336 c336 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3021, by decide +kernel⟩
  · decide +kernel

def c337 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t337 : List (Fin 5 × Fin 4) := []

theorem n337 : Sem (PHP 5 4) (OrbitCatalog reps) t337 c337 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3021, by decide +kernel⟩
  · decide +kernel

def c338 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t338 : List (Fin 5 × Fin 4) := []

theorem n338 : Sem (PHP 5 4) (OrbitCatalog reps) t338 c338 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3021, by decide +kernel⟩
  · decide +kernel

def c339 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((4,3),true)}

def t339 : List (Fin 5 × Fin 4) := []

theorem n339 : Sem (PHP 5 4) (OrbitCatalog reps) t339 c339 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_3021, by decide +kernel⟩
  · decide +kernel

def c340 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t340 : List (Fin 5 × Fin 4) := []

theorem n340 : Sem (PHP 5 4) (OrbitCatalog reps) t340 c340 := by
  apply sem_subhit (M := {((2,0),false),((3,1),false),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01432, p4_2013, by decide +kernel⟩
  · decide +kernel

def c341 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),false),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t341 : List (Fin 5 × Fin 4) := []

theorem n341 : Sem (PHP 5 4) (OrbitCatalog reps) t341 c341 := by
  apply sem_subhit (M := {((2,0),false),((3,1),false),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01432, p4_2013, by decide +kernel⟩
  · decide +kernel

def c342 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),false),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t342 : List (Fin 5 × Fin 4) := []

theorem n342 : Sem (PHP 5 4) (OrbitCatalog reps) t342 c342 := by
  apply sem_subhit (M := {((1,2),true),((2,0),false),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_3012, by decide +kernel⟩
  · decide +kernel

def c343 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),false),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t343 : List (Fin 5 × Fin 4) := []

theorem n343 : Sem (PHP 5 4) (OrbitCatalog reps) t343 c343 := by
  apply sem_subhit (M := {((1,2),true),((2,0),false),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_3012, by decide +kernel⟩
  · decide +kernel

def c344 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),false),((2,2),true),((3,1),false),((3,2),true),((4,3),true)}

def t344 : List (Fin 5 × Fin 4) := []

theorem n344 : Sem (PHP 5 4) (OrbitCatalog reps) t344 c344 := by
  apply sem_subhit (M := {((0,2),true),((2,0),false),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_3012, by decide +kernel⟩
  · decide +kernel

def c345 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),false),((3,2),true),((4,3),true)}

def t345 : List (Fin 5 × Fin 4) := []

theorem n345 : Sem (PHP 5 4) (OrbitCatalog reps) t345 c345 := by
  apply sem_subhit (M := {((3,0),false),((3,1),false),((4,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01243, p4_2013, by decide +kernel⟩
  · decide +kernel

def c346 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),false),((3,1),false),((3,2),true),((4,3),true)}

def t346 : List (Fin 5 × Fin 4) := []

theorem n346 : Sem (PHP 5 4) (OrbitCatalog reps) t346 c346 := by
  apply sem_subhit (M := {((2,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01423, p4_3012, by decide +kernel⟩
  · decide +kernel

def c347 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),false),((3,1),false),((3,2),true),((4,3),true)}

def t347 : List (Fin 5 × Fin 4) := []

theorem n347 : Sem (PHP 5 4) (OrbitCatalog reps) t347 c347 := by
  apply sem_subhit (M := {((1,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_02413, p4_3012, by decide +kernel⟩
  · decide +kernel

def c348 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),false),((3,1),false),((3,2),true),((4,3),true)}

def t348 : List (Fin 5 × Fin 4) := []

theorem n348 : Sem (PHP 5 4) (OrbitCatalog reps) t348 c348 := by
  apply sem_subhit (M := {((0,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_12403, p4_3012, by decide +kernel⟩
  · decide +kernel

def c349 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((3,3),true),((4,3),true)}

def t349 : List (Fin 5 × Fin 4) := []

theorem n349 : Sem (PHP 5 4) (OrbitCatalog reps) t349 c349 := by
  apply sem_leaf
  exact php_safe c349 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_12340 p4_0231 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c350 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,2),true),((2,2),true),((3,3),true),((4,3),true)}

def t350 : List (Fin 5 × Fin 4) := []

theorem n350 : Sem (PHP 5 4) (OrbitCatalog reps) t350 c350 := by
  apply sem_leaf
  exact php_safe c350 {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_12340 p4_0231 u726422129162 {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good726422129162) (by decide +kernel)

def c351 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((1,2),true),((2,2),true),((3,3),true),((4,3),true)}

def t351 : List (Fin 5 × Fin 4) := []

theorem n351 : Sem (PHP 5 4) (OrbitCatalog reps) t351 c351 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3012, by decide +kernel⟩
  · decide +kernel

def c352 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t352 : List (Fin 5 × Fin 4) := []

theorem n352 : Sem (PHP 5 4) (OrbitCatalog reps) t352 c352 := by
  apply sem_leaf
  exact php_safe c352 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01342 p4_0132 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c353 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t353 : List (Fin 5 × Fin 4) := []

theorem n353 : Sem (PHP 5 4) (OrbitCatalog reps) t353 c353 := by
  apply sem_leaf
  exact php_safe c353 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01342 p4_0132 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c354 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t354 : List (Fin 5 × Fin 4) := []

theorem n354 : Sem (PHP 5 4) (OrbitCatalog reps) t354 c354 := by
  apply sem_leaf
  exact php_safe c354 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01342 p4_0132 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c355 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t355 : List (Fin 5 × Fin 4) := []

theorem n355 : Sem (PHP 5 4) (OrbitCatalog reps) t355 c355 := by
  apply sem_leaf
  exact php_safe c355 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01342 p4_0132 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c356 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t356 : List (Fin 5 × Fin 4) := []

theorem n356 : Sem (PHP 5 4) (OrbitCatalog reps) t356 c356 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c356 ((3,3),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c357 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t357 : List (Fin 5 × Fin 4) := []

theorem n357 : Sem (PHP 5 4) (OrbitCatalog reps) t357 c357 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c358 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t358 : List (Fin 5 × Fin 4) := []

theorem n358 : Sem (PHP 5 4) (OrbitCatalog reps) t358 c358 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c358 ((0,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c359 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t359 : List (Fin 5 × Fin 4) := []

theorem n359 : Sem (PHP 5 4) (OrbitCatalog reps) t359 c359 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c359 ((3,3),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c360 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t360 : List (Fin 5 × Fin 4) := []

theorem n360 : Sem (PHP 5 4) (OrbitCatalog reps) t360 c360 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c361 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t361 : List (Fin 5 × Fin 4) := []

theorem n361 : Sem (PHP 5 4) (OrbitCatalog reps) t361 c361 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c361 ((0,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c362 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t362 : List (Fin 5 × Fin 4) := []

theorem n362 : Sem (PHP 5 4) (OrbitCatalog reps) t362 c362 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

def c363 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t363 : List (Fin 5 × Fin 4) := []

theorem n363 : Sem (PHP 5 4) (OrbitCatalog reps) t363 c363 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c364 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,3),true)}

def t364 : List (Fin 5 × Fin 4) := []

theorem n364 : Sem (PHP 5 4) (OrbitCatalog reps) t364 c364 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c365 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),false),((2,2),true),((3,3),true),((4,3),true)}

def t365 : List (Fin 5 × Fin 4) := []

theorem n365 : Sem (PHP 5 4) (OrbitCatalog reps) t365 c365 := by
  apply sem_subhit (M := {((1,1),false),((2,0),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04312, p4_2013, by decide +kernel⟩
  · decide +kernel

def c366 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,0),false),((2,2),true),((3,3),true),((4,3),true)}

def t366 : List (Fin 5 × Fin 4) := []

theorem n366 : Sem (PHP 5 4) (OrbitCatalog reps) t366 c366 := by
  apply sem_subhit (M := {((1,1),false),((2,0),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04312, p4_2013, by decide +kernel⟩
  · decide +kernel

def c367 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,0),false),((2,2),true),((3,3),true),((4,3),true)}

def t367 : List (Fin 5 × Fin 4) := []

theorem n367 : Sem (PHP 5 4) (OrbitCatalog reps) t367 c367 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34102, p4_3012, by decide +kernel⟩
  · decide +kernel

def c368 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t368 : List (Fin 5 × Fin 4) := []

theorem n368 : Sem (PHP 5 4) (OrbitCatalog reps) t368 c368 := by
  apply sem_leaf
  exact php_safe c368 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u560529416714 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good560529416714) (by decide +kernel)

def c369 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t369 : List (Fin 5 × Fin 4) := []

theorem n369 : Sem (PHP 5 4) (OrbitCatalog reps) t369 c369 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c369 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c370 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t370 : List (Fin 5 × Fin 4) := []

theorem n370 : Sem (PHP 5 4) (OrbitCatalog reps) t370 c370 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c370 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c371 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t371 : List (Fin 5 × Fin 4) := []

theorem n371 : Sem (PHP 5 4) (OrbitCatalog reps) t371 c371 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c371 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c372 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t372 : List (Fin 5 × Fin 4) := []

theorem n372 : Sem (PHP 5 4) (OrbitCatalog reps) t372 c372 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c372 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c373 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t373 : List (Fin 5 × Fin 4) := []

theorem n373 : Sem (PHP 5 4) (OrbitCatalog reps) t373 c373 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c373 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c374 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t374 : List (Fin 5 × Fin 4) := []

theorem n374 : Sem (PHP 5 4) (OrbitCatalog reps) t374 c374 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3210, by decide +kernel⟩
  · decide +kernel

def c375 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t375 : List (Fin 5 × Fin 4) := []

theorem n375 : Sem (PHP 5 4) (OrbitCatalog reps) t375 c375 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c376 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t376 : List (Fin 5 × Fin 4) := []

theorem n376 : Sem (PHP 5 4) (OrbitCatalog reps) t376 c376 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c376 ((1,2),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,2),true)),({((0,2),false),((1,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c377 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t377 : List (Fin 5 × Fin 4) := []

theorem n377 : Sem (PHP 5 4) (OrbitCatalog reps) t377 c377 := by
  apply sem_leaf
  exact php_safe c377 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01342 p4_0132 u726422129162 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good726422129162) (by decide +kernel)

def c378 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t378 : List (Fin 5 × Fin 4) := []

theorem n378 : Sem (PHP 5 4) (OrbitCatalog reps) t378 c378 := by
  apply sem_leaf
  exact php_safe c378 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01342 p4_0132 u726422129162 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good726422129162) (by decide +kernel)

def c379 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t379 : List (Fin 5 × Fin 4) := []

theorem n379 : Sem (PHP 5 4) (OrbitCatalog reps) t379 c379 := by
  apply sem_leaf
  exact php_safe c379 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01342 p4_0132 u726422129162 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good726422129162) (by decide +kernel)

def c380 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t380 : List (Fin 5 × Fin 4) := []

theorem n380 : Sem (PHP 5 4) (OrbitCatalog reps) t380 c380 := by
  apply sem_leaf
  exact php_safe c380 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_34021 p4_0312 u561183328778 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good561183328778) (by decide +kernel)

def c381 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t381 : List (Fin 5 × Fin 4) := []

theorem n381 : Sem (PHP 5 4) (OrbitCatalog reps) t381 c381 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c381 ((3,3),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((2,0),false)},((0,0),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false)),({((0,3),false),((1,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c382 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t382 : List (Fin 5 × Fin 4) := []

theorem n382 : Sem (PHP 5 4) (OrbitCatalog reps) t382 c382 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c382 ((0,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((2,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c383 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t383 : List (Fin 5 × Fin 4) := []

theorem n383 : Sem (PHP 5 4) (OrbitCatalog reps) t383 c383 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c384 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t384 : List (Fin 5 × Fin 4) := []

theorem n384 : Sem (PHP 5 4) (OrbitCatalog reps) t384 c384 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c385 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t385 : List (Fin 5 × Fin 4) := []

theorem n385 : Sem (PHP 5 4) (OrbitCatalog reps) t385 c385 := by
  apply sem_subhit (M := {((1,0),false),((2,1),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_2013, by decide +kernel⟩
  · decide +kernel

def c386 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t386 : List (Fin 5 × Fin 4) := []

theorem n386 : Sem (PHP 5 4) (OrbitCatalog reps) t386 c386 := by
  apply sem_subhit (M := {((1,0),false),((2,1),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_2013, by decide +kernel⟩
  · decide +kernel

def c387 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t387 : List (Fin 5 × Fin 4) := []

theorem n387 : Sem (PHP 5 4) (OrbitCatalog reps) t387 c387 := by
  apply sem_subhit (M := {((0,2),true),((1,0),false),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34021, p4_3012, by decide +kernel⟩
  · decide +kernel

def c388 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t388 : List (Fin 5 × Fin 4) := []

theorem n388 : Sem (PHP 5 4) (OrbitCatalog reps) t388 c388 := by
  apply sem_subhit (M := {((2,0),false),((2,1),false),((3,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_2013, by decide +kernel⟩
  · decide +kernel

def c389 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),false),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t389 : List (Fin 5 × Fin 4) := []

theorem n389 : Sem (PHP 5 4) (OrbitCatalog reps) t389 c389 := by
  apply sem_subhit (M := {((1,2),true),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03412, p4_3012, by decide +kernel⟩
  · decide +kernel

def c390 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),false),((2,1),false),((2,2),true),((3,3),true),((4,3),true)}

def t390 : List (Fin 5 × Fin 4) := []

theorem n390 : Sem (PHP 5 4) (OrbitCatalog reps) t390 c390 := by
  apply sem_subhit (M := {((0,2),true),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_13402, p4_3012, by decide +kernel⟩
  · decide +kernel

def c391 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t391 : List (Fin 5 × Fin 4) := []

theorem n391 : Sem (PHP 5 4) (OrbitCatalog reps) t391 c391 := by
  apply sem_leaf
  exact php_safe c391 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_23401 p4_0312 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c392 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t392 : List (Fin 5 × Fin 4) := []

theorem n392 : Sem (PHP 5 4) (OrbitCatalog reps) t392 c392 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c392 ((2,3),true) [({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c393 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t393 : List (Fin 5 × Fin 4) := []

theorem n393 : Sem (PHP 5 4) (OrbitCatalog reps) t393 c393 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c393 ((2,3),true) [({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c394 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),false),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t394 : List (Fin 5 × Fin 4) := []

theorem n394 : Sem (PHP 5 4) (OrbitCatalog reps) t394 c394 := by
  apply sem_subhit (M := {((0,1),false),((1,0),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34201, p4_2013, by decide +kernel⟩
  · decide +kernel

def c395 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t395 : List (Fin 5 × Fin 4) := []

theorem n395 : Sem (PHP 5 4) (OrbitCatalog reps) t395 c395 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c395 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c396 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t396 : List (Fin 5 × Fin 4) := []

theorem n396 : Sem (PHP 5 4) (OrbitCatalog reps) t396 c396 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c396 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c397 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t397 : List (Fin 5 × Fin 4) := []

theorem n397 : Sem (PHP 5 4) (OrbitCatalog reps) t397 c397 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c397 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c398 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t398 : List (Fin 5 × Fin 4) := []

theorem n398 : Sem (PHP 5 4) (OrbitCatalog reps) t398 c398 := by
  apply sem_leaf
  exact php_safe c398 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_23401 p4_0312 u726420556298 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good726420556298) (by decide +kernel)

def c399 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t399 : List (Fin 5 × Fin 4) := []

theorem n399 : Sem (PHP 5 4) (OrbitCatalog reps) t399 c399 := by
  apply sem_leaf
  exact php_safe c399 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_23401 p4_0312 u726420556298 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good726420556298) (by decide +kernel)

def c400 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t400 : List (Fin 5 × Fin 4) := []

theorem n400 : Sem (PHP 5 4) (OrbitCatalog reps) t400 c400 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c400 ((2,3),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c401 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,2),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t401 : List (Fin 5 × Fin 4) := []

theorem n401 : Sem (PHP 5 4) (OrbitCatalog reps) t401 c401 := by
  apply sem_subhit (M := {((0,0),false),((1,1),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_2013, by decide +kernel⟩
  · decide +kernel

def c402 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t402 : List (Fin 5 × Fin 4) := []

theorem n402 : Sem (PHP 5 4) (OrbitCatalog reps) t402 c402 := by
  apply sem_subhit (M := {((1,0),false),((1,1),false),((2,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_2013, by decide +kernel⟩
  · decide +kernel

def c403 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,3),true)}

def t403 : List (Fin 5 × Fin 4) := []

theorem n403 : Sem (PHP 5 4) (OrbitCatalog reps) t403 c403 := by
  apply sem_subhit (M := {((0,2),true),((1,0),false),((1,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_3012, by decide +kernel⟩
  · decide +kernel

def c404 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t404 : List (Fin 5 × Fin 4) := []

theorem n404 : Sem (PHP 5 4) (OrbitCatalog reps) t404 c404 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c404 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c405 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t405 : List (Fin 5 × Fin 4) := []

theorem n405 : Sem (PHP 5 4) (OrbitCatalog reps) t405 c405 := by
  apply sem_leaf
  exact php_safe c405 {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_12340 p4_0312 u726017903114 {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good726017903114) (by decide +kernel)

def c406 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t406 : List (Fin 5 × Fin 4) := []

theorem n406 : Sem (PHP 5 4) (OrbitCatalog reps) t406 c406 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_2013, by decide +kernel⟩
  · decide +kernel

def c407 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t407 : List (Fin 5 × Fin 4) := []

theorem n407 : Sem (PHP 5 4) (OrbitCatalog reps) t407 c407 := by
  apply sem_leaf
  exact php_safe c407 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c408 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t408 : List (Fin 5 × Fin 4) := []

theorem n408 : Sem (PHP 5 4) (OrbitCatalog reps) t408 c408 := by
  apply sem_leaf
  exact php_safe c408 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c409 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t409 : List (Fin 5 × Fin 4) := []

theorem n409 : Sem (PHP 5 4) (OrbitCatalog reps) t409 c409 := by
  apply sem_leaf
  exact php_safe c409 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c410 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t410 : List (Fin 5 × Fin 4) := []

theorem n410 : Sem (PHP 5 4) (OrbitCatalog reps) t410 c410 := by
  apply sem_leaf
  exact php_safe c410 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c411 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t411 : List (Fin 5 × Fin 4) := []

theorem n411 : Sem (PHP 5 4) (OrbitCatalog reps) t411 c411 := by
  apply sem_leaf
  exact php_safe c411 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c412 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t412 : List (Fin 5 × Fin 4) := []

theorem n412 : Sem (PHP 5 4) (OrbitCatalog reps) t412 c412 := by
  apply sem_leaf
  exact php_safe c412 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c413 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t413 : List (Fin 5 × Fin 4) := []

theorem n413 : Sem (PHP 5 4) (OrbitCatalog reps) t413 c413 := by
  apply sem_leaf
  exact php_safe c413 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c414 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t414 : List (Fin 5 × Fin 4) := []

theorem n414 : Sem (PHP 5 4) (OrbitCatalog reps) t414 c414 := by
  apply sem_leaf
  exact php_safe c414 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c415 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,0),true),((4,3),true)}

def t415 : List (Fin 5 × Fin 4) := []

theorem n415 : Sem (PHP 5 4) (OrbitCatalog reps) t415 c415 := by
  apply sem_leaf
  exact php_safe c415 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

#print axioms n415

end RUPResearch.KernelCoverage

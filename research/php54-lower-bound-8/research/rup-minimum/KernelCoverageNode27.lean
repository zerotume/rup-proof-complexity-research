import KernelCoverageNode26

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c3360 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((3,3),true)}

def t3360 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3360 : Sem (PHP 5 4) (OrbitCatalog reps) t3360 c3360 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n2836)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3104)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n2929)

def c3361 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,2),true),((2,2),true),((3,3),true)}

def t3361 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3361 : Sem (PHP 5 4) (OrbitCatalog reps) t3361 c3361 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3034)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3201)
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3050)

def c3362 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((1,2),true),((2,2),true),((3,3),true)}

def t3362 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3362 : Sem (PHP 5 4) (OrbitCatalog reps) t3362 c3362 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3363 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,3),true)}

def t3363 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3363 : Sem (PHP 5 4) (OrbitCatalog reps) t3363 c3363 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3012 (by decide +kernel) (by decide +kernel) n2874)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n3142)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2967)

def c3364 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,3),true)}

def t3364 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3364 : Sem (PHP 5 4) (OrbitCatalog reps) t3364 c3364 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n2885)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n3153)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2978)

def c3365 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,3),true)}

def t3365 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3365 : Sem (PHP 5 4) (OrbitCatalog reps) t3365 c3365 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3012 (by decide +kernel) (by decide +kernel) n2875)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n3143)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2968)

def c3366 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,3),true)}

def t3366 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3366 : Sem (PHP 5 4) (OrbitCatalog reps) t3366 c3366 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n2892)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n3160)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2985)

def c3367 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,2),true),((3,3),true)}

def t3367 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3367 : Sem (PHP 5 4) (OrbitCatalog reps) t3367 c3367 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3367 ((3,3),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3368 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,0),true),((2,2),true),((3,3),true)}

def t3368 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3368 : Sem (PHP 5 4) (OrbitCatalog reps) t3368 c3368 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3369 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,0),true),((2,2),true),((3,3),true)}

def t3369 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3369 : Sem (PHP 5 4) (OrbitCatalog reps) t3369 c3369 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3369 ((0,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c3370 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,3),true)}

def t3370 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3370 : Sem (PHP 5 4) (OrbitCatalog reps) t3370 c3370 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3370 ((3,3),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3371 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,3),true)}

def t3371 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3371 : Sem (PHP 5 4) (OrbitCatalog reps) t3371 c3371 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3372 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,3),true)}

def t3372 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3372 : Sem (PHP 5 4) (OrbitCatalog reps) t3372 c3372 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3372 ((0,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c3373 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,0),true),((2,2),true),((3,3),true)}

def t3373 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3373 : Sem (PHP 5 4) (OrbitCatalog reps) t3373 c3373 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

def c3374 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true)}

def t3374 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3374 : Sem (PHP 5 4) (OrbitCatalog reps) t3374 c3374 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3375 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true)}

def t3375 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3375 : Sem (PHP 5 4) (OrbitCatalog reps) t3375 c3375 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3376 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),false),((2,2),true),((3,3),true)}

def t3376 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3376 : Sem (PHP 5 4) (OrbitCatalog reps) t3376 c3376 := by
  apply sem_subhit (M := {((1,1),false),((2,0),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04312, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3377 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,0),false),((2,2),true),((3,3),true)}

def t3377 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3377 : Sem (PHP 5 4) (OrbitCatalog reps) t3377 c3377 := by
  apply sem_subhit (M := {((1,1),false),((2,0),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04312, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3378 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,0),false),((2,2),true),((3,3),true)}

def t3378 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3378 : Sem (PHP 5 4) (OrbitCatalog reps) t3378 c3378 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34102, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3379 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true)}

def t3379 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3379 : Sem (PHP 5 4) (OrbitCatalog reps) t3379 c3379 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n2876)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n3144)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2969)

def c3380 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,2),true),((3,3),true)}

def t3380 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3380 : Sem (PHP 5 4) (OrbitCatalog reps) t3380 c3380 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3380 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3381 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true)}

def t3381 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3381 : Sem (PHP 5 4) (OrbitCatalog reps) t3381 c3381 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3381 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3382 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true)}

def t3382 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3382 : Sem (PHP 5 4) (OrbitCatalog reps) t3382 c3382 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3382 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3383 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true)}

def t3383 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3383 : Sem (PHP 5 4) (OrbitCatalog reps) t3383 c3383 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3383 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3384 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true)}

def t3384 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3384 : Sem (PHP 5 4) (OrbitCatalog reps) t3384 c3384 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3384 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3385 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true)}

def t3385 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3385 : Sem (PHP 5 4) (OrbitCatalog reps) t3385 c3385 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3386 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true)}

def t3386 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3386 : Sem (PHP 5 4) (OrbitCatalog reps) t3386 c3386 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3387 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true)}

def t3387 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3387 : Sem (PHP 5 4) (OrbitCatalog reps) t3387 c3387 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c3387 ((1,2),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,2),true)),({((0,2),false),((1,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c3388 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,2),true),((3,3),true)}

def t3388 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3388 : Sem (PHP 5 4) (OrbitCatalog reps) t3388 c3388 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3061)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n3211)
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3075)

def c3389 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true)}

def t3389 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3389 : Sem (PHP 5 4) (OrbitCatalog reps) t3389 c3389 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3062)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n3212)
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3076)

def c3390 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true)}

def t3390 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3390 : Sem (PHP 5 4) (OrbitCatalog reps) t3390 c3390 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3063)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n3213)
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3077)

def c3391 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true)}

def t3391 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3391 : Sem (PHP 5 4) (OrbitCatalog reps) t3391 c3391 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3064)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n3214)
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3078)

def c3392 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true)}

def t3392 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3392 : Sem (PHP 5 4) (OrbitCatalog reps) t3392 c3392 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3392 ((3,3),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((2,0),false)},((0,0),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false)),({((0,3),false),((1,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3393 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true)}

def t3393 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3393 : Sem (PHP 5 4) (OrbitCatalog reps) t3393 c3393 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c3393 ((0,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((2,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c3394 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true)}

def t3394 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3394 : Sem (PHP 5 4) (OrbitCatalog reps) t3394 c3394 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3395 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true)}

def t3395 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3395 : Sem (PHP 5 4) (OrbitCatalog reps) t3395 c3395 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3396 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,2),true),((2,1),false),((2,2),true),((3,3),true)}

def t3396 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3396 : Sem (PHP 5 4) (OrbitCatalog reps) t3396 c3396 := by
  apply sem_subhit (M := {((1,0),false),((2,1),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3397 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((1,2),true),((2,1),false),((2,2),true),((3,3),true)}

def t3397 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3397 : Sem (PHP 5 4) (OrbitCatalog reps) t3397 c3397 := by
  apply sem_subhit (M := {((1,0),false),((2,1),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3398 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,2),true),((2,1),false),((2,2),true),((3,3),true)}

def t3398 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3398 : Sem (PHP 5 4) (OrbitCatalog reps) t3398 c3398 := by
  apply sem_subhit (M := {((0,2),true),((1,0),false),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34021, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3399 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((2,2),true),((3,3),true)}

def t3399 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3399 : Sem (PHP 5 4) (OrbitCatalog reps) t3399 c3399 := by
  apply sem_subhit (M := {((2,0),false),((2,1),false),((3,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3400 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),false),((2,1),false),((2,2),true),((3,3),true)}

def t3400 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3400 : Sem (PHP 5 4) (OrbitCatalog reps) t3400 c3400 := by
  apply sem_subhit (M := {((1,2),true),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03412, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3401 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),false),((2,1),false),((2,2),true),((3,3),true)}

def t3401 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3401 : Sem (PHP 5 4) (OrbitCatalog reps) t3401 c3401 := by
  apply sem_subhit (M := {((0,2),true),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_13402, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3402 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,3),true),((3,3),true)}

def t3402 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3402 : Sem (PHP 5 4) (OrbitCatalog reps) t3402 c3402 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n2877)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n3145)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2970)

def c3403 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,3),true),((3,3),true)}

def t3403 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3403 : Sem (PHP 5 4) (OrbitCatalog reps) t3403 c3403 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3403 ((2,3),true) [({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3404 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,3),true),((3,3),true)}

def t3404 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3404 : Sem (PHP 5 4) (OrbitCatalog reps) t3404 c3404 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3404 ((2,3),true) [({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3405 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),false),((1,2),true),((2,3),true),((3,3),true)}

def t3405 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3405 : Sem (PHP 5 4) (OrbitCatalog reps) t3405 c3405 := by
  apply sem_subhit (M := {((0,1),false),((1,0),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34201, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3406 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true)}

def t3406 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3406 : Sem (PHP 5 4) (OrbitCatalog reps) t3406 c3406 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3406 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3407 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true)}

def t3407 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3407 : Sem (PHP 5 4) (OrbitCatalog reps) t3407 c3407 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3407 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3408 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true)}

def t3408 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3408 : Sem (PHP 5 4) (OrbitCatalog reps) t3408 c3408 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3408 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3409 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,2),true),((2,3),true),((3,3),true)}

def t3409 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3409 : Sem (PHP 5 4) (OrbitCatalog reps) t3409 c3409 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3065)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3215)
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3079)

def c3410 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((1,2),true),((2,3),true),((3,3),true)}

def t3410 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3410 : Sem (PHP 5 4) (OrbitCatalog reps) t3410 c3410 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3066)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3216)
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3080)

def c3411 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((1,2),true),((2,3),true),((3,3),true)}

def t3411 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3411 : Sem (PHP 5 4) (OrbitCatalog reps) t3411 c3411 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3411 ((2,3),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3412 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,2),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true)}

def t3412 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3412 : Sem (PHP 5 4) (OrbitCatalog reps) t3412 c3412 := by
  apply sem_subhit (M := {((0,0),false),((1,1),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3413 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((1,2),true),((2,3),true),((3,3),true)}

def t3413 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3413 : Sem (PHP 5 4) (OrbitCatalog reps) t3413 c3413 := by
  apply sem_subhit (M := {((1,0),false),((1,1),false),((2,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3414 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,1),false),((1,2),true),((2,3),true),((3,3),true)}

def t3414 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3414 : Sem (PHP 5 4) (OrbitCatalog reps) t3414 c3414 := by
  apply sem_subhit (M := {((0,2),true),((1,0),false),((1,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3415 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,3),true)}

def t3415 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3415 : Sem (PHP 5 4) (OrbitCatalog reps) t3415 c3415 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3415 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3416 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,3),true)}

def t3416 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3416 : Sem (PHP 5 4) (OrbitCatalog reps) t3416 c3416 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3067)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3217)
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3081)

def c3417 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((0,2),true),((1,3),true),((2,3),true),((3,3),true)}

def t3417 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3417 : Sem (PHP 5 4) (OrbitCatalog reps) t3417 c3417 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3418 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3418 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3418 : Sem (PHP 5 4) (OrbitCatalog reps) t3418 c3418 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3012 (by decide +kernel) (by decide +kernel) n2906)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3174)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2999)

def c3419 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3419 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3419 : Sem (PHP 5 4) (OrbitCatalog reps) t3419 c3419 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2909)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3177)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3002)

def c3420 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3420 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3420 : Sem (PHP 5 4) (OrbitCatalog reps) t3420 c3420 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3012 (by decide +kernel) (by decide +kernel) n2907)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3175)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3000)

def c3421 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3421 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3421 : Sem (PHP 5 4) (OrbitCatalog reps) t3421 c3421 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2910)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3178)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3003)

def c3422 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3422 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3422 : Sem (PHP 5 4) (OrbitCatalog reps) t3422 c3422 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3423 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3423 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3423 : Sem (PHP 5 4) (OrbitCatalog reps) t3423 c3423 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3424 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3424 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3424 : Sem (PHP 5 4) (OrbitCatalog reps) t3424 c3424 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3425 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3425 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3425 : Sem (PHP 5 4) (OrbitCatalog reps) t3425 c3425 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3426 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3426 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3426 : Sem (PHP 5 4) (OrbitCatalog reps) t3426 c3426 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3427 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3427 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3427 : Sem (PHP 5 4) (OrbitCatalog reps) t3427 c3427 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3428 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3428 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3428 : Sem (PHP 5 4) (OrbitCatalog reps) t3428 c3428 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3429 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3429 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3429 : Sem (PHP 5 4) (OrbitCatalog reps) t3429 c3429 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3430 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3430 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3430 : Sem (PHP 5 4) (OrbitCatalog reps) t3430 c3430 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

def c3431 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3431 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3431 : Sem (PHP 5 4) (OrbitCatalog reps) t3431 c3431 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

def c3432 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3432 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3432 : Sem (PHP 5 4) (OrbitCatalog reps) t3432 c3432 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3433 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3433 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3433 : Sem (PHP 5 4) (OrbitCatalog reps) t3433 c3433 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3434 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3434 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3434 : Sem (PHP 5 4) (OrbitCatalog reps) t3434 c3434 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2837)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n3105)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2930)

def c3435 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3435 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3435 : Sem (PHP 5 4) (OrbitCatalog reps) t3435 c3435 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03142 p4_3120 (by decide +kernel) (by decide +kernel) n2848)
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n3116)
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n2941)

def c3436 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3436 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3436 : Sem (PHP 5 4) (OrbitCatalog reps) t3436 c3436 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23041 p4_3120 (by decide +kernel) (by decide +kernel) n2854)
  · exact (sem_grid_rename reps p5_12034 p4_3120 (by decide +kernel) (by decide +kernel) n3122)
  · exact (sem_grid_rename reps p5_12034 p4_3120 (by decide +kernel) (by decide +kernel) n2947)

def c3437 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3437 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3437 : Sem (PHP 5 4) (OrbitCatalog reps) t3437 c3437 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c3437 ((3,0),true) [({((1,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c3438 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3438 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3438 : Sem (PHP 5 4) (OrbitCatalog reps) t3438 c3438 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_3120 (by decide +kernel) (by decide +kernel) n2849)
  · exact (sem_grid_rename reps p5_20134 p4_3120 (by decide +kernel) (by decide +kernel) n3117)
  · exact (sem_grid_rename reps p5_20134 p4_3120 (by decide +kernel) (by decide +kernel) n2942)

def c3439 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3439 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3439 : Sem (PHP 5 4) (OrbitCatalog reps) t3439 c3439 := by
  apply sem_subhit (M := {((0,0),false),((1,1),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3440 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3440 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3440 : Sem (PHP 5 4) (OrbitCatalog reps) t3440 c3440 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03142 p4_3021 (by decide +kernel) (by decide +kernel) n2878)
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n3146)
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n2971)

def c3441 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3441 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3441 : Sem (PHP 5 4) (OrbitCatalog reps) t3441 c3441 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23041 p4_3021 (by decide +kernel) (by decide +kernel) n2886)
  · exact (sem_grid_rename reps p5_12034 p4_3021 (by decide +kernel) (by decide +kernel) n3154)
  · exact (sem_grid_rename reps p5_12034 p4_3021 (by decide +kernel) (by decide +kernel) n2979)

def c3442 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3442 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3442 : Sem (PHP 5 4) (OrbitCatalog reps) t3442 c3442 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23041 p4_3021 (by decide +kernel) (by decide +kernel) n2893)
  · exact (sem_grid_rename reps p5_12034 p4_3021 (by decide +kernel) (by decide +kernel) n3161)
  · exact (sem_grid_rename reps p5_12034 p4_3021 (by decide +kernel) (by decide +kernel) n2986)

def c3443 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3443 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3443 : Sem (PHP 5 4) (OrbitCatalog reps) t3443 c3443 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c3443 ((3,0),true) [({((1,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c3444 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3444 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3444 : Sem (PHP 5 4) (OrbitCatalog reps) t3444 c3444 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3445 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3445 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3445 : Sem (PHP 5 4) (OrbitCatalog reps) t3445 c3445 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2838)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n3106)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2931)

def c3446 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3446 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3446 : Sem (PHP 5 4) (OrbitCatalog reps) t3446 c3446 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_3021 (by decide +kernel) (by decide +kernel) n2879)
  · exact (sem_grid_rename reps p5_20134 p4_3021 (by decide +kernel) (by decide +kernel) n3147)
  · exact (sem_grid_rename reps p5_20134 p4_3021 (by decide +kernel) (by decide +kernel) n2972)

def c3447 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3447 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3447 : Sem (PHP 5 4) (OrbitCatalog reps) t3447 c3447 := by
  apply sem_subhit (M := {((0,0),false),((1,2),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3448 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3448 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3448 : Sem (PHP 5 4) (OrbitCatalog reps) t3448 c3448 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23041 p4_3012 (by decide +kernel) (by decide +kernel) n2908)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n3176)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n3001)

def c3449 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3449 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3449 : Sem (PHP 5 4) (OrbitCatalog reps) t3449 c3449 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3102, by decide +kernel⟩
  · decide +kernel

def c3450 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3450 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3450 : Sem (PHP 5 4) (OrbitCatalog reps) t3450 c3450 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2839)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n3107)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2932)

def c3451 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3451 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3451 : Sem (PHP 5 4) (OrbitCatalog reps) t3451 c3451 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_3120 (by decide +kernel) (by decide +kernel) n2850)
  · exact (sem_grid_rename reps p5_20134 p4_3120 (by decide +kernel) (by decide +kernel) n3118)
  · exact (sem_grid_rename reps p5_20134 p4_3120 (by decide +kernel) (by decide +kernel) n2943)

def c3452 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3452 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3452 : Sem (PHP 5 4) (OrbitCatalog reps) t3452 c3452 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2840)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n3108)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2933)

def c3453 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3453 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3453 : Sem (PHP 5 4) (OrbitCatalog reps) t3453 c3453 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_3021 (by decide +kernel) (by decide +kernel) n2880)
  · exact (sem_grid_rename reps p5_20134 p4_3021 (by decide +kernel) (by decide +kernel) n3148)
  · exact (sem_grid_rename reps p5_20134 p4_3021 (by decide +kernel) (by decide +kernel) n2973)

def c3454 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3454 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3454 : Sem (PHP 5 4) (OrbitCatalog reps) t3454 c3454 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c3454 ((1,1),true) [({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c3455 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3455 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3455 : Sem (PHP 5 4) (OrbitCatalog reps) t3455 c3455 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c3455 ((1,1),true) [({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c3456 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3456 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3456 : Sem (PHP 5 4) (OrbitCatalog reps) t3456 c3456 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2841)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n3109)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2934)

def c3457 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3457 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3457 : Sem (PHP 5 4) (OrbitCatalog reps) t3457 c3457 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3457 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3458 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3458 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3458 : Sem (PHP 5 4) (OrbitCatalog reps) t3458 c3458 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3458 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3459 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3459 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3459 : Sem (PHP 5 4) (OrbitCatalog reps) t3459 c3459 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3459 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3460 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3460 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3460 : Sem (PHP 5 4) (OrbitCatalog reps) t3460 c3460 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3460 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3461 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3461 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3461 : Sem (PHP 5 4) (OrbitCatalog reps) t3461 c3461 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3461 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3462 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3462 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3462 : Sem (PHP 5 4) (OrbitCatalog reps) t3462 c3462 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3462 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3463 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3463 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3463 : Sem (PHP 5 4) (OrbitCatalog reps) t3463 c3463 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04312, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3464 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3464 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3464 : Sem (PHP 5 4) (OrbitCatalog reps) t3464 c3464 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3465 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3465 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3465 : Sem (PHP 5 4) (OrbitCatalog reps) t3465 c3465 := by
  apply sem_subhit (M := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3201, by decide +kernel⟩
  · decide +kernel

def c3466 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3466 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3466 : Sem (PHP 5 4) (OrbitCatalog reps) t3466 c3466 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3467 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3467 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3467 : Sem (PHP 5 4) (OrbitCatalog reps) t3467 c3467 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3467 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3468 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3468 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3468 : Sem (PHP 5 4) (OrbitCatalog reps) t3468 c3468 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14302, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3469 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3469 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3469 : Sem (PHP 5 4) (OrbitCatalog reps) t3469 c3469 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3470 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3470 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3470 : Sem (PHP 5 4) (OrbitCatalog reps) t3470 c3470 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c3470 ((3,0),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true)),({((1,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c3471 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3471 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3471 : Sem (PHP 5 4) (OrbitCatalog reps) t3471 c3471 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c3471 ((0,0),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true)),({((1,0),false),((4,0),false)},((4,0),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c3472 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3472 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3472 : Sem (PHP 5 4) (OrbitCatalog reps) t3472 c3472 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3473 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3473 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3473 : Sem (PHP 5 4) (OrbitCatalog reps) t3473 c3473 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3201, by decide +kernel⟩
  · decide +kernel

def c3474 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3474 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3474 : Sem (PHP 5 4) (OrbitCatalog reps) t3474 c3474 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3475 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3475 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3475 : Sem (PHP 5 4) (OrbitCatalog reps) t3475 c3475 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c3475 ((3,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c3476 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3476 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3476 : Sem (PHP 5 4) (OrbitCatalog reps) t3476 c3476 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3477 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3477 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3477 : Sem (PHP 5 4) (OrbitCatalog reps) t3477 c3477 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c3477 ((2,2),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c3478 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3478 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3478 : Sem (PHP 5 4) (OrbitCatalog reps) t3478 c3478 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3479 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3479 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3479 : Sem (PHP 5 4) (OrbitCatalog reps) t3479 c3479 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3480 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3480 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3480 : Sem (PHP 5 4) (OrbitCatalog reps) t3480 c3480 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c3480 ((1,2),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((0,2),false),((3,2),false)},((0,2),false)),({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c3481 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3481 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3481 : Sem (PHP 5 4) (OrbitCatalog reps) t3481 c3481 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3482 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3482 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3482 : Sem (PHP 5 4) (OrbitCatalog reps) t3482 c3482 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3482 ((0,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c3483 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3483 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3483 : Sem (PHP 5 4) (OrbitCatalog reps) t3483 c3483 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c3483 ((0,2),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c3484 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3484 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3484 : Sem (PHP 5 4) (OrbitCatalog reps) t3484 c3484 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3485 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3485 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3485 : Sem (PHP 5 4) (OrbitCatalog reps) t3485 c3485 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3486 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3486 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3486 : Sem (PHP 5 4) (OrbitCatalog reps) t3486 c3486 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3487 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true)}

def t3487 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3487 : Sem (PHP 5 4) (OrbitCatalog reps) t3487 c3487 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

#print axioms n3487

end RUPResearch.KernelCoverage

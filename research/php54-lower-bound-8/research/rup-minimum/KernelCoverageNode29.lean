import KernelCoverageNode28

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c3616 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((3,3),true)}

def t3616 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3616 : Sem (PHP 5 4) (OrbitCatalog reps) t3616 c3616 := by
  apply sem_subhit (M := {((3,0),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_30124, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3617 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true),((3,3),true)}

def t3617 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3617 : Sem (PHP 5 4) (OrbitCatalog reps) t3617 c3617 := by
  apply sem_subhit (M := {((3,0),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_30124, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3618 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true),((3,3),true)}

def t3618 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3618 : Sem (PHP 5 4) (OrbitCatalog reps) t3618 c3618 := by
  apply sem_subhit (M := {((3,0),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_30124, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3619 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((3,2),true),((3,3),true)}

def t3619 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3619 : Sem (PHP 5 4) (OrbitCatalog reps) t3619 c3619 := by
  apply sem_redundant (l := ((3,0),false)) (by decide +kernel)
  exact php_redundant_trace c3619 ((3,0),false) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true))] (by decide +kernel) (by decide +kernel)

def c3620 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),false),((3,1),true),((3,2),true),((3,3),true)}

def t3620 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3620 : Sem (PHP 5 4) (OrbitCatalog reps) t3620 c3620 := by
  apply sem_redundant (l := ((3,0),false)) (by decide +kernel)
  exact php_redundant_trace c3620 ((3,0),false) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true))] (by decide +kernel) (by decide +kernel)

def c3621 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),false),((3,1),true),((3,2),true),((3,3),true)}

def t3621 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3621 : Sem (PHP 5 4) (OrbitCatalog reps) t3621 c3621 := by
  apply sem_redundant (l := ((3,0),false)) (by decide +kernel)
  exact php_redundant_trace c3621 ((3,0),false) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true))] (by decide +kernel) (by decide +kernel)

def c3622 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),false),((3,1),true),((3,2),true),((3,3),true)}

def t3622 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3622 : Sem (PHP 5 4) (OrbitCatalog reps) t3622 c3622 := by
  apply sem_redundant (l := ((3,0),false)) (by decide +kernel)
  exact php_redundant_trace c3622 ((3,0),false) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true))] (by decide +kernel) (by decide +kernel)

def c3623 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((3,3),true)}

def t3623 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3623 : Sem (PHP 5 4) (OrbitCatalog reps) t3623 c3623 := by
  apply sem_redundant (l := ((3,0),false)) (by decide +kernel)
  exact php_redundant_trace c3623 ((3,0),false) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true))] (by decide +kernel) (by decide +kernel)

def c3624 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((3,3),true)}

def t3624 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3624 : Sem (PHP 5 4) (OrbitCatalog reps) t3624 c3624 := by
  apply sem_redundant (l := ((3,0),false)) (by decide +kernel)
  exact php_redundant_trace c3624 ((3,0),false) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true))] (by decide +kernel) (by decide +kernel)

def c3625 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true),((3,3),true)}

def t3625 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3625 : Sem (PHP 5 4) (OrbitCatalog reps) t3625 c3625 := by
  apply sem_redundant (l := ((3,0),false)) (by decide +kernel)
  exact php_redundant_trace c3625 ((3,0),false) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true))] (by decide +kernel) (by decide +kernel)

def c3626 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,3),true),((3,0),false),((3,1),true),((3,2),true),((3,3),true)}

def t3626 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3626 : Sem (PHP 5 4) (OrbitCatalog reps) t3626 c3626 := by
  apply sem_redundant (l := ((3,0),false)) (by decide +kernel)
  exact php_redundant_trace c3626 ((3,0),false) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true))] (by decide +kernel) (by decide +kernel)

def c3627 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t3627 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3627 : Sem (PHP 5 4) (OrbitCatalog reps) t3627 c3627 := by
  apply sem_redundant (l := ((2,0),false)) (by decide +kernel)
  exact php_redundant_trace c3627 ((2,0),false) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true))] (by decide +kernel) (by decide +kernel)

def c3628 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),false),((3,2),true),((3,3),true)}

def t3628 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3628 : Sem (PHP 5 4) (OrbitCatalog reps) t3628 c3628 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3084)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3219)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3085)

def c3629 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),false),((3,1),false),((3,2),true),((3,3),true)}

def t3629 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3629 : Sem (PHP 5 4) (OrbitCatalog reps) t3629 c3629 := by
  apply sem_subhit (M := {((2,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01423, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3630 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),false),((3,1),false),((3,2),true),((3,3),true)}

def t3630 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3630 : Sem (PHP 5 4) (OrbitCatalog reps) t3630 c3630 := by
  apply sem_subhit (M := {((1,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_02413, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3631 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),false),((3,1),false),((3,2),true),((3,3),true)}

def t3631 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3631 : Sem (PHP 5 4) (OrbitCatalog reps) t3631 c3631 := by
  apply sem_subhit (M := {((0,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_12403, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3632 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,0),false),((3,1),false),((3,2),true),((3,3),true)}

def t3632 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3632 : Sem (PHP 5 4) (OrbitCatalog reps) t3632 c3632 := by
  apply sem_subhit (M := {((2,2),false),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01423, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3633 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,0),false),((3,1),false),((3,2),true),((3,3),true)}

def t3633 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3633 : Sem (PHP 5 4) (OrbitCatalog reps) t3633 c3633 := by
  apply sem_subhit (M := {((1,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_02413, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3634 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,0),false),((3,1),false),((3,2),true),((3,3),true)}

def t3634 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3634 : Sem (PHP 5 4) (OrbitCatalog reps) t3634 c3634 := by
  apply sem_subhit (M := {((0,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_12403, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3635 : Clause (Fin 5 × Fin 4) := {((2,2),true),((2,3),true),((3,0),false),((3,1),false),((3,2),true),((3,3),true)}

def t3635 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3635 : Sem (PHP 5 4) (OrbitCatalog reps) t3635 c3635 := by
  apply sem_subhit (M := {((2,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01423, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3636 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((2,3),true),((3,2),false),((3,3),true)}

def t3636 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3636 : Sem (PHP 5 4) (OrbitCatalog reps) t3636 c3636 := by
  apply sem_subhit (M := {((2,0),false),((2,1),false),((3,2),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3637 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),false),((3,2),false),((3,3),true)}

def t3637 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3637 : Sem (PHP 5 4) (OrbitCatalog reps) t3637 c3637 := by
  apply sem_subhit (M := {((3,0),false),((3,1),false),((3,2),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_01243, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3638 : Clause (Fin 5 × Fin 4) := ∅

def t3638 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3638 : Sem (PHP 5 4) (OrbitCatalog reps) t3638 c3638 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3220)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3225)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3221)

def c3639 : Clause (Fin 5 × Fin 4) := {((3,1),true)}

def t3639 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3639 : Sem (PHP 5 4) (OrbitCatalog reps) t3639 c3639 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3221)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3229)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3226)

def c3640 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true)}

def t3640 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3640 : Sem (PHP 5 4) (OrbitCatalog reps) t3640 c3640 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3222)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3231)
  · exact (sem_grid_rename reps p5_03124 p4_1023 (by decide +kernel) (by decide +kernel) n3227)

def c3641 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true)}

def t3641 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3641 : Sem (PHP 5 4) (OrbitCatalog reps) t3641 c3641 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3223)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3232)
  · exact (sem_grid_rename reps p5_30124 p4_1023 (by decide +kernel) (by decide +kernel) n3228)

def c3642 : Clause (Fin 5 × Fin 4) := {((3,1),true)}

def t3642 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3642 : Sem (PHP 5 4) (OrbitCatalog reps) t3642 c3642 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3221)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3246)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3233)

def c3643 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true)}

def t3643 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3643 : Sem (PHP 5 4) (OrbitCatalog reps) t3643 c3643 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3222)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3247)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3234)

def c3644 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true)}

def t3644 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3644 : Sem (PHP 5 4) (OrbitCatalog reps) t3644 c3644 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3223)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3248)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3235)

def c3645 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true)}

def t3645 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3645 : Sem (PHP 5 4) (OrbitCatalog reps) t3645 c3645 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3224)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3249)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3236)

def c3646 : Clause (Fin 5 × Fin 4) := {((3,1),false)}

def t3646 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3646 : Sem (PHP 5 4) (OrbitCatalog reps) t3646 c3646 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3225)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3250)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n3229)

def c3647 : Clause (Fin 5 × Fin 4) := {((3,1),false)}

def t3647 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3647 : Sem (PHP 5 4) (OrbitCatalog reps) t3647 c3647 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3225)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3251)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3246)

def c3648 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),true)}

def t3648 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3648 : Sem (PHP 5 4) (OrbitCatalog reps) t3648 c3648 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3226)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3254)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3252)

def c3649 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),true)}

def t3649 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3649 : Sem (PHP 5 4) (OrbitCatalog reps) t3649 c3649 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3227)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3255)
  · exact (sem_grid_rename reps p5_20134 p4_1023 (by decide +kernel) (by decide +kernel) n3253)

def c3650 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),true)}

def t3650 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3650 : Sem (PHP 5 4) (OrbitCatalog reps) t3650 c3650 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3226)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3263)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3256)

def c3651 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),true)}

def t3651 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3651 : Sem (PHP 5 4) (OrbitCatalog reps) t3651 c3651 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3227)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3264)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3257)

def c3652 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,2),true)}

def t3652 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3652 : Sem (PHP 5 4) (OrbitCatalog reps) t3652 c3652 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3228)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3265)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3258)

def c3653 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),true)}

def t3653 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3653 : Sem (PHP 5 4) (OrbitCatalog reps) t3653 c3653 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3229)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3266)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n3254)

def c3654 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),true)}

def t3654 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3654 : Sem (PHP 5 4) (OrbitCatalog reps) t3654 c3654 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3229)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3267)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3263)

def c3655 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,2),true)}

def t3655 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3655 : Sem (PHP 5 4) (OrbitCatalog reps) t3655 c3655 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_2103 (by decide +kernel) (by decide +kernel) n3227)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3271)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3268)

def c3656 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,2),true)}

def t3656 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3656 : Sem (PHP 5 4) (OrbitCatalog reps) t3656 c3656 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3230)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3272)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3269)

def c3657 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,2),true)}

def t3657 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3657 : Sem (PHP 5 4) (OrbitCatalog reps) t3657 c3657 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3231)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3273)
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n3255)

def c3658 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,2),true)}

def t3658 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3658 : Sem (PHP 5 4) (OrbitCatalog reps) t3658 c3658 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3231)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3274)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3271)

def c3659 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,2),true)}

def t3659 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3659 : Sem (PHP 5 4) (OrbitCatalog reps) t3659 c3659 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2103 (by decide +kernel) (by decide +kernel) n3228)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3276)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3275)

def c3660 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,2),true)}

def t3660 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3660 : Sem (PHP 5 4) (OrbitCatalog reps) t3660 c3660 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3232)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3277)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3276)

def c3661 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,2),true)}

def t3661 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3661 : Sem (PHP 5 4) (OrbitCatalog reps) t3661 c3661 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3233)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3288)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n3256)

def c3662 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,0),true),((3,2),true)}

def t3662 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3662 : Sem (PHP 5 4) (OrbitCatalog reps) t3662 c3662 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3234)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3289)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n3257)

def c3663 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,0),true),((3,2),true)}

def t3663 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3663 : Sem (PHP 5 4) (OrbitCatalog reps) t3663 c3663 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n3235)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3290)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n3258)

def c3664 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,2),true)}

def t3664 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3664 : Sem (PHP 5 4) (OrbitCatalog reps) t3664 c3664 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3234)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3291)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3278)

def c3665 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,2),true)}

def t3665 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3665 : Sem (PHP 5 4) (OrbitCatalog reps) t3665 c3665 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3235)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3292)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3279)

def c3666 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,2),true)}

def t3666 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3666 : Sem (PHP 5 4) (OrbitCatalog reps) t3666 c3666 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3236)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3293)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3280)

def c3667 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3667 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3667 : Sem (PHP 5 4) (OrbitCatalog reps) t3667 c3667 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3237)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3296)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n3259)

def c3668 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3668 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3668 : Sem (PHP 5 4) (OrbitCatalog reps) t3668 c3668 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3237)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3297)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n3281)

def c3669 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3669 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3669 : Sem (PHP 5 4) (OrbitCatalog reps) t3669 c3669 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3238)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3298)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n3282)

def c3670 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,0),true),((3,2),true)}

def t3670 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3670 : Sem (PHP 5 4) (OrbitCatalog reps) t3670 c3670 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_1203 (by decide +kernel) (by decide +kernel) n3238)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3299)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n3283)

def c3671 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3671 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3671 : Sem (PHP 5 4) (OrbitCatalog reps) t3671 c3671 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3239)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3301)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n3260)

def c3672 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3672 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3672 : Sem (PHP 5 4) (OrbitCatalog reps) t3672 c3672 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3240)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3302)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n3261)

def c3673 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3673 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3673 : Sem (PHP 5 4) (OrbitCatalog reps) t3673 c3673 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3240)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3303)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n3284)

def c3674 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3674 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3674 : Sem (PHP 5 4) (OrbitCatalog reps) t3674 c3674 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3241)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3304)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n3285)

def c3675 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3675 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3675 : Sem (PHP 5 4) (OrbitCatalog reps) t3675 c3675 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3242)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3305)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n3286)

def c3676 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3676 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3676 : Sem (PHP 5 4) (OrbitCatalog reps) t3676 c3676 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3243)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3306)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n3262)

def c3677 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3677 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3677 : Sem (PHP 5 4) (OrbitCatalog reps) t3677 c3677 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3244)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3307)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n3287)

def c3678 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,2),true)}

def t3678 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3678 : Sem (PHP 5 4) (OrbitCatalog reps) t3678 c3678 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3246)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3308)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n3263)

def c3679 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),false),((3,2),true)}

def t3679 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3679 : Sem (PHP 5 4) (OrbitCatalog reps) t3679 c3679 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3247)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3309)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n3264)

def c3680 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),false),((3,2),true)}

def t3680 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3680 : Sem (PHP 5 4) (OrbitCatalog reps) t3680 c3680 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3248)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3310)
  · exact (sem_grid_rename reps p5_30124 p4_0213 (by decide +kernel) (by decide +kernel) n3265)

def c3681 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),true)}

def t3681 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3681 : Sem (PHP 5 4) (OrbitCatalog reps) t3681 c3681 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3229)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3308)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3288)

def c3682 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,2),true)}

def t3682 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3682 : Sem (PHP 5 4) (OrbitCatalog reps) t3682 c3682 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3231)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3309)
  · exact (sem_grid_rename reps p5_02134 p4_2103 (by decide +kernel) (by decide +kernel) n3289)

def c3683 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,2),true)}

def t3683 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3683 : Sem (PHP 5 4) (OrbitCatalog reps) t3683 c3683 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3232)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3310)
  · exact (sem_grid_rename reps p5_20134 p4_2103 (by decide +kernel) (by decide +kernel) n3290)

def c3684 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),true)}

def t3684 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3684 : Sem (PHP 5 4) (OrbitCatalog reps) t3684 c3684 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3233)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3328)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3314)

def c3685 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((3,2),true)}

def t3685 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3685 : Sem (PHP 5 4) (OrbitCatalog reps) t3685 c3685 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3234)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3329)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3315)

def c3686 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((3,2),true)}

def t3686 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3686 : Sem (PHP 5 4) (OrbitCatalog reps) t3686 c3686 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3235)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3330)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3316)

def c3687 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((3,2),true)}

def t3687 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3687 : Sem (PHP 5 4) (OrbitCatalog reps) t3687 c3687 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3236)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3331)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3317)

def c3688 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),true),((3,2),true)}

def t3688 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3688 : Sem (PHP 5 4) (OrbitCatalog reps) t3688 c3688 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3237)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3332)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3318)

def c3689 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true)}

def t3689 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3689 : Sem (PHP 5 4) (OrbitCatalog reps) t3689 c3689 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3238)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3333)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3319)

def c3690 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,1),true),((3,2),true)}

def t3690 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3690 : Sem (PHP 5 4) (OrbitCatalog reps) t3690 c3690 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3239)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3334)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3320)

def c3691 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true)}

def t3691 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3691 : Sem (PHP 5 4) (OrbitCatalog reps) t3691 c3691 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3240)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3335)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3321)

def c3692 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true)}

def t3692 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3692 : Sem (PHP 5 4) (OrbitCatalog reps) t3692 c3692 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3241)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3336)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3322)

def c3693 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true)}

def t3693 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3693 : Sem (PHP 5 4) (OrbitCatalog reps) t3693 c3693 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3242)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3337)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3323)

def c3694 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true)}

def t3694 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3694 : Sem (PHP 5 4) (OrbitCatalog reps) t3694 c3694 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3243)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3338)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3324)

def c3695 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true)}

def t3695 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3695 : Sem (PHP 5 4) (OrbitCatalog reps) t3695 c3695 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3244)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3339)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3325)

def c3696 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true)}

def t3696 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3696 : Sem (PHP 5 4) (OrbitCatalog reps) t3696 c3696 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3245)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3340)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3326)

def c3697 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),false),((3,2),true)}

def t3697 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3697 : Sem (PHP 5 4) (OrbitCatalog reps) t3697 c3697 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3247)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3341)
  · exact (sem_grid_rename reps p5_01324 p4_2103 (by decide +kernel) (by decide +kernel) n3291)

def c3698 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,1),false),((3,2),true)}

def t3698 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3698 : Sem (PHP 5 4) (OrbitCatalog reps) t3698 c3698 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3248)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3342)
  · exact (sem_grid_rename reps p5_01324 p4_2103 (by decide +kernel) (by decide +kernel) n3292)

def c3699 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true)}

def t3699 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3699 : Sem (PHP 5 4) (OrbitCatalog reps) t3699 c3699 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3249)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3343)
  · exact (sem_grid_rename reps p5_01324 p4_2103 (by decide +kernel) (by decide +kernel) n3293)

def c3700 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),true)}

def t3700 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3700 : Sem (PHP 5 4) (OrbitCatalog reps) t3700 c3700 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3246)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3344)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3328)

def c3701 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),false),((3,2),true)}

def t3701 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3701 : Sem (PHP 5 4) (OrbitCatalog reps) t3701 c3701 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3247)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3345)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3329)

def c3702 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,1),false),((3,2),true)}

def t3702 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3702 : Sem (PHP 5 4) (OrbitCatalog reps) t3702 c3702 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3248)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3346)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3330)

def c3703 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true)}

def t3703 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3703 : Sem (PHP 5 4) (OrbitCatalog reps) t3703 c3703 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3249)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3347)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3331)

def c3704 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),false)}

def t3704 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3704 : Sem (PHP 5 4) (OrbitCatalog reps) t3704 c3704 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3250)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3348)
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n3266)

def c3705 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),false)}

def t3705 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3705 : Sem (PHP 5 4) (OrbitCatalog reps) t3705 c3705 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3250)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3349)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n3308)

def c3706 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,2),false)}

def t3706 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3706 : Sem (PHP 5 4) (OrbitCatalog reps) t3706 c3706 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3251)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n3349)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n3267)

def c3707 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),false)}

def t3707 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3707 : Sem (PHP 5 4) (OrbitCatalog reps) t3707 c3707 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3251)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3350)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3344)

def c3708 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,3),true)}

def t3708 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3708 : Sem (PHP 5 4) (OrbitCatalog reps) t3708 c3708 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3252)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3352)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3351)

def c3709 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,3),true)}

def t3709 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3709 : Sem (PHP 5 4) (OrbitCatalog reps) t3709 c3709 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3252)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3356)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3353)

def c3710 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,3),true)}

def t3710 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3710 : Sem (PHP 5 4) (OrbitCatalog reps) t3710 c3710 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3253)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3357)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3354)

def c3711 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,3),true)}

def t3711 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3711 : Sem (PHP 5 4) (OrbitCatalog reps) t3711 c3711 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3254)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3358)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n3352)

def c3712 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,3),true)}

def t3712 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3712 : Sem (PHP 5 4) (OrbitCatalog reps) t3712 c3712 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3254)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3359)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3356)

def c3713 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,2),true),((3,3),true)}

def t3713 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3713 : Sem (PHP 5 4) (OrbitCatalog reps) t3713 c3713 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3713 ((0,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c3714 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,3),true)}

def t3714 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3714 : Sem (PHP 5 4) (OrbitCatalog reps) t3714 c3714 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3102 (by decide +kernel) (by decide +kernel) n3253)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3361)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3360)

def c3715 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,3),true)}

def t3715 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3715 : Sem (PHP 5 4) (OrbitCatalog reps) t3715 c3715 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3255)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3362)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3361)

def c3716 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,3),true)}

def t3716 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3716 : Sem (PHP 5 4) (OrbitCatalog reps) t3716 c3716 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3256)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3367)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3353)

def c3717 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,2),true),((3,3),true)}

def t3717 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3717 : Sem (PHP 5 4) (OrbitCatalog reps) t3717 c3717 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0312 (by decide +kernel) (by decide +kernel) n3257)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3368)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3354)

def c3718 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,2),true),((3,3),true)}

def t3718 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3718 : Sem (PHP 5 4) (OrbitCatalog reps) t3718 c3718 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3353)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3369)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n3360)

def c3719 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,3),true)}

def t3719 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3719 : Sem (PHP 5 4) (OrbitCatalog reps) t3719 c3719 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3257)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3370)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3363)

def c3720 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,3),true)}

def t3720 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3720 : Sem (PHP 5 4) (OrbitCatalog reps) t3720 c3720 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3258)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3371)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3364)

def c3721 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,0),true),((2,2),true),((3,3),true)}

def t3721 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3721 : Sem (PHP 5 4) (OrbitCatalog reps) t3721 c3721 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3354)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3372)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3365)

def c3722 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true)}

def t3722 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3722 : Sem (PHP 5 4) (OrbitCatalog reps) t3722 c3722 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3259)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3373)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3365)

def c3723 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true)}

def t3723 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3723 : Sem (PHP 5 4) (OrbitCatalog reps) t3723 c3723 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3260)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3374)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3355)

def c3724 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true)}

def t3724 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3724 : Sem (PHP 5 4) (OrbitCatalog reps) t3724 c3724 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3261)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3375)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3366)

def c3725 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,2),true),((3,3),true)}

def t3725 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3725 : Sem (PHP 5 4) (OrbitCatalog reps) t3725 c3725 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3263)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3376)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3356)

def c3726 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),false),((2,2),true),((3,3),true)}

def t3726 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3726 : Sem (PHP 5 4) (OrbitCatalog reps) t3726 c3726 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3356)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3377)
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n3361)

def c3727 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),false),((2,2),true),((3,3),true)}

def t3727 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3727 : Sem (PHP 5 4) (OrbitCatalog reps) t3727 c3727 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3264)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3378)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3357)

def c3728 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,3),true)}

def t3728 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3728 : Sem (PHP 5 4) (OrbitCatalog reps) t3728 c3728 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3254)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3376)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3367)

def c3729 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,3),true)}

def t3729 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3729 : Sem (PHP 5 4) (OrbitCatalog reps) t3729 c3729 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3255)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3378)
  · exact (sem_grid_rename reps p5_10234 p4_2103 (by decide +kernel) (by decide +kernel) n3368)

def c3730 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,3),true)}

def t3730 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3730 : Sem (PHP 5 4) (OrbitCatalog reps) t3730 c3730 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3256)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3388)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3380)

def c3731 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,3),true)}

def t3731 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3731 : Sem (PHP 5 4) (OrbitCatalog reps) t3731 c3731 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3257)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3389)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3381)

def c3732 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,3),true)}

def t3732 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3732 : Sem (PHP 5 4) (OrbitCatalog reps) t3732 c3732 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3258)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3390)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3382)

def c3733 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true)}

def t3733 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3733 : Sem (PHP 5 4) (OrbitCatalog reps) t3733 c3733 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3259)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3391)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3383)

def c3734 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true)}

def t3734 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3734 : Sem (PHP 5 4) (OrbitCatalog reps) t3734 c3734 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3260)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3392)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3384)

def c3735 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true)}

def t3735 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3735 : Sem (PHP 5 4) (OrbitCatalog reps) t3735 c3735 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n3355)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3393)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n3387)

def c3736 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true)}

def t3736 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3736 : Sem (PHP 5 4) (OrbitCatalog reps) t3736 c3736 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3261)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3394)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3385)

def c3737 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true)}

def t3737 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3737 : Sem (PHP 5 4) (OrbitCatalog reps) t3737 c3737 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3262)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3395)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3386)

def c3738 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((2,2),true),((3,3),true)}

def t3738 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3738 : Sem (PHP 5 4) (OrbitCatalog reps) t3738 c3738 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3264)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3396)
  · exact (sem_grid_rename reps p5_02134 p4_2103 (by decide +kernel) (by decide +kernel) n3370)

def c3739 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true)}

def t3739 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3739 : Sem (PHP 5 4) (OrbitCatalog reps) t3739 c3739 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n3357)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3397)
  · exact (sem_grid_rename reps p5_12034 p4_2103 (by decide +kernel) (by decide +kernel) n3373)

def c3740 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true)}

def t3740 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3740 : Sem (PHP 5 4) (OrbitCatalog reps) t3740 c3740 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3265)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3398)
  · exact (sem_grid_rename reps p5_02134 p4_2103 (by decide +kernel) (by decide +kernel) n3371)

def c3741 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((3,3),true)}

def t3741 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3741 : Sem (PHP 5 4) (OrbitCatalog reps) t3741 c3741 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3263)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3399)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3388)

def c3742 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((2,2),true),((3,3),true)}

def t3742 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3742 : Sem (PHP 5 4) (OrbitCatalog reps) t3742 c3742 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3264)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3400)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3389)

def c3743 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true)}

def t3743 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3743 : Sem (PHP 5 4) (OrbitCatalog reps) t3743 c3743 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3743 ((0,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

#print axioms n3743

end RUPResearch.KernelCoverage

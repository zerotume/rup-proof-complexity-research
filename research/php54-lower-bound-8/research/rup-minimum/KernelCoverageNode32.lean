import KernelCoverageNode31

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c4000 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),false),((1,3),true),((2,3),true),((3,1),true),((3,3),true)}

def t4000 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4000 : Sem (PHP 5 4) (OrbitCatalog reps) t4000 c4000 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_0213, by decide +kernel⟩
  · decide +kernel

def c4001 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),true),((3,1),false),((3,3),true)}

def t4001 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4001 : Sem (PHP 5 4) (OrbitCatalog reps) t4001 c4001 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3341)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3607)
  · exact (sem_grid_rename reps p5_03124 p4_0132 (by decide +kernel) (by decide +kernel) n3396)

def c4002 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),false),((2,3),true),((3,1),false),((3,3),true)}

def t4002 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4002 : Sem (PHP 5 4) (OrbitCatalog reps) t4002 c4002 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c4002 ((1,0),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c4003 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),false),((2,3),true),((3,1),false),((3,3),true)}

def t4003 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4003 : Sem (PHP 5 4) (OrbitCatalog reps) t4003 c4003 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04231, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4004 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),false),((3,3),true)}

def t4004 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4004 : Sem (PHP 5 4) (OrbitCatalog reps) t4004 c4004 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3344)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3608)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3399)

def c4005 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,1),false),((3,3),true)}

def t4005 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4005 : Sem (PHP 5 4) (OrbitCatalog reps) t4005 c4005 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3308)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3608)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3589)

def c4006 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true),((3,1),false),((3,3),true)}

def t4006 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4006 : Sem (PHP 5 4) (OrbitCatalog reps) t4006 c4006 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4007 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),false),((2,3),true),((3,1),false),((3,3),true)}

def t4007 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4007 : Sem (PHP 5 4) (OrbitCatalog reps) t4007 c4007 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4008 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,3),true),((3,1),false),((3,3),true)}

def t4008 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4008 : Sem (PHP 5 4) (OrbitCatalog reps) t4008 c4008 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_24103, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4009 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true)}

def t4009 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4009 : Sem (PHP 5 4) (OrbitCatalog reps) t4009 c4009 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3120 (by decide +kernel) (by decide +kernel) n3448)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3610)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3609)

def c4010 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true)}

def t4010 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4010 : Sem (PHP 5 4) (OrbitCatalog reps) t4010 c4010 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4011 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),true),((3,3),true)}

def t4011 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4011 : Sem (PHP 5 4) (OrbitCatalog reps) t4011 c4011 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3314)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3619)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3611)

def c4012 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((3,2),true),((3,3),true)}

def t4012 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4012 : Sem (PHP 5 4) (OrbitCatalog reps) t4012 c4012 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3315)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3620)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3612)

def c4013 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((3,2),true),((3,3),true)}

def t4013 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4013 : Sem (PHP 5 4) (OrbitCatalog reps) t4013 c4013 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3316)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3621)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3613)

def c4014 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((3,2),true),((3,3),true)}

def t4014 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4014 : Sem (PHP 5 4) (OrbitCatalog reps) t4014 c4014 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3317)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3622)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3614)

def c4015 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)}

def t4015 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4015 : Sem (PHP 5 4) (OrbitCatalog reps) t4015 c4015 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3318)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3623)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3615)

def c4016 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)}

def t4016 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4016 : Sem (PHP 5 4) (OrbitCatalog reps) t4016 c4016 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3319)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3624)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3616)

def c4017 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)}

def t4017 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4017 : Sem (PHP 5 4) (OrbitCatalog reps) t4017 c4017 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3320)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3625)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3617)

def c4018 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)}

def t4018 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4018 : Sem (PHP 5 4) (OrbitCatalog reps) t4018 c4018 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04123, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4019 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)}

def t4019 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4019 : Sem (PHP 5 4) (OrbitCatalog reps) t4019 c4019 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4020 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)}

def t4020 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4020 : Sem (PHP 5 4) (OrbitCatalog reps) t4020 c4020 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4021 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)}

def t4021 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4021 : Sem (PHP 5 4) (OrbitCatalog reps) t4021 c4021 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04213, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4022 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)}

def t4022 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4022 : Sem (PHP 5 4) (OrbitCatalog reps) t4022 c4022 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4023 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((3,3),true)}

def t4023 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4023 : Sem (PHP 5 4) (OrbitCatalog reps) t4023 c4023 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4024 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4024 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4024 : Sem (PHP 5 4) (OrbitCatalog reps) t4024 c4024 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3327)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3626)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3618)

def c4025 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4025 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4025 : Sem (PHP 5 4) (OrbitCatalog reps) t4025 c4025 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4025 ((2,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((3,0),false)},((1,0),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4026 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4026 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4026 : Sem (PHP 5 4) (OrbitCatalog reps) t4026 c4026 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c4026 ((0,0),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c4027 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4027 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4027 : Sem (PHP 5 4) (OrbitCatalog reps) t4027 c4027 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4028 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4028 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4028 : Sem (PHP 5 4) (OrbitCatalog reps) t4028 c4028 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4029 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4029 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4029 : Sem (PHP 5 4) (OrbitCatalog reps) t4029 c4029 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4029 ((1,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4030 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4030 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4030 : Sem (PHP 5 4) (OrbitCatalog reps) t4030 c4030 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4030 ((2,0),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((2,0),false),((3,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4031 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4031 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4031 : Sem (PHP 5 4) (OrbitCatalog reps) t4031 c4031 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4032 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4032 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4032 : Sem (PHP 5 4) (OrbitCatalog reps) t4032 c4032 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c4032 ((1,0),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((0,0),false),((3,0),false)},((0,0),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((3,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((3,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c4033 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4033 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4033 : Sem (PHP 5 4) (OrbitCatalog reps) t4033 c4033 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04213, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4034 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4034 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4034 : Sem (PHP 5 4) (OrbitCatalog reps) t4034 c4034 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04213, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4035 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4035 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4035 : Sem (PHP 5 4) (OrbitCatalog reps) t4035 c4035 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4036 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4036 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4036 : Sem (PHP 5 4) (OrbitCatalog reps) t4036 c4036 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4037 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4037 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4037 : Sem (PHP 5 4) (OrbitCatalog reps) t4037 c4037 := by
  apply sem_subhit (M := {((0,2),true),((1,1),true),((1,2),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_0312, by decide +kernel⟩
  · decide +kernel

def c4038 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4038 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4038 : Sem (PHP 5 4) (OrbitCatalog reps) t4038 c4038 := by
  apply sem_subhit (M := {((0,2),true),((1,1),true),((1,2),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_0312, by decide +kernel⟩
  · decide +kernel

def c4039 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4039 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4039 : Sem (PHP 5 4) (OrbitCatalog reps) t4039 c4039 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4040 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,3),true),((2,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4040 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4040 : Sem (PHP 5 4) (OrbitCatalog reps) t4040 c4040 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4041 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)}

def t4041 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4041 : Sem (PHP 5 4) (OrbitCatalog reps) t4041 c4041 := by
  apply sem_subhit (M := {((2,1),true),((2,2),true),((2,3),true),((3,1),true),((3,2),true),((3,3),true)})
  · exact ⟨{((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01423, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4042 : Clause (Fin 5 × Fin 4) := {((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4042 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4042 : Sem (PHP 5 4) (OrbitCatalog reps) t4042 c4042 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3334)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3627)
  · exact (sem_grid_rename reps p5_01324 p4_3201 (by decide +kernel) (by decide +kernel) n3587)

def c4043 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4043 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4043 : Sem (PHP 5 4) (OrbitCatalog reps) t4043 c4043 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c4043 ((1,0),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true)),({((0,0),false),((2,0),false)},((0,0),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c4044 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4044 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4044 : Sem (PHP 5 4) (OrbitCatalog reps) t4044 c4044 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c4044 ((0,0),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true)),({((0,0),false),((2,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c4045 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4045 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4045 : Sem (PHP 5 4) (OrbitCatalog reps) t4045 c4045 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4046 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4046 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4046 : Sem (PHP 5 4) (OrbitCatalog reps) t4046 c4046 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4047 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4047 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4047 : Sem (PHP 5 4) (OrbitCatalog reps) t4047 c4047 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4048 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4048 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4048 : Sem (PHP 5 4) (OrbitCatalog reps) t4048 c4048 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4049 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),false),((3,2),true),((3,3),true)}

def t4049 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4049 : Sem (PHP 5 4) (OrbitCatalog reps) t4049 c4049 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3628)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3632)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3629)

def c4050 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),true),((3,3),true)}

def t4050 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4050 : Sem (PHP 5 4) (OrbitCatalog reps) t4050 c4050 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3328)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3628)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3619)

def c4051 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),false),((3,2),true),((3,3),true)}

def t4051 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4051 : Sem (PHP 5 4) (OrbitCatalog reps) t4051 c4051 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3329)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3629)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3620)

def c4052 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,1),false),((3,2),true),((3,3),true)}

def t4052 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4052 : Sem (PHP 5 4) (OrbitCatalog reps) t4052 c4052 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3330)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3630)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3621)

def c4053 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true),((3,3),true)}

def t4053 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4053 : Sem (PHP 5 4) (OrbitCatalog reps) t4053 c4053 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3331)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3631)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3622)

def c4054 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4054 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4054 : Sem (PHP 5 4) (OrbitCatalog reps) t4054 c4054 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3332)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3633)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3623)

def c4055 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4055 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4055 : Sem (PHP 5 4) (OrbitCatalog reps) t4055 c4055 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c4055 ((0,1),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c4056 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4056 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4056 : Sem (PHP 5 4) (OrbitCatalog reps) t4056 c4056 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3333)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3634)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3624)

def c4057 : Clause (Fin 5 × Fin 4) := {((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4057 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4057 : Sem (PHP 5 4) (OrbitCatalog reps) t4057 c4057 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3334)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3635)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3625)

def c4058 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4058 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4058 : Sem (PHP 5 4) (OrbitCatalog reps) t4058 c4058 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c4058 ((1,1),true) [({((1,1),false),((3,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c4059 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4059 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4059 : Sem (PHP 5 4) (OrbitCatalog reps) t4059 c4059 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c4059 ((0,0),true) [({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true)),({((0,0),false),((2,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c4060 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4060 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4060 : Sem (PHP 5 4) (OrbitCatalog reps) t4060 c4060 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c4060 ((0,1),true) [({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c4061 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4061 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4061 : Sem (PHP 5 4) (OrbitCatalog reps) t4061 c4061 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c4061 ((1,0),true) [({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true)),({((0,0),false),((2,0),false)},((0,0),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c4062 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4062 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4062 : Sem (PHP 5 4) (OrbitCatalog reps) t4062 c4062 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c4062 ((0,0),true) [({((3,1),false),((4,1),false)},((4,1),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true)),({((0,0),false),((2,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c4063 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4063 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4063 : Sem (PHP 5 4) (OrbitCatalog reps) t4063 c4063 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4064 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4064 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4064 : Sem (PHP 5 4) (OrbitCatalog reps) t4064 c4064 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4065 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4065 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4065 : Sem (PHP 5 4) (OrbitCatalog reps) t4065 c4065 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4066 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4066 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4066 : Sem (PHP 5 4) (OrbitCatalog reps) t4066 c4066 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4067 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4067 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4067 : Sem (PHP 5 4) (OrbitCatalog reps) t4067 c4067 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4068 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4068 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4068 : Sem (PHP 5 4) (OrbitCatalog reps) t4068 c4068 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4069 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4069 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4069 : Sem (PHP 5 4) (OrbitCatalog reps) t4069 c4069 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4070 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4070 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4070 : Sem (PHP 5 4) (OrbitCatalog reps) t4070 c4070 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_3102, by decide +kernel⟩
  · decide +kernel

def c4071 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4071 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4071 : Sem (PHP 5 4) (OrbitCatalog reps) t4071 c4071 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4072 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4072 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4072 : Sem (PHP 5 4) (OrbitCatalog reps) t4072 c4072 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4073 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4073 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4073 : Sem (PHP 5 4) (OrbitCatalog reps) t4073 c4073 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4074 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,3),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4074 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4074 : Sem (PHP 5 4) (OrbitCatalog reps) t4074 c4074 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4075 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4075 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4075 : Sem (PHP 5 4) (OrbitCatalog reps) t4075 c4075 := by
  apply sem_subhit (M := {((1,2),true),((1,3),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4076 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4076 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4076 : Sem (PHP 5 4) (OrbitCatalog reps) t4076 c4076 := by
  apply sem_subhit (M := {((1,2),true),((1,3),true),((2,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4077 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4077 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4077 : Sem (PHP 5 4) (OrbitCatalog reps) t4077 c4077 := by
  apply sem_subhit (M := {((0,2),true),((1,2),true),((1,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4078 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4078 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4078 : Sem (PHP 5 4) (OrbitCatalog reps) t4078 c4078 := by
  apply sem_subhit (M := {((0,2),true),((1,2),true),((1,3),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4079 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4079 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4079 : Sem (PHP 5 4) (OrbitCatalog reps) t4079 c4079 := by
  apply sem_subhit (M := {((0,2),true),((0,3),true),((1,2),true),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4080 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((2,3),true),((3,1),false),((3,2),true),((3,3),true)}

def t4080 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4080 : Sem (PHP 5 4) (OrbitCatalog reps) t4080 c4080 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c4080 ((2,1),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((2,1),false),((3,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c4081 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,3),true),((3,2),false),((3,3),true)}

def t4081 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4081 : Sem (PHP 5 4) (OrbitCatalog reps) t4081 c4081 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3341)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3636)
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n3595)

def c4082 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),false),((2,3),true),((3,2),false),((3,3),true)}

def t4082 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4082 : Sem (PHP 5 4) (OrbitCatalog reps) t4082 c4082 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c4082 ((1,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((2,1),false),((4,1),false)},((4,1),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c4083 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),false),((2,3),true),((3,2),false),((3,3),true)}

def t4083 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4083 : Sem (PHP 5 4) (OrbitCatalog reps) t4083 c4083 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4084 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),false),((2,3),true),((3,2),false),((3,3),true)}

def t4084 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4084 : Sem (PHP 5 4) (OrbitCatalog reps) t4084 c4084 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c4084 ((0,1),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((2,1),false),((4,1),false)},((4,1),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((0,1),false),((2,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c4085 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,1),false),((2,3),true),((3,2),false),((3,3),true)}

def t4085 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4085 : Sem (PHP 5 4) (OrbitCatalog reps) t4085 c4085 := by
  apply sem_subhit (M := {((1,3),true),((2,1),false),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4086 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,1),false),((2,3),true),((3,2),false),((3,3),true)}

def t4086 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4086 : Sem (PHP 5 4) (OrbitCatalog reps) t4086 c4086 := by
  apply sem_subhit (M := {((1,3),true),((2,1),false),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4087 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,1),false),((2,3),true),((3,2),false),((3,3),true)}

def t4087 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4087 : Sem (PHP 5 4) (OrbitCatalog reps) t4087 c4087 := by
  apply sem_subhit (M := {((0,3),true),((2,1),false),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4088 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4088 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4088 : Sem (PHP 5 4) (OrbitCatalog reps) t4088 c4088 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c4088 ((3,0),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c4089 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4089 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4089 : Sem (PHP 5 4) (OrbitCatalog reps) t4089 c4089 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_3021, by decide +kernel⟩
  · decide +kernel

def c4090 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4090 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4090 : Sem (PHP 5 4) (OrbitCatalog reps) t4090 c4090 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_3021, by decide +kernel⟩
  · decide +kernel

def c4091 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),false),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4091 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4091 : Sem (PHP 5 4) (OrbitCatalog reps) t4091 c4091 := by
  apply sem_subhit (M := {((1,3),true),((2,0),false),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4092 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),false),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4092 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4092 : Sem (PHP 5 4) (OrbitCatalog reps) t4092 c4092 := by
  apply sem_subhit (M := {((1,3),true),((2,0),false),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4093 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,0),false),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4093 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4093 : Sem (PHP 5 4) (OrbitCatalog reps) t4093 c4093 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_3021, by decide +kernel⟩
  · decide +kernel

def c4094 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),false),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4094 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4094 : Sem (PHP 5 4) (OrbitCatalog reps) t4094 c4094 := by
  apply sem_subhit (M := {((0,3),true),((2,0),false),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4095 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),false),((3,2),false),((3,3),true)}

def t4095 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4095 : Sem (PHP 5 4) (OrbitCatalog reps) t4095 c4095 := by
  apply sem_subhit (M := {((2,3),true),((3,0),false),((3,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01423, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4096 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),false),((3,1),true),((3,2),false),((3,3),true)}

def t4096 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4096 : Sem (PHP 5 4) (OrbitCatalog reps) t4096 c4096 := by
  apply sem_subhit (M := {((2,3),true),((3,0),false),((3,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01423, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4097 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),false),((3,3),true)}

def t4097 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4097 : Sem (PHP 5 4) (OrbitCatalog reps) t4097 c4097 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3344)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3637)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3628)

def c4098 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,1),false),((3,2),false),((3,3),true)}

def t4098 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4098 : Sem (PHP 5 4) (OrbitCatalog reps) t4098 c4098 := by
  apply sem_subhit (M := {((2,3),true),((3,1),false),((3,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01423, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4099 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,1),false),((3,2),false),((3,3),true)}

def t4099 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4099 : Sem (PHP 5 4) (OrbitCatalog reps) t4099 c4099 := by
  apply sem_subhit (M := {((1,3),true),((3,1),false),((3,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_02413, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4100 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,1),false),((3,2),false),((3,3),true)}

def t4100 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4100 : Sem (PHP 5 4) (OrbitCatalog reps) t4100 c4100 := by
  apply sem_subhit (M := {((0,3),true),((3,1),false),((3,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_12403, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4101 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),false),((3,3),false)}

def t4101 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4101 : Sem (PHP 5 4) (OrbitCatalog reps) t4101 c4101 := by
  apply sem_subhit (M := {((1,1),false),((2,2),false),((3,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4102 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),false),((3,3),false)}

def t4102 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4102 : Sem (PHP 5 4) (OrbitCatalog reps) t4102 c4102 := by
  apply sem_subhit (M := {((2,1),false),((2,2),false),((3,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4103 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,0),false),((3,3),false)}

def t4103 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4103 : Sem (PHP 5 4) (OrbitCatalog reps) t4103 c4103 := by
  apply sem_subhit (M := {((2,2),false),((3,0),false),((3,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01423, p4_1032, by decide +kernel⟩
  · decide +kernel

def c4104 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),false),((2,3),true),((3,3),false)}

def t4104 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4104 : Sem (PHP 5 4) (OrbitCatalog reps) t4104 c4104 := by
  apply sem_subhit (M := {((2,1),false),((2,2),false),((3,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4105 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((2,2),false),((2,3),true),((3,3),false)}

def t4105 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4105 : Sem (PHP 5 4) (OrbitCatalog reps) t4105 c4105 := by
  apply sem_subhit (M := {((2,1),false),((2,2),false),((3,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4106 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),false),((3,3),false)}

def t4106 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n4106 : Sem (PHP 5 4) (OrbitCatalog reps) t4106 c4106 := by
  apply sem_subhit (M := {((3,1),false),((3,2),false),((3,3),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_01243, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4107 : Clause (Fin 5 × Fin 4) := ∅

def t4107 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4107 : Sem (PHP 5 4) (OrbitCatalog reps) t4107 c4107 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3638)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3647)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3642)

def c4108 : Clause (Fin 5 × Fin 4) := {((3,2),true)}

def t4108 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4108 : Sem (PHP 5 4) (OrbitCatalog reps) t4108 c4108 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3639)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3654)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3650)

def c4109 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true)}

def t4109 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4109 : Sem (PHP 5 4) (OrbitCatalog reps) t4109 c4109 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3640)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3658)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3655)

def c4110 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true)}

def t4110 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4110 : Sem (PHP 5 4) (OrbitCatalog reps) t4110 c4110 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3641)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3660)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3659)

def c4111 : Clause (Fin 5 × Fin 4) := {((3,2),true)}

def t4111 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4111 : Sem (PHP 5 4) (OrbitCatalog reps) t4111 c4111 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3642)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3700)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3684)

def c4112 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true)}

def t4112 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4112 : Sem (PHP 5 4) (OrbitCatalog reps) t4112 c4112 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3643)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3701)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3685)

def c4113 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true)}

def t4113 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4113 : Sem (PHP 5 4) (OrbitCatalog reps) t4113 c4113 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3644)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3702)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3686)

def c4114 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true)}

def t4114 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4114 : Sem (PHP 5 4) (OrbitCatalog reps) t4114 c4114 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3645)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3703)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3687)

def c4115 : Clause (Fin 5 × Fin 4) := {((3,2),false)}

def t4115 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4115 : Sem (PHP 5 4) (OrbitCatalog reps) t4115 c4115 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3646)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3705)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n3681)

def c4116 : Clause (Fin 5 × Fin 4) := {((3,2),false)}

def t4116 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4116 : Sem (PHP 5 4) (OrbitCatalog reps) t4116 c4116 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3647)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3707)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3700)

def c4117 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,3),true)}

def t4117 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4117 : Sem (PHP 5 4) (OrbitCatalog reps) t4117 c4117 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3648)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3712)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3709)

def c4118 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,2),true),((3,3),true)}

def t4118 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4118 : Sem (PHP 5 4) (OrbitCatalog reps) t4118 c4118 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n3708)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3713)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3710)

def c4119 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,3),true)}

def t4119 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4119 : Sem (PHP 5 4) (OrbitCatalog reps) t4119 c4119 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3649)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3715)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3714)

def c4120 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,3),true)}

def t4120 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4120 : Sem (PHP 5 4) (OrbitCatalog reps) t4120 c4120 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3650)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3741)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3730)

def c4121 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,3),true)}

def t4121 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4121 : Sem (PHP 5 4) (OrbitCatalog reps) t4121 c4121 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3651)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3742)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3731)

def c4122 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,3),true)}

def t4122 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4122 : Sem (PHP 5 4) (OrbitCatalog reps) t4122 c4122 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n3710)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3743)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3733)

def c4123 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,3),true)}

def t4123 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4123 : Sem (PHP 5 4) (OrbitCatalog reps) t4123 c4123 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3652)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3744)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3732)

def c4124 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,3),true)}

def t4124 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4124 : Sem (PHP 5 4) (OrbitCatalog reps) t4124 c4124 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3653)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3745)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n3728)

def c4125 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,2),false),((3,3),true)}

def t4125 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4125 : Sem (PHP 5 4) (OrbitCatalog reps) t4125 c4125 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n3711)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3746)
  · exact (sem_grid_rename reps p5_12034 p4_2013 (by decide +kernel) (by decide +kernel) n3729)

def c4126 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,3),true)}

def t4126 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4126 : Sem (PHP 5 4) (OrbitCatalog reps) t4126 c4126 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3654)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3747)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3741)

def c4127 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),false),((3,3),true)}

def t4127 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4127 : Sem (PHP 5 4) (OrbitCatalog reps) t4127 c4127 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4127 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

#print axioms n4127

end RUPResearch.KernelCoverage

import KernelCoverageNode32

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c4128 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),false),((3,3),true)}

def t4128 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4128 : Sem (PHP 5 4) (OrbitCatalog reps) t4128 c4128 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4128 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c4129 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,3),true)}

def t4129 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4129 : Sem (PHP 5 4) (OrbitCatalog reps) t4129 c4129 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3655)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3756)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3752)

def c4130 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,3),true)}

def t4130 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4130 : Sem (PHP 5 4) (OrbitCatalog reps) t4130 c4130 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3656)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3757)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3753)

def c4131 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true),((3,3),true)}

def t4131 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4131 : Sem (PHP 5 4) (OrbitCatalog reps) t4131 c4131 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3657)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3758)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n3751)

def c4132 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true),((3,3),true)}

def t4132 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4132 : Sem (PHP 5 4) (OrbitCatalog reps) t4132 c4132 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3658)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3759)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3756)

def c4133 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,3),true),((3,3),true)}

def t4133 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4133 : Sem (PHP 5 4) (OrbitCatalog reps) t4133 c4133 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4133 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4134 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,3),true),((3,3),true)}

def t4134 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4134 : Sem (PHP 5 4) (OrbitCatalog reps) t4134 c4134 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3659)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3761)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3760)

def c4135 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,3),true),((3,3),true)}

def t4135 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4135 : Sem (PHP 5 4) (OrbitCatalog reps) t4135 c4135 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3660)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3762)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3761)

def c4136 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,3),true)}

def t4136 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4136 : Sem (PHP 5 4) (OrbitCatalog reps) t4136 c4136 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3661)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3822)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3785)

def c4137 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,0),true),((3,3),true)}

def t4137 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4137 : Sem (PHP 5 4) (OrbitCatalog reps) t4137 c4137 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3662)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3823)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3786)

def c4138 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,0),true),((3,3),true)}

def t4138 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4138 : Sem (PHP 5 4) (OrbitCatalog reps) t4138 c4138 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3663)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3824)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3787)

def c4139 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,0),true),((3,3),true)}

def t4139 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4139 : Sem (PHP 5 4) (OrbitCatalog reps) t4139 c4139 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0312 (by decide +kernel) (by decide +kernel) n3716)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3825)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3788)

def c4140 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,0),true),((3,3),true)}

def t4140 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4140 : Sem (PHP 5 4) (OrbitCatalog reps) t4140 c4140 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0312 (by decide +kernel) (by decide +kernel) n3717)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3826)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3789)

def c4141 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,0),true),((3,3),true)}

def t4141 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4141 : Sem (PHP 5 4) (OrbitCatalog reps) t4141 c4141 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_0312 (by decide +kernel) (by decide +kernel) n3748)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3828)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3791)

def c4142 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((3,0),true),((3,3),true)}

def t4142 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4142 : Sem (PHP 5 4) (OrbitCatalog reps) t4142 c4142 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3763)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3829)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3792)

def c4143 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((3,0),true),((3,3),true)}

def t4143 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4143 : Sem (PHP 5 4) (OrbitCatalog reps) t4143 c4143 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3764)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3830)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3793)

def c4144 : Clause (Fin 5 × Fin 4) := {((1,1),false),((3,0),true),((3,3),true)}

def t4144 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4144 : Sem (PHP 5 4) (OrbitCatalog reps) t4144 c4144 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3819)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3836)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3820)

def c4145 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((3,0),true),((3,3),true)}

def t4145 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4145 : Sem (PHP 5 4) (OrbitCatalog reps) t4145 c4145 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3718)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3827)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3790)

def c4146 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((3,0),true),((3,3),true)}

def t4146 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4146 : Sem (PHP 5 4) (OrbitCatalog reps) t4146 c4146 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3765)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3831)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3794)

def c4147 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((3,0),true),((3,3),true)}

def t4147 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4147 : Sem (PHP 5 4) (OrbitCatalog reps) t4147 c4147 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3766)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3832)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3795)

def c4148 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((3,0),true),((3,3),true)}

def t4148 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4148 : Sem (PHP 5 4) (OrbitCatalog reps) t4148 c4148 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_1302 (by decide +kernel) (by decide +kernel) n3775)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3833)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3798)

def c4149 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((3,0),true),((3,3),true)}

def t4149 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4149 : Sem (PHP 5 4) (OrbitCatalog reps) t4149 c4149 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13024 p4_1302 (by decide +kernel) (by decide +kernel) n3776)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3834)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3799)

def c4150 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((3,0),true),((3,3),true)}

def t4150 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4150 : Sem (PHP 5 4) (OrbitCatalog reps) t4150 c4150 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n3781)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3835)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3801)

def c4151 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,3),true)}

def t4151 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4151 : Sem (PHP 5 4) (OrbitCatalog reps) t4151 c4151 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3664)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3837)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3802)

def c4152 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,3),true)}

def t4152 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4152 : Sem (PHP 5 4) (OrbitCatalog reps) t4152 c4152 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3665)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3838)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3803)

def c4153 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,3),true)}

def t4153 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4153 : Sem (PHP 5 4) (OrbitCatalog reps) t4153 c4153 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3666)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3839)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3804)

def c4154 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((3,0),true),((3,3),true)}

def t4154 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4154 : Sem (PHP 5 4) (OrbitCatalog reps) t4154 c4154 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0312 (by decide +kernel) (by decide +kernel) n3719)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3840)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3805)

def c4155 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true)}

def t4155 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4155 : Sem (PHP 5 4) (OrbitCatalog reps) t4155 c4155 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0312 (by decide +kernel) (by decide +kernel) n3720)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3841)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3806)

def c4156 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true)}

def t4156 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4156 : Sem (PHP 5 4) (OrbitCatalog reps) t4156 c4156 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_0312 (by decide +kernel) (by decide +kernel) n3749)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3843)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3808)

def c4157 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true)}

def t4157 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4157 : Sem (PHP 5 4) (OrbitCatalog reps) t4157 c4157 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3767)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3844)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3809)

def c4158 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true)}

def t4158 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4158 : Sem (PHP 5 4) (OrbitCatalog reps) t4158 c4158 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3768)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3845)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3810)

def c4159 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((3,0),true),((3,3),true)}

def t4159 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4159 : Sem (PHP 5 4) (OrbitCatalog reps) t4159 c4159 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4160 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true)}

def t4160 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4160 : Sem (PHP 5 4) (OrbitCatalog reps) t4160 c4160 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3721)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3842)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3807)

def c4161 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true)}

def t4161 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4161 : Sem (PHP 5 4) (OrbitCatalog reps) t4161 c4161 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3769)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3846)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3811)

def c4162 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true)}

def t4162 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4162 : Sem (PHP 5 4) (OrbitCatalog reps) t4162 c4162 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3770)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3847)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3812)

def c4163 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true)}

def t4163 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4163 : Sem (PHP 5 4) (OrbitCatalog reps) t4163 c4163 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_1302 (by decide +kernel) (by decide +kernel) n3777)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3848)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3815)

def c4164 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true)}

def t4164 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4164 : Sem (PHP 5 4) (OrbitCatalog reps) t4164 c4164 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_1302 (by decide +kernel) (by decide +kernel) n3778)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3849)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3816)

def c4165 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true)}

def t4165 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4165 : Sem (PHP 5 4) (OrbitCatalog reps) t4165 c4165 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n3782)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3850)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3818)

def c4166 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,0),true),((3,3),true)}

def t4166 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4166 : Sem (PHP 5 4) (OrbitCatalog reps) t4166 c4166 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c4166 ((3,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c4167 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((3,0),true),((3,3),true)}

def t4167 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4167 : Sem (PHP 5 4) (OrbitCatalog reps) t4167 c4167 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c4167 ((3,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c4168 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((3,0),true),((3,3),true)}

def t4168 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4168 : Sem (PHP 5 4) (OrbitCatalog reps) t4168 c4168 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c4168 ((3,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c4169 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),false),((3,0),true),((3,3),true)}

def t4169 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4169 : Sem (PHP 5 4) (OrbitCatalog reps) t4169 c4169 := by
  apply sem_subhit (M := {((1,1),false),((2,0),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04312, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4170 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),false),((3,0),true),((3,3),true)}

def t4170 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4170 : Sem (PHP 5 4) (OrbitCatalog reps) t4170 c4170 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c4170 ((3,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c4171 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),false),((3,0),true),((3,3),true)}

def t4171 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4171 : Sem (PHP 5 4) (OrbitCatalog reps) t4171 c4171 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c4171 ((3,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c4172 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),false),((3,0),true),((3,3),true)}

def t4172 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4172 : Sem (PHP 5 4) (OrbitCatalog reps) t4172 c4172 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c4173 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4173 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4173 : Sem (PHP 5 4) (OrbitCatalog reps) t4173 c4173 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3667)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3858)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3851)

def c4174 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,3),true),((3,0),true),((3,3),true)}

def t4174 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4174 : Sem (PHP 5 4) (OrbitCatalog reps) t4174 c4174 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3771)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3859)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3852)

def c4175 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4175 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4175 : Sem (PHP 5 4) (OrbitCatalog reps) t4175 c4175 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3668)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3860)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3853)

def c4176 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4176 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4176 : Sem (PHP 5 4) (OrbitCatalog reps) t4176 c4176 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3669)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3861)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3854)

def c4177 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4177 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4177 : Sem (PHP 5 4) (OrbitCatalog reps) t4177 c4177 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3722)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3862)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3855)

def c4178 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4178 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4178 : Sem (PHP 5 4) (OrbitCatalog reps) t4178 c4178 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3772)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3863)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3856)

def c4179 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4179 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4179 : Sem (PHP 5 4) (OrbitCatalog reps) t4179 c4179 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_1302 (by decide +kernel) (by decide +kernel) n3779)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3864)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3857)

def c4180 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,3),true),((3,0),true),((3,3),true)}

def t4180 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4180 : Sem (PHP 5 4) (OrbitCatalog reps) t4180 c4180 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c4180 ((3,0),true) [({((1,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c4181 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((2,3),true),((3,0),true),((3,3),true)}

def t4181 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4181 : Sem (PHP 5 4) (OrbitCatalog reps) t4181 c4181 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c4181 ((0,0),true) [({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c4182 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((2,3),true),((3,0),true),((3,3),true)}

def t4182 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4182 : Sem (PHP 5 4) (OrbitCatalog reps) t4182 c4182 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c4182 ((3,0),true) [({((1,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c4183 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((2,3),true),((3,0),true),((3,3),true)}

def t4183 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4183 : Sem (PHP 5 4) (OrbitCatalog reps) t4183 c4183 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4183 ((2,3),true) [({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4184 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true)}

def t4184 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4184 : Sem (PHP 5 4) (OrbitCatalog reps) t4184 c4184 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3670)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3866)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3865)

def c4185 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,3),true),((2,3),true),((3,0),true),((3,3),true)}

def t4185 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4185 : Sem (PHP 5 4) (OrbitCatalog reps) t4185 c4185 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c4185 ((3,0),true) [({((0,0),false),((1,0),false)},((1,0),false)),({((0,0),false),((4,0),false)},((4,0),false)),({((0,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c4186 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4186 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4186 : Sem (PHP 5 4) (OrbitCatalog reps) t4186 c4186 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3671)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3876)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3868)

def c4187 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4187 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4187 : Sem (PHP 5 4) (OrbitCatalog reps) t4187 c4187 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3672)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3877)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3869)

def c4188 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4188 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4188 : Sem (PHP 5 4) (OrbitCatalog reps) t4188 c4188 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3723)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3878)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3870)

def c4189 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4189 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4189 : Sem (PHP 5 4) (OrbitCatalog reps) t4189 c4189 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3773)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3879)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3871)

def c4190 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4190 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4190 : Sem (PHP 5 4) (OrbitCatalog reps) t4190 c4190 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3673)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3880)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3872)

def c4191 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4191 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4191 : Sem (PHP 5 4) (OrbitCatalog reps) t4191 c4191 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3674)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3881)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3873)

def c4192 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4192 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4192 : Sem (PHP 5 4) (OrbitCatalog reps) t4192 c4192 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3724)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3882)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3874)

def c4193 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4193 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4193 : Sem (PHP 5 4) (OrbitCatalog reps) t4193 c4193 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3774)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3883)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3875)

def c4194 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4194 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4194 : Sem (PHP 5 4) (OrbitCatalog reps) t4194 c4194 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4194 ((2,0),true) [({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4195 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4195 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4195 : Sem (PHP 5 4) (OrbitCatalog reps) t4195 c4195 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4195 ((2,0),true) [({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4196 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4196 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4196 : Sem (PHP 5 4) (OrbitCatalog reps) t4196 c4196 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3675)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3885)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3884)

def c4197 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4197 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4197 : Sem (PHP 5 4) (OrbitCatalog reps) t4197 c4197 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4197 ((2,0),true) [({((0,0),false),((1,0),false)},((1,0),false)),({((0,0),false),((4,0),false)},((4,0),false)),({((0,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4198 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4198 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4198 : Sem (PHP 5 4) (OrbitCatalog reps) t4198 c4198 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3676)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3888)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3886)

def c4199 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4199 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4199 : Sem (PHP 5 4) (OrbitCatalog reps) t4199 c4199 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3677)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3889)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3887)

def c4200 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4200 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4200 : Sem (PHP 5 4) (OrbitCatalog reps) t4200 c4200 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c4200 ((1,0),true) [({((0,0),false),((1,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c4201 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,3),true)}

def t4201 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4201 : Sem (PHP 5 4) (OrbitCatalog reps) t4201 c4201 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3678)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3898)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3890)

def c4202 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,0),false),((3,3),true)}

def t4202 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4202 : Sem (PHP 5 4) (OrbitCatalog reps) t4202 c4202 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0312 (by decide +kernel) (by decide +kernel) n3725)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3899)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3891)

def c4203 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,0),false),((3,3),true)}

def t4203 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4203 : Sem (PHP 5 4) (OrbitCatalog reps) t4203 c4203 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_0312 (by decide +kernel) (by decide +kernel) n3750)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3901)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3893)

def c4204 : Clause (Fin 5 × Fin 4) := {((1,1),false),((3,0),false),((3,3),true)}

def t4204 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4204 : Sem (PHP 5 4) (OrbitCatalog reps) t4204 c4204 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3894)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3902)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3895)

def c4205 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((3,0),false),((3,3),true)}

def t4205 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4205 : Sem (PHP 5 4) (OrbitCatalog reps) t4205 c4205 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3726)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3900)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3892)

def c4206 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((3,0),false),((3,3),true)}

def t4206 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4206 : Sem (PHP 5 4) (OrbitCatalog reps) t4206 c4206 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3896)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3903)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3897)

def c4207 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),false),((3,3),true)}

def t4207 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4207 : Sem (PHP 5 4) (OrbitCatalog reps) t4207 c4207 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3679)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3906)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3904)

def c4208 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,3),true),((3,0),false),((3,3),true)}

def t4208 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4208 : Sem (PHP 5 4) (OrbitCatalog reps) t4208 c4208 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3727)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3907)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3905)

def c4209 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),false),((3,3),true)}

def t4209 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4209 : Sem (PHP 5 4) (OrbitCatalog reps) t4209 c4209 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3680)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3909)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3908)

def c4210 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4210 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4210 : Sem (PHP 5 4) (OrbitCatalog reps) t4210 c4210 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3914)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3916)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3915)

def c4211 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4211 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4211 : Sem (PHP 5 4) (OrbitCatalog reps) t4211 c4211 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_3210 (by decide +kernel) (by decide +kernel) n3780)
  · exact (sem_grid_rename reps p5_21034 p4_2301 (by decide +kernel) (by decide +kernel) n3913)
  · exact (sem_grid_rename reps p5_20134 p4_2301 (by decide +kernel) (by decide +kernel) n3912)

def c4212 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4212 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4212 : Sem (PHP 5 4) (OrbitCatalog reps) t4212 c4212 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3210 (by decide +kernel) (by decide +kernel) n3792)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3922)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3917)

def c4213 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4213 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4213 : Sem (PHP 5 4) (OrbitCatalog reps) t4213 c4213 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3210 (by decide +kernel) (by decide +kernel) n3796)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3923)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n3918)

def c4214 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4214 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4214 : Sem (PHP 5 4) (OrbitCatalog reps) t4214 c4214 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n3915)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3924)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3919)

def c4215 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4215 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4215 : Sem (PHP 5 4) (OrbitCatalog reps) t4215 c4215 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3210 (by decide +kernel) (by decide +kernel) n3794)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3925)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3920)

def c4216 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4216 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4216 : Sem (PHP 5 4) (OrbitCatalog reps) t4216 c4216 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3210 (by decide +kernel) (by decide +kernel) n3800)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3926)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n3921)

def c4217 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4217 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4217 : Sem (PHP 5 4) (OrbitCatalog reps) t4217 c4217 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4218 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4218 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4218 : Sem (PHP 5 4) (OrbitCatalog reps) t4218 c4218 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4219 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4219 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4219 : Sem (PHP 5 4) (OrbitCatalog reps) t4219 c4219 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4220 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4220 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4220 : Sem (PHP 5 4) (OrbitCatalog reps) t4220 c4220 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4221 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4221 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4221 : Sem (PHP 5 4) (OrbitCatalog reps) t4221 c4221 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4222 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4222 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4222 : Sem (PHP 5 4) (OrbitCatalog reps) t4222 c4222 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_3210 (by decide +kernel) (by decide +kernel) n3793)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3928)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3927)

def c4223 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4223 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4223 : Sem (PHP 5 4) (OrbitCatalog reps) t4223 c4223 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4224 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4224 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4224 : Sem (PHP 5 4) (OrbitCatalog reps) t4224 c4224 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_2310 (by decide +kernel) (by decide +kernel) n3797)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3930)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3929)

def c4225 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4225 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4225 : Sem (PHP 5 4) (OrbitCatalog reps) t4225 c4225 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4226 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),true),((3,1),true),((3,3),true)}

def t4226 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4226 : Sem (PHP 5 4) (OrbitCatalog reps) t4226 c4226 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2310 (by decide +kernel) (by decide +kernel) n3821)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3932)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3931)

def c4227 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),false),((2,3),true),((3,1),true),((3,3),true)}

def t4227 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4227 : Sem (PHP 5 4) (OrbitCatalog reps) t4227 c4227 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c4227 ((1,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c4228 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),false),((2,3),true),((3,1),true),((3,3),true)}

def t4228 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4228 : Sem (PHP 5 4) (OrbitCatalog reps) t4228 c4228 := by
  apply sem_subhit (M := {((1,0),false),((2,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4229 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,3),true)}

def t4229 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4229 : Sem (PHP 5 4) (OrbitCatalog reps) t4229 c4229 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3933)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3944)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3938)

def c4230 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t4230 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4230 : Sem (PHP 5 4) (OrbitCatalog reps) t4230 c4230 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3934)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3945)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3941)

def c4231 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t4231 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4231 : Sem (PHP 5 4) (OrbitCatalog reps) t4231 c4231 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3935)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3946)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3943)

def c4232 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t4232 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4232 : Sem (PHP 5 4) (OrbitCatalog reps) t4232 c4232 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3938)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3950)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3947)

def c4233 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t4233 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4233 : Sem (PHP 5 4) (OrbitCatalog reps) t4233 c4233 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3939)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3951)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3948)

def c4234 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t4234 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4234 : Sem (PHP 5 4) (OrbitCatalog reps) t4234 c4234 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3940)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3952)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3949)

def c4235 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),true),((3,1),true),((3,3),true)}

def t4235 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4235 : Sem (PHP 5 4) (OrbitCatalog reps) t4235 c4235 := by
  apply sem_redundant (l := ((3,1),true)) (by decide +kernel)
  exact php_redundant_trace c4235 ((3,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false))] (by decide +kernel) (by decide +kernel)

def c4236 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4236 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4236 : Sem (PHP 5 4) (OrbitCatalog reps) t4236 c4236 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n3936)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3954)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3953)

def c4237 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4237 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4237 : Sem (PHP 5 4) (OrbitCatalog reps) t4237 c4237 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n3941)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3957)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3955)

def c4238 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4238 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4238 : Sem (PHP 5 4) (OrbitCatalog reps) t4238 c4238 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n3942)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3958)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3956)

def c4239 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4239 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4239 : Sem (PHP 5 4) (OrbitCatalog reps) t4239 c4239 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4240 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4240 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4240 : Sem (PHP 5 4) (OrbitCatalog reps) t4240 c4240 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4241 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4241 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4241 : Sem (PHP 5 4) (OrbitCatalog reps) t4241 c4241 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3021 (by decide +kernel) (by decide +kernel) n3943)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3960)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3959)

def c4242 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,3),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4242 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4242 : Sem (PHP 5 4) (OrbitCatalog reps) t4242 c4242 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4243 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4243 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4243 : Sem (PHP 5 4) (OrbitCatalog reps) t4243 c4243 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0321 (by decide +kernel) (by decide +kernel) n3937)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3962)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3961)

def c4244 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4244 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4244 : Sem (PHP 5 4) (OrbitCatalog reps) t4244 c4244 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04123, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4245 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4245 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4245 : Sem (PHP 5 4) (OrbitCatalog reps) t4245 c4245 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4246 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((3,3),true)}

def t4246 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4246 : Sem (PHP 5 4) (OrbitCatalog reps) t4246 c4246 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3963)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3975)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3969)

def c4247 : Clause (Fin 5 × Fin 4) := {((1,2),true),((3,0),false),((3,1),true),((3,3),true)}

def t4247 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4247 : Sem (PHP 5 4) (OrbitCatalog reps) t4247 c4247 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3966)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3976)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3972)

def c4248 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((3,0),false),((3,1),true),((3,3),true)}

def t4248 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4248 : Sem (PHP 5 4) (OrbitCatalog reps) t4248 c4248 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3968)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3977)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3974)

def c4249 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t4249 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4249 : Sem (PHP 5 4) (OrbitCatalog reps) t4249 c4249 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0321 (by decide +kernel) (by decide +kernel) n3964)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3982)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3979)

def c4250 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t4250 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4250 : Sem (PHP 5 4) (OrbitCatalog reps) t4250 c4250 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3978)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3983)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3980)

def c4251 : Clause (Fin 5 × Fin 4) := {((0,2),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t4251 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4251 : Sem (PHP 5 4) (OrbitCatalog reps) t4251 c4251 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0321 (by decide +kernel) (by decide +kernel) n3967)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3984)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3981)

def c4252 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t4252 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4252 : Sem (PHP 5 4) (OrbitCatalog reps) t4252 c4252 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0321 (by decide +kernel) (by decide +kernel) n3965)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3986)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3985)

def c4253 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t4253 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4253 : Sem (PHP 5 4) (OrbitCatalog reps) t4253 c4253 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3987)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3989)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3988)

def c4254 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),true),((3,1),false),((3,3),true)}

def t4254 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4254 : Sem (PHP 5 4) (OrbitCatalog reps) t4254 c4254 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4001)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4003)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4002)

def c4255 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,3),true)}

def t4255 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4255 : Sem (PHP 5 4) (OrbitCatalog reps) t4255 c4255 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3681)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4005)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3990)

#print axioms n4255

end RUPResearch.KernelCoverage

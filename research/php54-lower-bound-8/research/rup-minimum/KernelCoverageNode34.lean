import KernelCoverageNode33

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c4256 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true),((3,3),true)}

def t4256 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4256 : Sem (PHP 5 4) (OrbitCatalog reps) t4256 c4256 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3682)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4006)
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n3991)

def c4257 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),false),((2,3),true),((3,3),true)}

def t4257 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4257 : Sem (PHP 5 4) (OrbitCatalog reps) t4257 c4257 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3729)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4007)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3996)

def c4258 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,3),true),((3,3),true)}

def t4258 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4258 : Sem (PHP 5 4) (OrbitCatalog reps) t4258 c4258 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3683)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4008)
  · exact (sem_grid_rename reps p5_20134 p4_3021 (by decide +kernel) (by decide +kernel) n3992)

def c4259 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true)}

def t4259 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4259 : Sem (PHP 5 4) (OrbitCatalog reps) t4259 c4259 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3120 (by decide +kernel) (by decide +kernel) n3795)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n4010)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n4009)

def c4260 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true)}

def t4260 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4260 : Sem (PHP 5 4) (OrbitCatalog reps) t4260 c4260 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4261 : Clause (Fin 5 × Fin 4) := {((3,2),true),((3,3),true)}

def t4261 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4261 : Sem (PHP 5 4) (OrbitCatalog reps) t4261 c4261 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3684)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4050)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4011)

def c4262 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((3,3),true)}

def t4262 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4262 : Sem (PHP 5 4) (OrbitCatalog reps) t4262 c4262 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3685)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4051)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4012)

def c4263 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((3,3),true)}

def t4263 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4263 : Sem (PHP 5 4) (OrbitCatalog reps) t4263 c4263 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3686)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4052)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4013)

def c4264 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((3,3),true)}

def t4264 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4264 : Sem (PHP 5 4) (OrbitCatalog reps) t4264 c4264 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3687)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4053)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4014)

def c4265 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4265 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4265 : Sem (PHP 5 4) (OrbitCatalog reps) t4265 c4265 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3688)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4054)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4015)

def c4266 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4266 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4266 : Sem (PHP 5 4) (OrbitCatalog reps) t4266 c4266 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3733)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4055)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4024)

def c4267 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4267 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4267 : Sem (PHP 5 4) (OrbitCatalog reps) t4267 c4267 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3689)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4056)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4016)

def c4268 : Clause (Fin 5 × Fin 4) := {((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4268 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4268 : Sem (PHP 5 4) (OrbitCatalog reps) t4268 c4268 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3690)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4057)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4017)

def c4269 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4269 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4269 : Sem (PHP 5 4) (OrbitCatalog reps) t4269 c4269 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3734)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4058)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4025)

def c4270 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4270 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4270 : Sem (PHP 5 4) (OrbitCatalog reps) t4270 c4270 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n3754)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4060)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4029)

def c4271 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4271 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4271 : Sem (PHP 5 4) (OrbitCatalog reps) t4271 c4271 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3735)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n4059)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4026)

def c4272 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4272 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4272 : Sem (PHP 5 4) (OrbitCatalog reps) t4272 c4272 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3783)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4061)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4030)

def c4273 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4273 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4273 : Sem (PHP 5 4) (OrbitCatalog reps) t4273 c4273 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n3867)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4062)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4032)

def c4274 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4274 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4274 : Sem (PHP 5 4) (OrbitCatalog reps) t4274 c4274 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3691)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4063)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4018)

def c4275 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4275 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4275 : Sem (PHP 5 4) (OrbitCatalog reps) t4275 c4275 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3736)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4064)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4027)

def c4276 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4276 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4276 : Sem (PHP 5 4) (OrbitCatalog reps) t4276 c4276 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3784)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4065)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4031)

def c4277 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4277 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4277 : Sem (PHP 5 4) (OrbitCatalog reps) t4277 c4277 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3692)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4066)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4019)

def c4278 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4278 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4278 : Sem (PHP 5 4) (OrbitCatalog reps) t4278 c4278 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3102 (by decide +kernel) (by decide +kernel) n3809)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4067)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4033)

def c4279 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4279 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4279 : Sem (PHP 5 4) (OrbitCatalog reps) t4279 c4279 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3102 (by decide +kernel) (by decide +kernel) n3811)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4068)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4034)

def c4280 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4280 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4280 : Sem (PHP 5 4) (OrbitCatalog reps) t4280 c4280 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3102 (by decide +kernel) (by decide +kernel) n3810)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4069)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4035)

def c4281 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4281 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4281 : Sem (PHP 5 4) (OrbitCatalog reps) t4281 c4281 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3102 (by decide +kernel) (by decide +kernel) n3812)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n4070)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n4036)

def c4282 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4282 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4282 : Sem (PHP 5 4) (OrbitCatalog reps) t4282 c4282 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3693)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4071)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4020)

def c4283 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4283 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4283 : Sem (PHP 5 4) (OrbitCatalog reps) t4283 c4283 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3102 (by decide +kernel) (by decide +kernel) n3813)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4072)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4037)

def c4284 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4284 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4284 : Sem (PHP 5 4) (OrbitCatalog reps) t4284 c4284 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3201 (by decide +kernel) (by decide +kernel) n3919)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4074)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4040)

def c4285 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4285 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4285 : Sem (PHP 5 4) (OrbitCatalog reps) t4285 c4285 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13024 p4_3120 (by decide +kernel) (by decide +kernel) n3817)
  · exact (sem_grid_rename reps p5_10234 p4_1032 (by decide +kernel) (by decide +kernel) n4073)
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n4038)

def c4286 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4286 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4286 : Sem (PHP 5 4) (OrbitCatalog reps) t4286 c4286 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3694)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4075)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4021)

def c4287 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4287 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4287 : Sem (PHP 5 4) (OrbitCatalog reps) t4287 c4287 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3737)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4076)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4028)

def c4288 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4288 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4288 : Sem (PHP 5 4) (OrbitCatalog reps) t4288 c4288 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3695)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4077)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4022)

def c4289 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4289 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4289 : Sem (PHP 5 4) (OrbitCatalog reps) t4289 c4289 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3102 (by decide +kernel) (by decide +kernel) n3814)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4078)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4039)

def c4290 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4290 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4290 : Sem (PHP 5 4) (OrbitCatalog reps) t4290 c4290 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3696)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4079)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4023)

def c4291 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4291 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4291 : Sem (PHP 5 4) (OrbitCatalog reps) t4291 c4291 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3201 (by decide +kernel) (by decide +kernel) n3947)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4080)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4041)

def c4292 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4292 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4292 : Sem (PHP 5 4) (OrbitCatalog reps) t4292 c4292 := by
  apply sem_subhit (M := {((1,2),true),((2,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04132, p4_1032, by decide +kernel⟩
  · decide +kernel

def c4293 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4293 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4293 : Sem (PHP 5 4) (OrbitCatalog reps) t4293 c4293 := by
  apply sem_subhit (M := {((0,2),true),((2,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14032, p4_1032, by decide +kernel⟩
  · decide +kernel

def c4294 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)}

def t4294 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4294 : Sem (PHP 5 4) (OrbitCatalog reps) t4294 c4294 := by
  apply sem_subhit (M := {((0,2),true),((2,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14032, p4_1032, by decide +kernel⟩
  · decide +kernel

def c4295 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,2),false),((3,3),true)}

def t4295 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4295 : Sem (PHP 5 4) (OrbitCatalog reps) t4295 c4295 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3697)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4081)
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n3993)

def c4296 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,2),false),((3,3),true)}

def t4296 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4296 : Sem (PHP 5 4) (OrbitCatalog reps) t4296 c4296 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3738)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4082)
  · exact (sem_grid_rename reps p5_02314 p4_3021 (by decide +kernel) (by decide +kernel) n3997)

def c4297 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),true),((3,2),false),((3,3),true)}

def t4297 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4297 : Sem (PHP 5 4) (OrbitCatalog reps) t4297 c4297 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n3755)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4084)
  · exact (sem_grid_rename reps p5_12304 p4_3021 (by decide +kernel) (by decide +kernel) n4000)

def c4298 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,3),true),((3,2),false),((3,3),true)}

def t4298 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4298 : Sem (PHP 5 4) (OrbitCatalog reps) t4298 c4298 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04231, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4299 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,2),false),((3,3),true)}

def t4299 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4299 : Sem (PHP 5 4) (OrbitCatalog reps) t4299 c4299 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3739)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n4083)
  · exact (sem_grid_rename reps p5_20314 p4_3021 (by decide +kernel) (by decide +kernel) n3998)

def c4300 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,3),true),((3,2),false),((3,3),true)}

def t4300 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4300 : Sem (PHP 5 4) (OrbitCatalog reps) t4300 c4300 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04231, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4301 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,2),false),((3,3),true)}

def t4301 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4301 : Sem (PHP 5 4) (OrbitCatalog reps) t4301 c4301 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3698)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4085)
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n3994)

def c4302 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,2),false),((3,3),true)}

def t4302 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4302 : Sem (PHP 5 4) (OrbitCatalog reps) t4302 c4302 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3740)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4086)
  · exact (sem_grid_rename reps p5_20314 p4_3021 (by decide +kernel) (by decide +kernel) n3999)

def c4303 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,2),false),((3,3),true)}

def t4303 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4303 : Sem (PHP 5 4) (OrbitCatalog reps) t4303 c4303 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3699)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4087)
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n3995)

def c4304 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),true),((2,3),true),((3,2),false),((3,3),true)}

def t4304 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4304 : Sem (PHP 5 4) (OrbitCatalog reps) t4304 c4304 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04231, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4305 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4305 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4305 : Sem (PHP 5 4) (OrbitCatalog reps) t4305 c4305 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n3969)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4088)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4042)

def c4306 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4306 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4306 : Sem (PHP 5 4) (OrbitCatalog reps) t4306 c4306 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n3972)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4089)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4043)

def c4307 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4307 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4307 : Sem (PHP 5 4) (OrbitCatalog reps) t4307 c4307 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n3974)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4090)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4044)

def c4308 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4308 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4308 : Sem (PHP 5 4) (OrbitCatalog reps) t4308 c4308 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n3970)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4091)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4045)

def c4309 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4309 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4309 : Sem (PHP 5 4) (OrbitCatalog reps) t4309 c4309 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3201 (by decide +kernel) (by decide +kernel) n3980)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4092)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4048)

def c4310 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4310 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4310 : Sem (PHP 5 4) (OrbitCatalog reps) t4310 c4310 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3201 (by decide +kernel) (by decide +kernel) n3973)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4093)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4046)

def c4311 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4311 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4311 : Sem (PHP 5 4) (OrbitCatalog reps) t4311 c4311 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n3971)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4094)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4047)

def c4312 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,3),true),((3,0),true),((3,2),false),((3,3),true)}

def t4312 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4312 : Sem (PHP 5 4) (OrbitCatalog reps) t4312 c4312 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4313 : Clause (Fin 5 × Fin 4) := {((3,2),false),((3,3),true)}

def t4313 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4313 : Sem (PHP 5 4) (OrbitCatalog reps) t4313 c4313 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3700)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4097)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4050)

def c4314 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,2),false),((3,3),true)}

def t4314 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4314 : Sem (PHP 5 4) (OrbitCatalog reps) t4314 c4314 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3701)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4098)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4051)

def c4315 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4315 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4315 : Sem (PHP 5 4) (OrbitCatalog reps) t4315 c4315 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4315 ((1,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c4316 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4316 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4316 : Sem (PHP 5 4) (OrbitCatalog reps) t4316 c4316 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4316 ((1,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c4317 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,2),false),((3,3),true)}

def t4317 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4317 : Sem (PHP 5 4) (OrbitCatalog reps) t4317 c4317 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3702)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4099)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4052)

def c4318 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,3),true),((3,2),false),((3,3),true)}

def t4318 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4318 : Sem (PHP 5 4) (OrbitCatalog reps) t4318 c4318 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4318 ((0,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4319 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,2),false),((3,3),true)}

def t4319 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4319 : Sem (PHP 5 4) (OrbitCatalog reps) t4319 c4319 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3703)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4100)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4053)

def c4320 : Clause (Fin 5 × Fin 4) := {((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4320 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4320 : Sem (PHP 5 4) (OrbitCatalog reps) t4320 c4320 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c4320 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c4321 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4321 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4321 : Sem (PHP 5 4) (OrbitCatalog reps) t4321 c4321 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c4321 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c4322 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4322 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4322 : Sem (PHP 5 4) (OrbitCatalog reps) t4322 c4322 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c4322 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c4323 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4323 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4323 : Sem (PHP 5 4) (OrbitCatalog reps) t4323 c4323 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c4323 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c4324 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4324 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4324 : Sem (PHP 5 4) (OrbitCatalog reps) t4324 c4324 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c4324 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((0,3),false),((1,3),false)},((0,3),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c4325 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4325 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4325 : Sem (PHP 5 4) (OrbitCatalog reps) t4325 c4325 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_3210, by decide +kernel⟩
  · decide +kernel

def c4326 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4326 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4326 : Sem (PHP 5 4) (OrbitCatalog reps) t4326 c4326 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c4326 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c4327 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4327 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4327 : Sem (PHP 5 4) (OrbitCatalog reps) t4327 c4327 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c4327 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c4328 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4328 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4328 : Sem (PHP 5 4) (OrbitCatalog reps) t4328 c4328 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4328 ((1,3),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4329 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4329 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4329 : Sem (PHP 5 4) (OrbitCatalog reps) t4329 c4329 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4329 ((0,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4330 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4330 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4330 : Sem (PHP 5 4) (OrbitCatalog reps) t4330 c4330 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c4330 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c4331 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4331 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4331 : Sem (PHP 5 4) (OrbitCatalog reps) t4331 c4331 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4332 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4332 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4332 : Sem (PHP 5 4) (OrbitCatalog reps) t4332 c4332 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4333 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4333 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4333 : Sem (PHP 5 4) (OrbitCatalog reps) t4333 c4333 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4334 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4334 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4334 : Sem (PHP 5 4) (OrbitCatalog reps) t4334 c4334 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_1230, by decide +kernel⟩
  · decide +kernel

def c4335 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4335 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4335 : Sem (PHP 5 4) (OrbitCatalog reps) t4335 c4335 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4336 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4336 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4336 : Sem (PHP 5 4) (OrbitCatalog reps) t4336 c4336 := by
  apply sem_subhit (M := {((0,3),true),((1,0),true),((1,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4337 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,1),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4337 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4337 : Sem (PHP 5 4) (OrbitCatalog reps) t4337 c4337 := by
  apply sem_subhit (M := {((0,0),true),((0,3),true),((1,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4338 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4338 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4338 : Sem (PHP 5 4) (OrbitCatalog reps) t4338 c4338 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4338 ((1,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c4339 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4339 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4339 : Sem (PHP 5 4) (OrbitCatalog reps) t4339 c4339 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4339 ((1,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c4340 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4340 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4340 : Sem (PHP 5 4) (OrbitCatalog reps) t4340 c4340 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4340 ((1,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c4341 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4341 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4341 : Sem (PHP 5 4) (OrbitCatalog reps) t4341 c4341 := by
  apply sem_subhit (M := {((0,0),true),((0,3),true),((1,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4342 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4342 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4342 : Sem (PHP 5 4) (OrbitCatalog reps) t4342 c4342 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4342 ((0,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4343 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4343 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4343 : Sem (PHP 5 4) (OrbitCatalog reps) t4343 c4343 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c4343 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c4344 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4344 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4344 : Sem (PHP 5 4) (OrbitCatalog reps) t4344 c4344 := by
  apply sem_subhit (M := {((1,3),true),((2,0),true),((2,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4345 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,0),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4345 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4345 : Sem (PHP 5 4) (OrbitCatalog reps) t4345 c4345 := by
  apply sem_subhit (M := {((1,3),true),((2,0),true),((2,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4346 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),true),((2,2),true),((2,3),true),((3,2),false),((3,3),true)}

def t4346 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4346 : Sem (PHP 5 4) (OrbitCatalog reps) t4346 c4346 := by
  apply sem_subhit (M := {((0,3),true),((2,0),true),((2,3),true),((3,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4347 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,3),false)}

def t4347 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4347 : Sem (PHP 5 4) (OrbitCatalog reps) t4347 c4347 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3704)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4101)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3910)

def c4348 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),false),((3,3),false)}

def t4348 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4348 : Sem (PHP 5 4) (OrbitCatalog reps) t4348 c4348 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4348 ((1,2),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c4349 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,3),false)}

def t4349 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4349 : Sem (PHP 5 4) (OrbitCatalog reps) t4349 c4349 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3705)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4102)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4005)

def c4350 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),false),((3,3),false)}

def t4350 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4350 : Sem (PHP 5 4) (OrbitCatalog reps) t4350 c4350 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4350 ((1,2),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c4351 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),false),((3,3),false)}

def t4351 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4351 : Sem (PHP 5 4) (OrbitCatalog reps) t4351 c4351 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c4352 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),false),((3,3),false)}

def t4352 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4352 : Sem (PHP 5 4) (OrbitCatalog reps) t4352 c4352 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4352 ((0,2),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4353 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,2),false),((3,3),false)}

def t4353 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4353 : Sem (PHP 5 4) (OrbitCatalog reps) t4353 c4353 := by
  apply sem_subhit (M := {((1,2),false),((2,2),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4354 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,0),true),((3,3),false)}

def t4354 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4354 : Sem (PHP 5 4) (OrbitCatalog reps) t4354 c4354 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c4354 ((3,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c4355 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),false),((3,0),true),((3,3),false)}

def t4355 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4355 : Sem (PHP 5 4) (OrbitCatalog reps) t4355 c4355 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c4355 ((1,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((1,0),false),((2,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c4356 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),false),((3,0),true),((3,3),false)}

def t4356 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4356 : Sem (PHP 5 4) (OrbitCatalog reps) t4356 c4356 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c4356 ((0,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((0,0),false),((2,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c4357 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((3,0),true),((3,3),false)}

def t4357 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4357 : Sem (PHP 5 4) (OrbitCatalog reps) t4357 c4357 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_2031, by decide +kernel⟩
  · decide +kernel

def c4358 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),false),((3,0),true),((3,3),false)}

def t4358 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4358 : Sem (PHP 5 4) (OrbitCatalog reps) t4358 c4358 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_2031, by decide +kernel⟩
  · decide +kernel

def c4359 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((3,0),true),((3,3),false)}

def t4359 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4359 : Sem (PHP 5 4) (OrbitCatalog reps) t4359 c4359 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_2031, by decide +kernel⟩
  · decide +kernel

def c4360 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),false),((3,0),true),((3,3),false)}

def t4360 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4360 : Sem (PHP 5 4) (OrbitCatalog reps) t4360 c4360 := by
  apply sem_subhit (M := {((1,1),false),((2,0),false),((3,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_04312, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4361 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,0),false),((3,0),true),((3,3),false)}

def t4361 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4361 : Sem (PHP 5 4) (OrbitCatalog reps) t4361 c4361 := by
  apply sem_subhit (M := {((1,1),false),((2,0),false),((3,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_04312, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4362 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),false),((3,0),true),((3,3),false)}

def t4362 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4362 : Sem (PHP 5 4) (OrbitCatalog reps) t4362 c4362 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_2031, by decide +kernel⟩
  · decide +kernel

def c4363 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,0),false),((3,0),true),((3,3),false)}

def t4363 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4363 : Sem (PHP 5 4) (OrbitCatalog reps) t4363 c4363 := by
  apply sem_subhit (M := {((1,1),false),((2,0),false),((3,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_04312, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4364 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,3),false)}

def t4364 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4364 : Sem (PHP 5 4) (OrbitCatalog reps) t4364 c4364 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3706)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4103)
  · exact (sem_grid_rename reps p5_01324 p4_1302 (by decide +kernel) (by decide +kernel) n3911)

def c4365 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),false),((3,3),false)}

def t4365 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4365 : Sem (PHP 5 4) (OrbitCatalog reps) t4365 c4365 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4365 ((2,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((3,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4366 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,0),false),((3,3),false)}

def t4366 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4366 : Sem (PHP 5 4) (OrbitCatalog reps) t4366 c4366 := by
  apply sem_subhit (M := {((2,0),false),((3,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4367 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),true),((3,1),true),((3,3),false)}

def t4367 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4367 : Sem (PHP 5 4) (OrbitCatalog reps) t4367 c4367 := by
  apply sem_redundant (l := ((3,1),true)) (by decide +kernel)
  exact php_redundant_trace c4367 ((3,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false))] (by decide +kernel) (by decide +kernel)

def c4368 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),false),((3,0),true),((3,1),true),((3,3),false)}

def t4368 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4368 : Sem (PHP 5 4) (OrbitCatalog reps) t4368 c4368 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c4368 ((1,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c4369 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),false),((3,0),true),((3,1),true),((3,3),false)}

def t4369 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4369 : Sem (PHP 5 4) (OrbitCatalog reps) t4369 c4369 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4370 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),false),((3,0),true),((3,1),true),((3,3),false)}

def t4370 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4370 : Sem (PHP 5 4) (OrbitCatalog reps) t4370 c4370 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c4370 ((0,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((0,1),false),((2,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c4371 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,1),false),((3,0),true),((3,1),true),((3,3),false)}

def t4371 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4371 : Sem (PHP 5 4) (OrbitCatalog reps) t4371 c4371 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4372 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((3,0),true),((3,1),true),((3,3),false)}

def t4372 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4372 : Sem (PHP 5 4) (OrbitCatalog reps) t4372 c4372 := by
  apply sem_subhit (M := {((1,2),true),((2,1),false),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4373 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),false),((3,0),true),((3,1),true),((3,3),false)}

def t4373 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4373 : Sem (PHP 5 4) (OrbitCatalog reps) t4373 c4373 := by
  apply sem_subhit (M := {((1,2),true),((2,1),false),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4374 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((3,0),true),((3,1),true),((3,3),false)}

def t4374 : List (Fin 5 × Fin 4) := [(2,0),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4374 : Sem (PHP 5 4) (OrbitCatalog reps) t4374 c4374 := by
  apply sem_subhit (M := {((0,2),true),((2,1),false),((3,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4375 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((3,3),false)}

def t4375 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4375 : Sem (PHP 5 4) (OrbitCatalog reps) t4375 c4375 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0321 (by decide +kernel) (by decide +kernel) n4004)
  · exact (sem_grid_rename reps p5_01324 p4_1302 (by decide +kernel) (by decide +kernel) n4104)
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4095)

def c4376 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),false),((3,1),true),((3,3),false)}

def t4376 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4376 : Sem (PHP 5 4) (OrbitCatalog reps) t4376 c4376 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4376 ((2,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((3,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4377 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,0),false),((3,1),true),((3,3),false)}

def t4377 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4377 : Sem (PHP 5 4) (OrbitCatalog reps) t4377 c4377 := by
  apply sem_subhit (M := {((2,0),false),((3,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4378 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((3,2),true),((3,3),false)}

def t4378 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4378 : Sem (PHP 5 4) (OrbitCatalog reps) t4378 c4378 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0321 (by decide +kernel) (by decide +kernel) n4049)
  · exact (sem_grid_rename reps p5_01324 p4_1302 (by decide +kernel) (by decide +kernel) n4105)
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4096)

def c4379 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),false),((3,1),true),((3,2),true),((3,3),false)}

def t4379 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4379 : Sem (PHP 5 4) (OrbitCatalog reps) t4379 c4379 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4379 ((2,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((3,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4380 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,0),false),((3,1),true),((3,2),true),((3,3),false)}

def t4380 : List (Fin 5 × Fin 4) := [(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4380 : Sem (PHP 5 4) (OrbitCatalog reps) t4380 c4380 := by
  apply sem_subhit (M := {((2,0),false),((3,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4381 : Clause (Fin 5 × Fin 4) := {((3,2),false),((3,3),false)}

def t4381 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(4,0),(4,1),(4,2),(4,3)]

theorem n4381 : Sem (PHP 5 4) (OrbitCatalog reps) t4381 c4381 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3707)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4106)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4097)

def c4382 : Clause (Fin 5 × Fin 4) := ∅

def t4382 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4382 : Sem (PHP 5 4) (OrbitCatalog reps) t4382 c4382 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4107)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4116)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4111)

def c4383 : Clause (Fin 5 × Fin 4) := {((3,3),true)}

def t4383 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4383 : Sem (PHP 5 4) (OrbitCatalog reps) t4383 c4383 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4108)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4126)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4120)

#print axioms n4383

end RUPResearch.KernelCoverage

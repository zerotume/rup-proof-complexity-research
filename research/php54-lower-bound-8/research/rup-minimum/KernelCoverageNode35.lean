import KernelCoverageNode34

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c4384 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,3),true)}

def t4384 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4384 : Sem (PHP 5 4) (OrbitCatalog reps) t4384 c4384 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4117)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4127)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4121)

def c4385 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,3),true)}

def t4385 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4385 : Sem (PHP 5 4) (OrbitCatalog reps) t4385 c4385 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n4118)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n4128)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n4122)

def c4386 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true)}

def t4386 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4386 : Sem (PHP 5 4) (OrbitCatalog reps) t4386 c4386 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4109)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4132)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4129)

def c4387 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),true),((3,3),true)}

def t4387 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4387 : Sem (PHP 5 4) (OrbitCatalog reps) t4387 c4387 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4119)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4133)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4130)

def c4388 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true)}

def t4388 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4388 : Sem (PHP 5 4) (OrbitCatalog reps) t4388 c4388 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4110)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4135)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4134)

def c4389 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,3),true)}

def t4389 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4389 : Sem (PHP 5 4) (OrbitCatalog reps) t4389 c4389 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4136)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4166)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4151)

def c4390 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,0),true),((3,3),true)}

def t4390 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4390 : Sem (PHP 5 4) (OrbitCatalog reps) t4390 c4390 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4139)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4167)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4154)

def c4391 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,0),true),((3,3),true)}

def t4391 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4391 : Sem (PHP 5 4) (OrbitCatalog reps) t4391 c4391 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4141)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4168)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4156)

def c4392 : Clause (Fin 5 × Fin 4) := {((1,1),false),((3,0),true),((3,3),true)}

def t4392 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4392 : Sem (PHP 5 4) (OrbitCatalog reps) t4392 c4392 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4144)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4169)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4159)

def c4393 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((3,0),true),((3,3),true)}

def t4393 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4393 : Sem (PHP 5 4) (OrbitCatalog reps) t4393 c4393 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4145)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4170)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4160)

def c4394 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((3,0),true),((3,3),true)}

def t4394 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4394 : Sem (PHP 5 4) (OrbitCatalog reps) t4394 c4394 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4148)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4171)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4163)

def c4395 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((3,0),true),((3,3),true)}

def t4395 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4395 : Sem (PHP 5 4) (OrbitCatalog reps) t4395 c4395 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4150)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4172)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4165)

def c4396 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,3),true)}

def t4396 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4396 : Sem (PHP 5 4) (OrbitCatalog reps) t4396 c4396 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n4137)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4180)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4175)

def c4397 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4397 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4397 : Sem (PHP 5 4) (OrbitCatalog reps) t4397 c4397 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4173)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4181)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4176)

def c4398 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,3),true),((3,0),true),((3,3),true)}

def t4398 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4398 : Sem (PHP 5 4) (OrbitCatalog reps) t4398 c4398 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3120 (by decide +kernel) (by decide +kernel) n4140)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4182)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4177)

def c4399 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t4399 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4399 : Sem (PHP 5 4) (OrbitCatalog reps) t4399 c4399 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3120 (by decide +kernel) (by decide +kernel) n4149)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4183)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4179)

def c4400 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),true),((3,3),true)}

def t4400 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4400 : Sem (PHP 5 4) (OrbitCatalog reps) t4400 c4400 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3120 (by decide +kernel) (by decide +kernel) n4138)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4185)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4184)

def c4401 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4401 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4401 : Sem (PHP 5 4) (OrbitCatalog reps) t4401 c4401 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4186)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4194)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4190)

def c4402 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4402 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4402 : Sem (PHP 5 4) (OrbitCatalog reps) t4402 c4402 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4188)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4195)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4192)

def c4403 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4403 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4403 : Sem (PHP 5 4) (OrbitCatalog reps) t4403 c4403 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3120 (by decide +kernel) (by decide +kernel) n4187)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4197)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4196)

def c4404 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t4404 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4404 : Sem (PHP 5 4) (OrbitCatalog reps) t4404 c4404 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4198)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4200)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4199)

def c4405 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4405 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4405 : Sem (PHP 5 4) (OrbitCatalog reps) t4405 c4405 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3120 (by decide +kernel) (by decide +kernel) n4142)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4217)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4212)

def c4406 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4406 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4406 : Sem (PHP 5 4) (OrbitCatalog reps) t4406 c4406 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_21304 p4_3120 (by decide +kernel) (by decide +kernel) n4174)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4218)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4213)

def c4407 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4407 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4407 : Sem (PHP 5 4) (OrbitCatalog reps) t4407 c4407 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4210)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4219)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4214)

def c4408 : Clause (Fin 5 × Fin 4) := {((0,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4408 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4408 : Sem (PHP 5 4) (OrbitCatalog reps) t4408 c4408 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n4146)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4220)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4215)

def c4409 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4409 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4409 : Sem (PHP 5 4) (OrbitCatalog reps) t4409 c4409 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4211)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4221)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4216)

def c4410 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4410 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4410 : Sem (PHP 5 4) (OrbitCatalog reps) t4410 c4410 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_3120 (by decide +kernel) (by decide +kernel) n4143)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4223)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n4222)

def c4411 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t4411 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4411 : Sem (PHP 5 4) (OrbitCatalog reps) t4411 c4411 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n4189)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4225)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4224)

def c4412 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),true),((3,1),true),((3,3),true)}

def t4412 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4412 : Sem (PHP 5 4) (OrbitCatalog reps) t4412 c4412 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4226)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4228)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4227)

def c4413 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,3),true)}

def t4413 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4413 : Sem (PHP 5 4) (OrbitCatalog reps) t4413 c4413 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4229)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4235)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4232)

def c4414 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4414 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4414 : Sem (PHP 5 4) (OrbitCatalog reps) t4414 c4414 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n4230)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4239)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4237)

def c4415 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4415 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4415 : Sem (PHP 5 4) (OrbitCatalog reps) t4415 c4415 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4236)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4240)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4238)

def c4416 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4416 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4416 : Sem (PHP 5 4) (OrbitCatalog reps) t4416 c4416 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3021 (by decide +kernel) (by decide +kernel) n4231)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4242)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4241)

def c4417 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t4417 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4417 : Sem (PHP 5 4) (OrbitCatalog reps) t4417 c4417 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4243)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4245)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4244)

def c4418 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true)}

def t4418 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4418 : Sem (PHP 5 4) (OrbitCatalog reps) t4418 c4418 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3120 (by decide +kernel) (by decide +kernel) n4147)
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n4260)
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n4259)

def c4419 : Clause (Fin 5 × Fin 4) := {((3,3),true)}

def t4419 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4419 : Sem (PHP 5 4) (OrbitCatalog reps) t4419 c4419 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4111)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4313)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4261)

def c4420 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true)}

def t4420 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4420 : Sem (PHP 5 4) (OrbitCatalog reps) t4420 c4420 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4112)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4314)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4262)

def c4421 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,3),true)}

def t4421 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4421 : Sem (PHP 5 4) (OrbitCatalog reps) t4421 c4421 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4121)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4315)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4265)

def c4422 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,3),true)}

def t4422 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4422 : Sem (PHP 5 4) (OrbitCatalog reps) t4422 c4422 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4122)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n4316)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n4266)

def c4423 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true)}

def t4423 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4423 : Sem (PHP 5 4) (OrbitCatalog reps) t4423 c4423 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4113)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4317)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4263)

def c4424 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,3),true)}

def t4424 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4424 : Sem (PHP 5 4) (OrbitCatalog reps) t4424 c4424 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4123)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4318)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4267)

def c4425 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,3),true)}

def t4425 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4425 : Sem (PHP 5 4) (OrbitCatalog reps) t4425 c4425 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4114)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4319)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4264)

def c4426 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,3),true)}

def t4426 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4426 : Sem (PHP 5 4) (OrbitCatalog reps) t4426 c4426 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4151)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4320)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4268)

def c4427 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,3),true),((3,3),true)}

def t4427 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4427 : Sem (PHP 5 4) (OrbitCatalog reps) t4427 c4427 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4154)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4321)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4269)

def c4428 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,3),true),((3,3),true)}

def t4428 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4428 : Sem (PHP 5 4) (OrbitCatalog reps) t4428 c4428 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4156)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4322)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4270)

def c4429 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,3),true),((3,3),true)}

def t4429 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4429 : Sem (PHP 5 4) (OrbitCatalog reps) t4429 c4429 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4430 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,3),true),((3,3),true)}

def t4430 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4430 : Sem (PHP 5 4) (OrbitCatalog reps) t4430 c4430 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4160)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4323)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4271)

def c4431 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,3),true)}

def t4431 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4431 : Sem (PHP 5 4) (OrbitCatalog reps) t4431 c4431 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4163)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4324)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4272)

def c4432 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,3),true)}

def t4432 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4432 : Sem (PHP 5 4) (OrbitCatalog reps) t4432 c4432 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4165)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4325)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4273)

def c4433 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,3),true)}

def t4433 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4433 : Sem (PHP 5 4) (OrbitCatalog reps) t4433 c4433 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4152)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4326)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4274)

def c4434 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,3),true),((3,3),true)}

def t4434 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4434 : Sem (PHP 5 4) (OrbitCatalog reps) t4434 c4434 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_3120 (by decide +kernel) (by decide +kernel) n4176)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4329)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4282)

def c4435 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,0),true),((2,3),true),((3,3),true)}

def t4435 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4435 : Sem (PHP 5 4) (OrbitCatalog reps) t4435 c4435 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10324 p4_3120 (by decide +kernel) (by decide +kernel) n4155)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4327)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4275)

def c4436 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,3),true)}

def t4436 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4436 : Sem (PHP 5 4) (OrbitCatalog reps) t4436 c4436 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10324 p4_3120 (by decide +kernel) (by decide +kernel) n4164)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4328)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4276)

def c4437 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),true),((2,3),true),((3,3),true)}

def t4437 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4437 : Sem (PHP 5 4) (OrbitCatalog reps) t4437 c4437 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4153)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4330)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4277)

def c4438 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,3),true)}

def t4438 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4438 : Sem (PHP 5 4) (OrbitCatalog reps) t4438 c4438 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3120 (by decide +kernel) (by decide +kernel) n4190)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4338)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4286)

def c4439 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,3),true)}

def t4439 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4439 : Sem (PHP 5 4) (OrbitCatalog reps) t4439 c4439 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3120 (by decide +kernel) (by decide +kernel) n4192)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4339)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4287)

def c4440 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,3),true)}

def t4440 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4440 : Sem (PHP 5 4) (OrbitCatalog reps) t4440 c4440 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3120 (by decide +kernel) (by decide +kernel) n4191)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4340)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4288)

def c4441 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,3),true)}

def t4441 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4441 : Sem (PHP 5 4) (OrbitCatalog reps) t4441 c4441 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n4199)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4342)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4290)

def c4442 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),true)}

def t4442 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4442 : Sem (PHP 5 4) (OrbitCatalog reps) t4442 c4442 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3120 (by decide +kernel) (by decide +kernel) n4157)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4331)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4278)

def c4443 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),true)}

def t4443 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4443 : Sem (PHP 5 4) (OrbitCatalog reps) t4443 c4443 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3120 (by decide +kernel) (by decide +kernel) n4178)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4333)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4283)

def c4444 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),true)}

def t4444 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4444 : Sem (PHP 5 4) (OrbitCatalog reps) t4444 c4444 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3021 (by decide +kernel) (by decide +kernel) n4214)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4334)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4284)

def c4445 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),true)}

def t4445 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4445 : Sem (PHP 5 4) (OrbitCatalog reps) t4445 c4445 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13024 p4_3120 (by decide +kernel) (by decide +kernel) n4161)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4332)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4279)

def c4446 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),true)}

def t4446 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4446 : Sem (PHP 5 4) (OrbitCatalog reps) t4446 c4446 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3201 (by decide +kernel) (by decide +kernel) n4216)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4335)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4285)

def c4447 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),true)}

def t4447 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4447 : Sem (PHP 5 4) (OrbitCatalog reps) t4447 c4447 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3120 (by decide +kernel) (by decide +kernel) n4158)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4336)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4280)

def c4448 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,3),true)}

def t4448 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4448 : Sem (PHP 5 4) (OrbitCatalog reps) t4448 c4448 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3120 (by decide +kernel) (by decide +kernel) n4193)
  · exact (sem_grid_rename reps p5_12034 p4_2013 (by decide +kernel) (by decide +kernel) n4341)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4289)

def c4449 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),true),((2,1),true),((2,3),true),((3,3),true)}

def t4449 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4449 : Sem (PHP 5 4) (OrbitCatalog reps) t4449 c4449 := by
  apply sem_subhit (M := {((1,0),false),((2,1),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4450 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,3),true),((3,3),true)}

def t4450 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4450 : Sem (PHP 5 4) (OrbitCatalog reps) t4450 c4450 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n4232)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4343)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4291)

def c4451 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,1),true),((2,3),true),((3,3),true)}

def t4451 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4451 : Sem (PHP 5 4) (OrbitCatalog reps) t4451 c4451 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n4233)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4344)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4292)

def c4452 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true),((3,3),true)}

def t4452 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4452 : Sem (PHP 5 4) (OrbitCatalog reps) t4452 c4452 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_3021 (by decide +kernel) (by decide +kernel) n4238)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4345)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4294)

def c4453 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true),((3,3),true)}

def t4453 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4453 : Sem (PHP 5 4) (OrbitCatalog reps) t4453 c4453 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n4234)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4346)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4293)

def c4454 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true),((3,3),true)}

def t4454 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4454 : Sem (PHP 5 4) (OrbitCatalog reps) t4454 c4454 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04312, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4455 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,1),true),((1,3),true),((2,2),true),((2,3),true),((3,3),true)}

def t4455 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4455 : Sem (PHP 5 4) (OrbitCatalog reps) t4455 c4455 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3120 (by decide +kernel) (by decide +kernel) n4162)
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n4337)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4281)

def c4456 : Clause (Fin 5 × Fin 4) := {((3,3),false)}

def t4456 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4456 : Sem (PHP 5 4) (OrbitCatalog reps) t4456 c4456 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4115)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4349)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4255)

def c4457 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,3),false)}

def t4457 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4457 : Sem (PHP 5 4) (OrbitCatalog reps) t4457 c4457 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4124)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4350)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n4256)

def c4458 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,3),false)}

def t4458 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4458 : Sem (PHP 5 4) (OrbitCatalog reps) t4458 c4458 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n4131)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4352)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n4258)

def c4459 : Clause (Fin 5 × Fin 4) := {((1,0),false),((3,3),false)}

def t4459 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4459 : Sem (PHP 5 4) (OrbitCatalog reps) t4459 c4459 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4347)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4353)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4348)

def c4460 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,3),false)}

def t4460 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4460 : Sem (PHP 5 4) (OrbitCatalog reps) t4460 c4460 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4125)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n4351)
  · exact (sem_grid_rename reps p5_20314 p4_3012 (by decide +kernel) (by decide +kernel) n4257)

def c4461 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),false)}

def t4461 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4461 : Sem (PHP 5 4) (OrbitCatalog reps) t4461 c4461 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4461 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4462 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,3),false)}

def t4462 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4462 : Sem (PHP 5 4) (OrbitCatalog reps) t4462 c4462 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4462 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4463 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),true),((3,3),false)}

def t4463 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4463 : Sem (PHP 5 4) (OrbitCatalog reps) t4463 c4463 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4463 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4464 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,3),true),((3,3),false)}

def t4464 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4464 : Sem (PHP 5 4) (OrbitCatalog reps) t4464 c4464 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4464 ((2,3),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,0),false),((4,0),false)},((4,0),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4465 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,3),false)}

def t4465 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4465 : Sem (PHP 5 4) (OrbitCatalog reps) t4465 c4465 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4465 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4466 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,3),false)}

def t4466 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4466 : Sem (PHP 5 4) (OrbitCatalog reps) t4466 c4466 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4201)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4354)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4295)

def c4467 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,0),true),((3,3),false)}

def t4467 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4467 : Sem (PHP 5 4) (OrbitCatalog reps) t4467 c4467 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n4207)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4355)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4301)

def c4468 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,0),true),((3,3),false)}

def t4468 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4468 : Sem (PHP 5 4) (OrbitCatalog reps) t4468 c4468 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3120 (by decide +kernel) (by decide +kernel) n4209)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4356)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4303)

def c4469 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,0),true),((3,3),false)}

def t4469 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4469 : Sem (PHP 5 4) (OrbitCatalog reps) t4469 c4469 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4202)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4357)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4296)

def c4470 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,0),true),((3,3),false)}

def t4470 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4470 : Sem (PHP 5 4) (OrbitCatalog reps) t4470 c4470 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3120 (by decide +kernel) (by decide +kernel) n4208)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4358)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n4302)

def c4471 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,0),true),((3,3),false)}

def t4471 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4471 : Sem (PHP 5 4) (OrbitCatalog reps) t4471 c4471 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4203)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4359)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4297)

def c4472 : Clause (Fin 5 × Fin 4) := {((1,1),false),((3,0),true),((3,3),false)}

def t4472 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4472 : Sem (PHP 5 4) (OrbitCatalog reps) t4472 c4472 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4204)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4360)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4298)

def c4473 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((3,0),true),((3,3),false)}

def t4473 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4473 : Sem (PHP 5 4) (OrbitCatalog reps) t4473 c4473 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n4254)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4361)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4304)

def c4474 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((3,0),true),((3,3),false)}

def t4474 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4474 : Sem (PHP 5 4) (OrbitCatalog reps) t4474 c4474 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4205)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4362)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4299)

def c4475 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((3,0),true),((3,3),false)}

def t4475 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4475 : Sem (PHP 5 4) (OrbitCatalog reps) t4475 c4475 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4206)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4363)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4300)

def c4476 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,3),false)}

def t4476 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4476 : Sem (PHP 5 4) (OrbitCatalog reps) t4476 c4476 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4476 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4477 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,0),true),((3,3),false)}

def t4477 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4477 : Sem (PHP 5 4) (OrbitCatalog reps) t4477 c4477 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4477 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4478 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),true),((3,0),true),((3,3),false)}

def t4478 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4478 : Sem (PHP 5 4) (OrbitCatalog reps) t4478 c4478 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4478 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4479 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,0),true),((3,3),false)}

def t4479 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4479 : Sem (PHP 5 4) (OrbitCatalog reps) t4479 c4479 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4479 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4480 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,0),true),((3,3),false)}

def t4480 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4480 : Sem (PHP 5 4) (OrbitCatalog reps) t4480 c4480 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4480 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4481 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,0),true),((3,3),false)}

def t4481 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4481 : Sem (PHP 5 4) (OrbitCatalog reps) t4481 c4481 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4481 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4482 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,3),true),((3,0),true),((3,3),false)}

def t4482 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4482 : Sem (PHP 5 4) (OrbitCatalog reps) t4482 c4482 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4482 ((2,3),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4483 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,3),true),((3,0),true),((3,3),false)}

def t4483 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4483 : Sem (PHP 5 4) (OrbitCatalog reps) t4483 c4483 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4483 ((2,3),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4484 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),false)}

def t4484 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4484 : Sem (PHP 5 4) (OrbitCatalog reps) t4484 c4484 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4484 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4485 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),false)}

def t4485 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4485 : Sem (PHP 5 4) (OrbitCatalog reps) t4485 c4485 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4485 ((2,3),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4486 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,3),false)}

def t4486 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4486 : Sem (PHP 5 4) (OrbitCatalog reps) t4486 c4486 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4364)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4366)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4365)

def c4487 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),false),((3,3),false)}

def t4487 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4487 : Sem (PHP 5 4) (OrbitCatalog reps) t4487 c4487 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4487 ((2,3),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4488 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,3),false)}

def t4488 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4488 : Sem (PHP 5 4) (OrbitCatalog reps) t4488 c4488 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4246)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4367)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4305)

def c4489 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,0),true),((3,1),true),((3,3),false)}

def t4489 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4489 : Sem (PHP 5 4) (OrbitCatalog reps) t4489 c4489 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n4249)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4368)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4308)

def c4490 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,0),true),((3,1),true),((3,3),false)}

def t4490 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4490 : Sem (PHP 5 4) (OrbitCatalog reps) t4490 c4490 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3120 (by decide +kernel) (by decide +kernel) n4252)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4370)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4311)

def c4491 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,0),true),((3,1),true),((3,3),false)}

def t4491 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4491 : Sem (PHP 5 4) (OrbitCatalog reps) t4491 c4491 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3120 (by decide +kernel) (by decide +kernel) n4250)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n4369)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n4309)

def c4492 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,3),false)}

def t4492 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4492 : Sem (PHP 5 4) (OrbitCatalog reps) t4492 c4492 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n4253)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4371)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4312)

def c4493 : Clause (Fin 5 × Fin 4) := {((1,2),true),((3,0),true),((3,1),true),((3,3),false)}

def t4493 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4493 : Sem (PHP 5 4) (OrbitCatalog reps) t4493 c4493 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4247)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4372)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4306)

def c4494 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((3,0),true),((3,1),true),((3,3),false)}

def t4494 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4494 : Sem (PHP 5 4) (OrbitCatalog reps) t4494 c4494 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3120 (by decide +kernel) (by decide +kernel) n4251)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4373)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n4310)

def c4495 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((3,0),true),((3,1),true),((3,3),false)}

def t4495 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4495 : Sem (PHP 5 4) (OrbitCatalog reps) t4495 c4495 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4248)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4374)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4307)

def c4496 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,1),true),((3,3),false)}

def t4496 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4496 : Sem (PHP 5 4) (OrbitCatalog reps) t4496 c4496 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4496 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4497 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),false)}

def t4497 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4497 : Sem (PHP 5 4) (OrbitCatalog reps) t4497 c4497 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4497 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4498 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),false)}

def t4498 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4498 : Sem (PHP 5 4) (OrbitCatalog reps) t4498 c4498 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4498 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4499 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,0),true),((3,1),true),((3,3),false)}

def t4499 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4499 : Sem (PHP 5 4) (OrbitCatalog reps) t4499 c4499 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4499 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4500 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,3),true),((3,0),true),((3,1),true),((3,3),false)}

def t4500 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4500 : Sem (PHP 5 4) (OrbitCatalog reps) t4500 c4500 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4500 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4501 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,0),true),((3,1),true),((3,3),false)}

def t4501 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4501 : Sem (PHP 5 4) (OrbitCatalog reps) t4501 c4501 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4501 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4502 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,3),true),((3,0),true),((3,1),true),((3,3),false)}

def t4502 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4502 : Sem (PHP 5 4) (OrbitCatalog reps) t4502 c4502 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4502 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4503 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,0),true),((3,1),true),((3,3),false)}

def t4503 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4503 : Sem (PHP 5 4) (OrbitCatalog reps) t4503 c4503 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4503 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4504 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((3,3),false)}

def t4504 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4504 : Sem (PHP 5 4) (OrbitCatalog reps) t4504 c4504 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4375)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4377)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4376)

def c4505 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),false),((3,1),true),((3,3),false)}

def t4505 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4505 : Sem (PHP 5 4) (OrbitCatalog reps) t4505 c4505 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4505 ((2,3),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4506 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((3,2),true),((3,3),false)}

def t4506 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4506 : Sem (PHP 5 4) (OrbitCatalog reps) t4506 c4506 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4378)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4380)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4379)

def c4507 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),false),((3,1),true),((3,2),true),((3,3),false)}

def t4507 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4507 : Sem (PHP 5 4) (OrbitCatalog reps) t4507 c4507 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4507 ((2,3),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((3,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4508 : Clause (Fin 5 × Fin 4) := {((3,3),false)}

def t4508 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4508 : Sem (PHP 5 4) (OrbitCatalog reps) t4508 c4508 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4116)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4381)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4313)

def c4509 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),false)}

def t4509 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4509 : Sem (PHP 5 4) (OrbitCatalog reps) t4509 c4509 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4509 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4510 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,3),false)}

def t4510 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4510 : Sem (PHP 5 4) (OrbitCatalog reps) t4510 c4510 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4510 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4511 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,3),false)}

def t4511 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)]

theorem n4511 : Sem (PHP 5 4) (OrbitCatalog reps) t4511 c4511 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4511 ((2,3),true) [({((3,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((3,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((1,3),false)),({((2,3),false),((3,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

#print axioms n4511

end RUPResearch.KernelCoverage

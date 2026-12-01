import KernelCoverageNode39

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c5024 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((1,3),true),((2,2),false),((2,3),true)}

def t5024 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5024 : Sem (PHP 5 4) (OrbitCatalog reps) t5024 c5024 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c5024 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c5025 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,2),true),((1,3),true),((2,2),false),((2,3),true)}

def t5025 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5025 : Sem (PHP 5 4) (OrbitCatalog reps) t5025 c5025 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c5025 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c5026 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,2),true),((1,3),true),((2,2),false),((2,3),true)}

def t5026 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5026 : Sem (PHP 5 4) (OrbitCatalog reps) t5026 c5026 := by
  apply sem_subhit (M := {((0,0),true),((0,3),true),((1,3),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_1203, by decide +kernel⟩
  · decide +kernel

def c5027 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,2),false),((2,3),true)}

def t5027 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5027 : Sem (PHP 5 4) (OrbitCatalog reps) t5027 c5027 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c5027 ((0,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c5028 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((1,3),true),((2,2),false),((2,3),true)}

def t5028 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5028 : Sem (PHP 5 4) (OrbitCatalog reps) t5028 c5028 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c5028 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c5029 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,2),true),((1,3),true),((2,2),false),((2,3),true)}

def t5029 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5029 : Sem (PHP 5 4) (OrbitCatalog reps) t5029 c5029 := by
  apply sem_subhit (M := {((0,3),true),((1,0),true),((1,3),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_1203, by decide +kernel⟩
  · decide +kernel

def c5030 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),false)}

def t5030 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5030 : Sem (PHP 5 4) (OrbitCatalog reps) t5030 c5030 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4775)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4926)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4843)

def c5031 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,3),false)}

def t5031 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5031 : Sem (PHP 5 4) (OrbitCatalog reps) t5031 c5031 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c5031 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,3),false),((2,3),false)},((0,3),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c5032 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),false)}

def t5032 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5032 : Sem (PHP 5 4) (OrbitCatalog reps) t5032 c5032 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4776)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4927)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4887)

def c5033 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,3),false)}

def t5033 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5033 : Sem (PHP 5 4) (OrbitCatalog reps) t5033 c5033 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c5033 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,3),false),((2,3),false)},((0,3),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c5034 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,2),false),((2,3),false)}

def t5034 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5034 : Sem (PHP 5 4) (OrbitCatalog reps) t5034 c5034 := by
  apply sem_subhit (M := {((0,2),false),((1,2),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_2013, by decide +kernel⟩
  · decide +kernel

def c5035 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),true),((2,3),false)}

def t5035 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5035 : Sem (PHP 5 4) (OrbitCatalog reps) t5035 c5035 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c5035 ((2,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((2,3),false),((4,3),false)},((4,3),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c5036 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((2,0),true),((2,3),false)}

def t5036 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5036 : Sem (PHP 5 4) (OrbitCatalog reps) t5036 c5036 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c5036 ((0,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((2,3),false),((4,3),false)},((4,3),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c5037 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((2,0),true),((2,3),false)}

def t5037 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5037 : Sem (PHP 5 4) (OrbitCatalog reps) t5037 c5037 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((2,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34021, p4_2031, by decide +kernel⟩
  · decide +kernel

def c5038 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),false),((2,0),true),((2,3),false)}

def t5038 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5038 : Sem (PHP 5 4) (OrbitCatalog reps) t5038 c5038 := by
  apply sem_subhit (M := {((0,1),false),((1,0),false),((2,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_34201, p4_2013, by decide +kernel⟩
  · decide +kernel

def c5039 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),false),((2,0),true),((2,3),false)}

def t5039 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5039 : Sem (PHP 5 4) (OrbitCatalog reps) t5039 c5039 := by
  apply sem_subhit (M := {((0,1),false),((1,0),false),((2,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_34201, p4_2013, by decide +kernel⟩
  · decide +kernel

def c5040 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,0),false),((2,0),true),((2,3),false)}

def t5040 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5040 : Sem (PHP 5 4) (OrbitCatalog reps) t5040 c5040 := by
  apply sem_subhit (M := {((0,1),false),((1,0),false),((2,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_34201, p4_2013, by decide +kernel⟩
  · decide +kernel

def c5041 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),false)}

def t5041 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5041 : Sem (PHP 5 4) (OrbitCatalog reps) t5041 c5041 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4777)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4928)
  · exact (sem_grid_rename reps p5_02134 p4_1302 (by decide +kernel) (by decide +kernel) n4844)

def c5042 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),false),((2,3),false)}

def t5042 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5042 : Sem (PHP 5 4) (OrbitCatalog reps) t5042 c5042 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c5042 ((1,0),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((1,0),false),((2,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c5043 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),false),((2,3),false)}

def t5043 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5043 : Sem (PHP 5 4) (OrbitCatalog reps) t5043 c5043 := by
  apply sem_subhit (M := {((1,0),false),((2,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5044 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,1),true),((2,3),false)}

def t5044 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5044 : Sem (PHP 5 4) (OrbitCatalog reps) t5044 c5044 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c5044 ((2,1),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,1),false),((3,1),false)},((3,1),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((0,3),false),((2,3),false)},((0,3),false)),({((1,1),false),((2,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c5045 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,0),true),((2,1),true),((2,3),false)}

def t5045 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5045 : Sem (PHP 5 4) (OrbitCatalog reps) t5045 c5045 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c5045 ((0,1),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,1),false),((3,1),false)},((3,1),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((0,3),false),((2,3),false)},((0,3),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c5046 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),false),((2,0),true),((2,1),true),((2,3),false)}

def t5046 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5046 : Sem (PHP 5 4) (OrbitCatalog reps) t5046 c5046 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34021, p4_2130, by decide +kernel⟩
  · decide +kernel

def c5047 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((2,0),true),((2,1),true),((2,3),false)}

def t5047 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5047 : Sem (PHP 5 4) (OrbitCatalog reps) t5047 c5047 := by
  apply sem_subhit (M := {((0,2),true),((1,1),false),((2,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34021, p4_0132, by decide +kernel⟩
  · decide +kernel

def c5048 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,3),false)}

def t5048 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5048 : Sem (PHP 5 4) (OrbitCatalog reps) t5048 c5048 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0321 (by decide +kernel) (by decide +kernel) n4886)
  · exact (sem_grid_rename reps p5_02134 p4_1302 (by decide +kernel) (by decide +kernel) n4929)
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4921)

def c5049 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),false),((2,1),true),((2,3),false)}

def t5049 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5049 : Sem (PHP 5 4) (OrbitCatalog reps) t5049 c5049 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c5049 ((1,0),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((1,0),false),((2,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c5050 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),false),((2,1),true),((2,3),false)}

def t5050 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5050 : Sem (PHP 5 4) (OrbitCatalog reps) t5050 c5050 := by
  apply sem_subhit (M := {((1,0),false),((2,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5051 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,2),true),((2,3),false)}

def t5051 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5051 : Sem (PHP 5 4) (OrbitCatalog reps) t5051 c5051 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0321 (by decide +kernel) (by decide +kernel) n4903)
  · exact (sem_grid_rename reps p5_02134 p4_1302 (by decide +kernel) (by decide +kernel) n4930)
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4922)

def c5052 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),false),((2,1),true),((2,2),true),((2,3),false)}

def t5052 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5052 : Sem (PHP 5 4) (OrbitCatalog reps) t5052 c5052 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c5052 ((1,0),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((1,0),false),((2,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c5053 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),false),((2,1),true),((2,2),true),((2,3),false)}

def t5053 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5053 : Sem (PHP 5 4) (OrbitCatalog reps) t5053 c5053 := by
  apply sem_subhit (M := {((1,0),false),((2,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5054 : Clause (Fin 5 × Fin 4) := {((2,2),false),((2,3),false)}

def t5054 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5054 : Sem (PHP 5 4) (OrbitCatalog reps) t5054 c5054 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4778)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4931)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4923)

def c5055 : Clause (Fin 5 × Fin 4) := ∅

def t5055 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5055 : Sem (PHP 5 4) (OrbitCatalog reps) t5055 c5055 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4932)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4939)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4935)

def c5056 : Clause (Fin 5 × Fin 4) := {((2,3),true)}

def t5056 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5056 : Sem (PHP 5 4) (OrbitCatalog reps) t5056 c5056 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4933)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4944)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4941)

def c5057 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),true)}

def t5057 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5057 : Sem (PHP 5 4) (OrbitCatalog reps) t5057 c5057 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n4940)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4945)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4942)

def c5058 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true)}

def t5058 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5058 : Sem (PHP 5 4) (OrbitCatalog reps) t5058 c5058 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4934)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4947)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4946)

def c5059 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true)}

def t5059 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5059 : Sem (PHP 5 4) (OrbitCatalog reps) t5059 c5059 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4948)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4960)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4954)

def c5060 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,3),true)}

def t5060 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5060 : Sem (PHP 5 4) (OrbitCatalog reps) t5060 c5060 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4950)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4961)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4956)

def c5061 : Clause (Fin 5 × Fin 4) := {((0,1),false),((2,0),true),((2,3),true)}

def t5061 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5061 : Sem (PHP 5 4) (OrbitCatalog reps) t5061 c5061 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4952)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4962)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4958)

def c5062 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((2,0),true),((2,3),true)}

def t5062 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5062 : Sem (PHP 5 4) (OrbitCatalog reps) t5062 c5062 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4953)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4963)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4959)

def c5063 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true)}

def t5063 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5063 : Sem (PHP 5 4) (OrbitCatalog reps) t5063 c5063 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3120 (by decide +kernel) (by decide +kernel) n4949)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4965)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4964)

def c5064 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t5064 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5064 : Sem (PHP 5 4) (OrbitCatalog reps) t5064 c5064 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4966)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4968)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4967)

def c5065 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,1),true),((2,3),true)}

def t5065 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5065 : Sem (PHP 5 4) (OrbitCatalog reps) t5065 c5065 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3120 (by decide +kernel) (by decide +kernel) n4951)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n4975)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n4974)

def c5066 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),true),((2,1),true),((2,3),true)}

def t5066 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5066 : Sem (PHP 5 4) (OrbitCatalog reps) t5066 c5066 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4976)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4978)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4977)

def c5067 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,3),true)}

def t5067 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5067 : Sem (PHP 5 4) (OrbitCatalog reps) t5067 c5067 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4979)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4983)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4981)

def c5068 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,1),true),((2,3),true)}

def t5068 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5068 : Sem (PHP 5 4) (OrbitCatalog reps) t5068 c5068 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3021 (by decide +kernel) (by decide +kernel) n4980)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4985)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4984)

def c5069 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)}

def t5069 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5069 : Sem (PHP 5 4) (OrbitCatalog reps) t5069 c5069 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4986)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4988)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4987)

def c5070 : Clause (Fin 5 × Fin 4) := {((2,3),true)}

def t5070 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5070 : Sem (PHP 5 4) (OrbitCatalog reps) t5070 c5070 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4935)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5018)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4996)

def c5071 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true)}

def t5071 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5071 : Sem (PHP 5 4) (OrbitCatalog reps) t5071 c5071 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4936)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5019)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4997)

def c5072 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true)}

def t5072 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5072 : Sem (PHP 5 4) (OrbitCatalog reps) t5072 c5072 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4942)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5020)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4999)

def c5073 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true)}

def t5073 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5073 : Sem (PHP 5 4) (OrbitCatalog reps) t5073 c5073 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4937)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5021)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4998)

def c5074 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,3),true)}

def t5074 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5074 : Sem (PHP 5 4) (OrbitCatalog reps) t5074 c5074 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n4954)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5022)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5000)

def c5075 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,3),true)}

def t5075 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5075 : Sem (PHP 5 4) (OrbitCatalog reps) t5075 c5075 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n4956)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5023)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5001)

def c5076 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,3),true),((2,3),true)}

def t5076 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5076 : Sem (PHP 5 4) (OrbitCatalog reps) t5076 c5076 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2103, by decide +kernel⟩
  · decide +kernel

def c5077 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,3),true)}

def t5077 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5077 : Sem (PHP 5 4) (OrbitCatalog reps) t5077 c5077 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n4959)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5024)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5002)

def c5078 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,3),true)}

def t5078 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5078 : Sem (PHP 5 4) (OrbitCatalog reps) t5078 c5078 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n4955)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5025)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5003)

def c5079 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,3),true)}

def t5079 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5079 : Sem (PHP 5 4) (OrbitCatalog reps) t5079 c5079 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3120 (by decide +kernel) (by decide +kernel) n4967)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5027)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5005)

def c5080 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,1),true),((1,3),true),((2,3),true)}

def t5080 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5080 : Sem (PHP 5 4) (OrbitCatalog reps) t5080 c5080 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3120 (by decide +kernel) (by decide +kernel) n4957)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n5026)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5004)

def c5081 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,3),true),((1,1),true),((1,3),true),((2,3),true)}

def t5081 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5081 : Sem (PHP 5 4) (OrbitCatalog reps) t5081 c5081 := by
  apply sem_subhit (M := {((0,0),false),((1,1),true),((1,3),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2013, by decide +kernel⟩
  · decide +kernel

def c5082 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,3),true),((2,3),true)}

def t5082 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5082 : Sem (PHP 5 4) (OrbitCatalog reps) t5082 c5082 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n4981)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5028)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5006)

def c5083 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,1),true),((1,3),true),((2,3),true)}

def t5083 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5083 : Sem (PHP 5 4) (OrbitCatalog reps) t5083 c5083 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n4982)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5029)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5007)

def c5084 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,1),true),((1,3),true),((2,3),true)}

def t5084 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5084 : Sem (PHP 5 4) (OrbitCatalog reps) t5084 c5084 := by
  apply sem_subhit (M := {((0,0),true),((0,3),true),((1,0),true),((1,1),true),((1,3),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34201, p4_2103, by decide +kernel⟩
  · decide +kernel

def c5085 : Clause (Fin 5 × Fin 4) := {((2,3),false)}

def t5085 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5085 : Sem (PHP 5 4) (OrbitCatalog reps) t5085 c5085 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4938)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5032)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4994)

def c5086 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),false)}

def t5086 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5086 : Sem (PHP 5 4) (OrbitCatalog reps) t5086 c5086 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4943)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5033)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4995)

def c5087 : Clause (Fin 5 × Fin 4) := {((0,0),false),((2,3),false)}

def t5087 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5087 : Sem (PHP 5 4) (OrbitCatalog reps) t5087 c5087 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n5030)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5034)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n5031)

def c5088 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),false)}

def t5088 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5088 : Sem (PHP 5 4) (OrbitCatalog reps) t5088 c5088 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5088 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5089 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),false)}

def t5089 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5089 : Sem (PHP 5 4) (OrbitCatalog reps) t5089 c5089 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5089 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5090 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,3),true),((2,3),false)}

def t5090 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5090 : Sem (PHP 5 4) (OrbitCatalog reps) t5090 c5090 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5090 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((0,0),false),((1,0),false)},((1,0),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5091 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),false)}

def t5091 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5091 : Sem (PHP 5 4) (OrbitCatalog reps) t5091 c5091 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4969)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5035)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5008)

def c5092 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,3),false)}

def t5092 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5092 : Sem (PHP 5 4) (OrbitCatalog reps) t5092 c5092 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3120 (by decide +kernel) (by decide +kernel) n4973)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5036)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5012)

def c5093 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,3),false)}

def t5093 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5093 : Sem (PHP 5 4) (OrbitCatalog reps) t5093 c5093 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4970)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5037)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5009)

def c5094 : Clause (Fin 5 × Fin 4) := {((0,1),false),((2,0),true),((2,3),false)}

def t5094 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5094 : Sem (PHP 5 4) (OrbitCatalog reps) t5094 c5094 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4971)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5038)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5010)

def c5095 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((2,0),true),((2,3),false)}

def t5095 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5095 : Sem (PHP 5 4) (OrbitCatalog reps) t5095 c5095 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3021 (by decide +kernel) (by decide +kernel) n4993)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5039)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5013)

def c5096 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((2,0),true),((2,3),false)}

def t5096 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5096 : Sem (PHP 5 4) (OrbitCatalog reps) t5096 c5096 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4972)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5040)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5011)

def c5097 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),false)}

def t5097 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5097 : Sem (PHP 5 4) (OrbitCatalog reps) t5097 c5097 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5097 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5098 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,3),false)}

def t5098 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5098 : Sem (PHP 5 4) (OrbitCatalog reps) t5098 c5098 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5098 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5099 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,0),true),((2,3),false)}

def t5099 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5099 : Sem (PHP 5 4) (OrbitCatalog reps) t5099 c5099 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5099 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5100 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,3),true),((2,0),true),((2,3),false)}

def t5100 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5100 : Sem (PHP 5 4) (OrbitCatalog reps) t5100 c5100 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5100 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5101 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,3),true),((2,0),true),((2,3),false)}

def t5101 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5101 : Sem (PHP 5 4) (OrbitCatalog reps) t5101 c5101 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5101 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5102 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,3),true),((2,0),true),((2,3),false)}

def t5102 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5102 : Sem (PHP 5 4) (OrbitCatalog reps) t5102 c5102 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5102 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5103 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),false)}

def t5103 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5103 : Sem (PHP 5 4) (OrbitCatalog reps) t5103 c5103 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5041)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5043)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5042)

def c5104 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),false),((2,3),false)}

def t5104 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5104 : Sem (PHP 5 4) (OrbitCatalog reps) t5104 c5104 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5104 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5105 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,3),false)}

def t5105 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5105 : Sem (PHP 5 4) (OrbitCatalog reps) t5105 c5105 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4989)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5044)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5014)

def c5106 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,1),true),((2,3),false)}

def t5106 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5106 : Sem (PHP 5 4) (OrbitCatalog reps) t5106 c5106 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3120 (by decide +kernel) (by decide +kernel) n4991)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5045)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5016)

def c5107 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,1),true),((2,3),false)}

def t5107 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5107 : Sem (PHP 5 4) (OrbitCatalog reps) t5107 c5107 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3120 (by decide +kernel) (by decide +kernel) n4992)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5046)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5017)

def c5108 : Clause (Fin 5 × Fin 4) := {((0,2),true),((2,0),true),((2,1),true),((2,3),false)}

def t5108 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5108 : Sem (PHP 5 4) (OrbitCatalog reps) t5108 c5108 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4990)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5047)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5015)

def c5109 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,1),true),((2,3),false)}

def t5109 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5109 : Sem (PHP 5 4) (OrbitCatalog reps) t5109 c5109 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5109 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5110 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),false)}

def t5110 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5110 : Sem (PHP 5 4) (OrbitCatalog reps) t5110 c5110 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5110 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5111 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,3),true),((2,0),true),((2,1),true),((2,3),false)}

def t5111 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5111 : Sem (PHP 5 4) (OrbitCatalog reps) t5111 c5111 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5111 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5112 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,0),true),((2,1),true),((2,3),false)}

def t5112 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5112 : Sem (PHP 5 4) (OrbitCatalog reps) t5112 c5112 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5112 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5113 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,3),false)}

def t5113 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5113 : Sem (PHP 5 4) (OrbitCatalog reps) t5113 c5113 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5048)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5050)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5049)

def c5114 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),false),((2,1),true),((2,3),false)}

def t5114 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5114 : Sem (PHP 5 4) (OrbitCatalog reps) t5114 c5114 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5114 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5115 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,2),true),((2,3),false)}

def t5115 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5115 : Sem (PHP 5 4) (OrbitCatalog reps) t5115 c5115 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5051)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5053)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5052)

def c5116 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),false),((2,1),true),((2,2),true),((2,3),false)}

def t5116 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5116 : Sem (PHP 5 4) (OrbitCatalog reps) t5116 c5116 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5116 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5117 : Clause (Fin 5 × Fin 4) := {((2,3),false)}

def t5117 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5117 : Sem (PHP 5 4) (OrbitCatalog reps) t5117 c5117 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4939)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5054)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5018)

def c5118 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),false)}

def t5118 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5118 : Sem (PHP 5 4) (OrbitCatalog reps) t5118 c5118 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5118 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5119 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),false)}

def t5119 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5119 : Sem (PHP 5 4) (OrbitCatalog reps) t5119 c5119 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5119 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5120 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),false)}

def t5120 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5120 : Sem (PHP 5 4) (OrbitCatalog reps) t5120 c5120 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5120 ((0,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((2,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5121 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,3),false)}

def t5121 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5121 : Sem (PHP 5 4) (OrbitCatalog reps) t5121 c5121 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5121 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5122 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,3),false)}

def t5122 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5122 : Sem (PHP 5 4) (OrbitCatalog reps) t5122 c5122 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5122 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5123 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,3),true),((2,3),false)}

def t5123 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5123 : Sem (PHP 5 4) (OrbitCatalog reps) t5123 c5123 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((2,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34120, p4_2130, by decide +kernel⟩
  · decide +kernel

def c5124 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,3),false)}

def t5124 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5124 : Sem (PHP 5 4) (OrbitCatalog reps) t5124 c5124 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c5124 ((1,0),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,0),true)),({((0,0),false),((2,0),false)},((2,0),false)),({((0,0),false),((1,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c5125 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,3),false)}

def t5125 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5125 : Sem (PHP 5 4) (OrbitCatalog reps) t5125 c5125 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5125 ((0,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((2,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5126 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,3),false)}

def t5126 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5126 : Sem (PHP 5 4) (OrbitCatalog reps) t5126 c5126 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5126 ((0,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((2,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5127 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,1),true),((1,3),true),((2,3),false)}

def t5127 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5127 : Sem (PHP 5 4) (OrbitCatalog reps) t5127 c5127 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5127 ((0,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((2,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5128 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,3),true),((1,1),true),((1,3),true),((2,3),false)}

def t5128 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5128 : Sem (PHP 5 4) (OrbitCatalog reps) t5128 c5128 := by
  apply sem_subhit (M := {((0,0),false),((1,1),true),((2,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34120, p4_2031, by decide +kernel⟩
  · decide +kernel

def c5129 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,3),true),((2,3),false)}

def t5129 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5129 : Sem (PHP 5 4) (OrbitCatalog reps) t5129 c5129 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5129 ((1,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5130 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,1),true),((1,3),true),((2,3),false)}

def t5130 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5130 : Sem (PHP 5 4) (OrbitCatalog reps) t5130 c5130 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c5130 ((0,3),true) [({((2,3),false),((4,3),false)},((4,3),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,2),true)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,3),false),((2,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c5131 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,1),true),((1,3),true),((2,3),false)}

def t5131 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5131 : Sem (PHP 5 4) (OrbitCatalog reps) t5131 c5131 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_2310, by decide +kernel⟩
  · decide +kernel

def c5132 : Clause (Fin 5 × Fin 4) := {((1,3),false),((2,3),false)}

def t5132 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5132 : Sem (PHP 5 4) (OrbitCatalog reps) t5132 c5132 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5133 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),false),((2,3),false)}

def t5133 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5133 : Sem (PHP 5 4) (OrbitCatalog reps) t5133 c5133 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5134 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,3),false),((2,3),false)}

def t5134 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5134 : Sem (PHP 5 4) (OrbitCatalog reps) t5134 c5134 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5135 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),false),((2,3),false)}

def t5135 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5135 : Sem (PHP 5 4) (OrbitCatalog reps) t5135 c5135 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5136 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),false),((2,3),false)}

def t5136 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5136 : Sem (PHP 5 4) (OrbitCatalog reps) t5136 c5136 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5137 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),false),((2,3),false)}

def t5137 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5137 : Sem (PHP 5 4) (OrbitCatalog reps) t5137 c5137 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5138 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,3),false),((2,3),false)}

def t5138 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5138 : Sem (PHP 5 4) (OrbitCatalog reps) t5138 c5138 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5139 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,3),false),((2,3),false)}

def t5139 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5139 : Sem (PHP 5 4) (OrbitCatalog reps) t5139 c5139 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5140 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,0),true),((1,3),false),((2,3),false)}

def t5140 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5140 : Sem (PHP 5 4) (OrbitCatalog reps) t5140 c5140 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5141 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),false),((2,3),false)}

def t5141 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5141 : Sem (PHP 5 4) (OrbitCatalog reps) t5141 c5141 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5142 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,3),false),((2,3),false)}

def t5142 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5142 : Sem (PHP 5 4) (OrbitCatalog reps) t5142 c5142 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5143 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,3),false),((2,3),false)}

def t5143 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5143 : Sem (PHP 5 4) (OrbitCatalog reps) t5143 c5143 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5144 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,3),false),((2,3),false)}

def t5144 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5144 : Sem (PHP 5 4) (OrbitCatalog reps) t5144 c5144 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5145 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),true),((1,3),false),((2,3),false)}

def t5145 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5145 : Sem (PHP 5 4) (OrbitCatalog reps) t5145 c5145 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5146 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,3),false),((2,3),false)}

def t5146 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5146 : Sem (PHP 5 4) (OrbitCatalog reps) t5146 c5146 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5147 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,2),true),((1,3),false),((2,3),false)}

def t5147 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5147 : Sem (PHP 5 4) (OrbitCatalog reps) t5147 c5147 := by
  apply sem_subhit (M := {((1,3),false),((2,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5148 : Clause (Fin 5 × Fin 4) := ∅

def t5148 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5148 : Sem (PHP 5 4) (OrbitCatalog reps) t5148 c5148 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5055)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5117)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5070)

def c5149 : Clause (Fin 5 × Fin 4) := {((1,0),true)}

def t5149 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5149 : Sem (PHP 5 4) (OrbitCatalog reps) t5149 c5149 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5056)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5118)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5071)

def c5150 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true)}

def t5150 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5150 : Sem (PHP 5 4) (OrbitCatalog reps) t5150 c5150 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n5058)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5120)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5073)

def c5151 : Clause (Fin 5 × Fin 4) := {((1,0),false)}

def t5151 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5151 : Sem (PHP 5 4) (OrbitCatalog reps) t5151 c5151 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5085)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5132)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5088)

#print axioms n5151

end RUPResearch.KernelCoverage

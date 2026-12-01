import KernelCoverageNode16

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c2080 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2080 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2080 : Sem (PHP 5 4) (OrbitCatalog reps) t2080 c2080 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c2080 ((0,0),true) [({((3,1),false),((4,1),false)},((3,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((0,0),false),((3,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c2081 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2081 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2081 : Sem (PHP 5 4) (OrbitCatalog reps) t2081 c2081 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2082 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2082 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2082 : Sem (PHP 5 4) (OrbitCatalog reps) t2082 c2082 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2083 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2083 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2083 : Sem (PHP 5 4) (OrbitCatalog reps) t2083 c2083 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2084 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2084 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2084 : Sem (PHP 5 4) (OrbitCatalog reps) t2084 c2084 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2085 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2085 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2085 : Sem (PHP 5 4) (OrbitCatalog reps) t2085 c2085 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2086 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2086 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2086 : Sem (PHP 5 4) (OrbitCatalog reps) t2086 c2086 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2087 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2087 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2087 : Sem (PHP 5 4) (OrbitCatalog reps) t2087 c2087 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2088 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2088 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2088 : Sem (PHP 5 4) (OrbitCatalog reps) t2088 c2088 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2089 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2089 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2089 : Sem (PHP 5 4) (OrbitCatalog reps) t2089 c2089 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2090 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2090 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2090 : Sem (PHP 5 4) (OrbitCatalog reps) t2090 c2090 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2091 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2091 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2091 : Sem (PHP 5 4) (OrbitCatalog reps) t2091 c2091 := by
  apply sem_subhit (M := {((0,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2092 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2092 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2092 : Sem (PHP 5 4) (OrbitCatalog reps) t2092 c2092 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2093 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2093 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2093 : Sem (PHP 5 4) (OrbitCatalog reps) t2093 c2093 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2094 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2094 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2094 : Sem (PHP 5 4) (OrbitCatalog reps) t2094 c2094 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2095 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2095 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2095 : Sem (PHP 5 4) (OrbitCatalog reps) t2095 c2095 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2096 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2096 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2096 : Sem (PHP 5 4) (OrbitCatalog reps) t2096 c2096 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2097 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2097 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2097 : Sem (PHP 5 4) (OrbitCatalog reps) t2097 c2097 := by
  apply sem_subhit (M := {((0,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2098 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2098 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2098 : Sem (PHP 5 4) (OrbitCatalog reps) t2098 c2098 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_3102, by decide +kernel⟩
  · decide +kernel

def c2099 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2099 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2099 : Sem (PHP 5 4) (OrbitCatalog reps) t2099 c2099 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_3102, by decide +kernel⟩
  · decide +kernel

def c2100 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2100 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2100 : Sem (PHP 5 4) (OrbitCatalog reps) t2100 c2100 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2101 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2101 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2101 : Sem (PHP 5 4) (OrbitCatalog reps) t2101 c2101 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2102 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2102 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2102 : Sem (PHP 5 4) (OrbitCatalog reps) t2102 c2102 := by
  apply sem_subhit (M := {((0,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2103 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2103 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2103 : Sem (PHP 5 4) (OrbitCatalog reps) t2103 c2103 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2104 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2104 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2104 : Sem (PHP 5 4) (OrbitCatalog reps) t2104 c2104 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2105 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2105 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2105 : Sem (PHP 5 4) (OrbitCatalog reps) t2105 c2105 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2106 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2106 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2106 : Sem (PHP 5 4) (OrbitCatalog reps) t2106 c2106 := by
  apply sem_subhit (M := {((0,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2107 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2107 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2107 : Sem (PHP 5 4) (OrbitCatalog reps) t2107 c2107 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_3102, by decide +kernel⟩
  · decide +kernel

def c2108 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2108 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2108 : Sem (PHP 5 4) (OrbitCatalog reps) t2108 c2108 := by
  apply sem_subhit (M := {((0,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2109 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2109 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2109 : Sem (PHP 5 4) (OrbitCatalog reps) t2109 c2109 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2110 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2110 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2110 : Sem (PHP 5 4) (OrbitCatalog reps) t2110 c2110 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2111 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2111 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2111 : Sem (PHP 5 4) (OrbitCatalog reps) t2111 c2111 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2112 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2112 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2112 : Sem (PHP 5 4) (OrbitCatalog reps) t2112 c2112 := by
  apply sem_subhit (M := {((0,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2113 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2113 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2113 : Sem (PHP 5 4) (OrbitCatalog reps) t2113 c2113 := by
  apply sem_subhit (M := {((0,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2114 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2114 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2114 : Sem (PHP 5 4) (OrbitCatalog reps) t2114 c2114 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2115 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2115 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2115 : Sem (PHP 5 4) (OrbitCatalog reps) t2115 c2115 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2116 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2116 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2116 : Sem (PHP 5 4) (OrbitCatalog reps) t2116 c2116 := by
  apply sem_subhit (M := {((0,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2117 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2117 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2117 : Sem (PHP 5 4) (OrbitCatalog reps) t2117 c2117 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_3102, by decide +kernel⟩
  · decide +kernel

def c2118 : Clause (Fin 5 × Fin 4) := {((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2118 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2118 : Sem (PHP 5 4) (OrbitCatalog reps) t2118 c2118 := by
  apply sem_subhit (M := {((2,2),true),((2,3),true),((3,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2119 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2119 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2119 : Sem (PHP 5 4) (OrbitCatalog reps) t2119 c2119 := by
  apply sem_subhit (M := {((2,2),true),((2,3),true),((3,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2120 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2120 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2120 : Sem (PHP 5 4) (OrbitCatalog reps) t2120 c2120 := by
  apply sem_subhit (M := {((2,2),true),((2,3),true),((3,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2121 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2121 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2121 : Sem (PHP 5 4) (OrbitCatalog reps) t2121 c2121 := by
  apply sem_subhit (M := {((2,2),true),((2,3),true),((3,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2122 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2122 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2122 : Sem (PHP 5 4) (OrbitCatalog reps) t2122 c2122 := by
  apply sem_subhit (M := {((2,2),true),((2,3),true),((3,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2123 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2123 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2123 : Sem (PHP 5 4) (OrbitCatalog reps) t2123 c2123 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2124 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2124 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2124 : Sem (PHP 5 4) (OrbitCatalog reps) t2124 c2124 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2125 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2125 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2125 : Sem (PHP 5 4) (OrbitCatalog reps) t2125 c2125 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2126 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2126 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2126 : Sem (PHP 5 4) (OrbitCatalog reps) t2126 c2126 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2127 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2127 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2127 : Sem (PHP 5 4) (OrbitCatalog reps) t2127 c2127 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2128 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2128 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2128 : Sem (PHP 5 4) (OrbitCatalog reps) t2128 c2128 := by
  apply sem_subhit (M := {((1,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2129 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2129 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2129 : Sem (PHP 5 4) (OrbitCatalog reps) t2129 c2129 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2130 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2130 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2130 : Sem (PHP 5 4) (OrbitCatalog reps) t2130 c2130 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_3102, by decide +kernel⟩
  · decide +kernel

def c2131 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2131 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2131 : Sem (PHP 5 4) (OrbitCatalog reps) t2131 c2131 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2132 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2132 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2132 : Sem (PHP 5 4) (OrbitCatalog reps) t2132 c2132 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2133 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2133 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2133 : Sem (PHP 5 4) (OrbitCatalog reps) t2133 c2133 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2134 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2134 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2134 : Sem (PHP 5 4) (OrbitCatalog reps) t2134 c2134 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2135 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2135 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2135 : Sem (PHP 5 4) (OrbitCatalog reps) t2135 c2135 := by
  apply sem_subhit (M := {((0,2),true),((2,2),true),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2136 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2136 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2136 : Sem (PHP 5 4) (OrbitCatalog reps) t2136 c2136 := by
  apply sem_subhit (M := {((1,2),true),((1,3),true),((2,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2137 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2137 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2137 : Sem (PHP 5 4) (OrbitCatalog reps) t2137 c2137 := by
  apply sem_subhit (M := {((1,2),true),((1,3),true),((2,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2138 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2138 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2138 : Sem (PHP 5 4) (OrbitCatalog reps) t2138 c2138 := by
  apply sem_subhit (M := {((0,2),true),((1,2),true),((1,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2139 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2139 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2139 : Sem (PHP 5 4) (OrbitCatalog reps) t2139 c2139 := by
  apply sem_subhit (M := {((0,2),true),((1,2),true),((1,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2140 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2140 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2140 : Sem (PHP 5 4) (OrbitCatalog reps) t2140 c2140 := by
  apply sem_subhit (M := {((0,2),true),((0,3),true),((1,2),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2141 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2141 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2141 : Sem (PHP 5 4) (OrbitCatalog reps) t2141 c2141 := by
  apply sem_redundant (l := ((3,1),true)) (by decide +kernel)
  exact php_redundant_trace c2141 ((3,1),true) [({((2,1),false),((4,1),false)},((2,1),false)),({((3,1),false),((4,1),false)},((3,1),false))] (by decide +kernel) (by decide +kernel)

def c2142 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2142 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2142 : Sem (PHP 5 4) (OrbitCatalog reps) t2142 c2142 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n219)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1042)
  · exact (sem_grid_rename reps p5_01243 p4_3021 (by decide +kernel) (by decide +kernel) n970)

def c2143 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2143 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2143 : Sem (PHP 5 4) (OrbitCatalog reps) t2143 c2143 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c2143 ((2,1),true) [({((3,2),false),((4,2),false)},((3,2),false)),({((1,1),false),((3,1),false)},((1,1),false)),({((2,2),false),((4,2),false)},((2,2),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((1,2),false),((4,2),false)},((1,2),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((0,2),false),((4,2),false)},((0,2),false)),({((2,1),false),((3,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c2144 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2144 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2144 : Sem (PHP 5 4) (OrbitCatalog reps) t2144 c2144 := by
  apply sem_subhit (M := {((1,0),true),((3,1),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_3120, by decide +kernel⟩
  · decide +kernel

def c2145 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2145 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2145 : Sem (PHP 5 4) (OrbitCatalog reps) t2145 c2145 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c2145 ((1,1),true) [({((3,2),false),((4,2),false)},((3,2),false)),({((1,1),false),((3,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c2146 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2146 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2146 : Sem (PHP 5 4) (OrbitCatalog reps) t2146 c2146 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_3120, by decide +kernel⟩
  · decide +kernel

def c2147 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2147 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2147 : Sem (PHP 5 4) (OrbitCatalog reps) t2147 c2147 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c2147 ((0,1),true) [({((3,2),false),((4,2),false)},((3,2),false)),({((2,2),false),((4,2),false)},((2,2),false)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c2148 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2148 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2148 : Sem (PHP 5 4) (OrbitCatalog reps) t2148 c2148 := by
  apply sem_subhit (M := {((2,3),true),((3,1),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2149 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2149 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2149 : Sem (PHP 5 4) (OrbitCatalog reps) t2149 c2149 := by
  apply sem_subhit (M := {((2,3),true),((3,1),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2150 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2150 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2150 : Sem (PHP 5 4) (OrbitCatalog reps) t2150 c2150 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_3120, by decide +kernel⟩
  · decide +kernel

def c2151 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2151 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2151 : Sem (PHP 5 4) (OrbitCatalog reps) t2151 c2151 := by
  apply sem_subhit (M := {((2,3),true),((3,1),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2152 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2152 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2152 : Sem (PHP 5 4) (OrbitCatalog reps) t2152 c2152 := by
  apply sem_subhit (M := {((1,3),true),((3,1),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2153 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,3),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2153 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2153 : Sem (PHP 5 4) (OrbitCatalog reps) t2153 c2153 := by
  apply sem_subhit (M := {((1,3),true),((3,1),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2154 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t2154 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2154 : Sem (PHP 5 4) (OrbitCatalog reps) t2154 c2154 := by
  apply sem_subhit (M := {((0,3),true),((3,1),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2155 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2155 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2155 : Sem (PHP 5 4) (OrbitCatalog reps) t2155 c2155 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2155 ((4,0),true) [({((3,2),false),((4,2),false)},((3,2),false)),({((1,0),false),((3,0),false)},((1,0),false)),({((2,2),false),((4,2),false)},((2,2),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((1,2),false),((4,2),false)},((1,2),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2156 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2156 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2156 : Sem (PHP 5 4) (OrbitCatalog reps) t2156 c2156 := by
  apply sem_subhit (M := {((2,1),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2157 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2157 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2157 : Sem (PHP 5 4) (OrbitCatalog reps) t2157 c2157 := by
  apply sem_subhit (M := {((1,1),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2158 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2158 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2158 : Sem (PHP 5 4) (OrbitCatalog reps) t2158 c2158 := by
  apply sem_subhit (M := {((0,1),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2159 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2159 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2159 : Sem (PHP 5 4) (OrbitCatalog reps) t2159 c2159 := by
  apply sem_subhit (M := {((2,3),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_1023, by decide +kernel⟩
  · decide +kernel

def c2160 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2160 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2160 : Sem (PHP 5 4) (OrbitCatalog reps) t2160 c2160 := by
  apply sem_subhit (M := {((2,3),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_1023, by decide +kernel⟩
  · decide +kernel

def c2161 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2161 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2161 : Sem (PHP 5 4) (OrbitCatalog reps) t2161 c2161 := by
  apply sem_subhit (M := {((1,1),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2162 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2162 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2162 : Sem (PHP 5 4) (OrbitCatalog reps) t2162 c2162 := by
  apply sem_subhit (M := {((1,1),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2163 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2163 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2163 : Sem (PHP 5 4) (OrbitCatalog reps) t2163 c2163 := by
  apply sem_subhit (M := {((0,1),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2164 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2164 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2164 : Sem (PHP 5 4) (OrbitCatalog reps) t2164 c2164 := by
  apply sem_subhit (M := {((1,3),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_1023, by decide +kernel⟩
  · decide +kernel

def c2165 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2165 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2165 : Sem (PHP 5 4) (OrbitCatalog reps) t2165 c2165 := by
  apply sem_subhit (M := {((1,3),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_1023, by decide +kernel⟩
  · decide +kernel

def c2166 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,3),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2166 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2166 : Sem (PHP 5 4) (OrbitCatalog reps) t2166 c2166 := by
  apply sem_subhit (M := {((0,1),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_3021, by decide +kernel⟩
  · decide +kernel

def c2167 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,0),false),((3,3),true),((4,0),true),((4,2),false),((4,3),true)}

def t2167 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2167 : Sem (PHP 5 4) (OrbitCatalog reps) t2167 c2167 := by
  apply sem_subhit (M := {((0,3),true),((3,0),false),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_1023, by decide +kernel⟩
  · decide +kernel

def c2168 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),false),((4,2),false),((4,3),true)}

def t2168 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2168 : Sem (PHP 5 4) (OrbitCatalog reps) t2168 c2168 := by
  apply sem_subhit (M := {((3,3),true),((4,0),false),((4,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01234, p4_1023, by decide +kernel⟩
  · decide +kernel

def c2169 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),false),((4,1),true),((4,2),false),((4,3),true)}

def t2169 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2169 : Sem (PHP 5 4) (OrbitCatalog reps) t2169 c2169 := by
  apply sem_subhit (M := {((3,3),true),((4,0),false),((4,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01234, p4_1023, by decide +kernel⟩
  · decide +kernel

def c2170 : Clause (Fin 5 × Fin 4) := {((4,1),false),((4,2),false),((4,3),true)}

def t2170 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2170 : Sem (PHP 5 4) (OrbitCatalog reps) t2170 c2170 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n223)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1043)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1031)

def c2171 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,1),false),((4,2),false),((4,3),true)}

def t2171 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2171 : Sem (PHP 5 4) (OrbitCatalog reps) t2171 c2171 := by
  apply sem_subhit (M := {((3,3),true),((4,1),false),((4,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01234, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2172 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true),((4,1),false),((4,2),false),((4,3),true)}

def t2172 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2172 : Sem (PHP 5 4) (OrbitCatalog reps) t2172 c2172 := by
  apply sem_subhit (M := {((2,3),true),((4,1),false),((4,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01324, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2173 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true),((4,1),false),((4,2),false),((4,3),true)}

def t2173 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2173 : Sem (PHP 5 4) (OrbitCatalog reps) t2173 c2173 := by
  apply sem_subhit (M := {((1,3),true),((4,1),false),((4,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_02314, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2174 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,3),true),((4,1),false),((4,2),false),((4,3),true)}

def t2174 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2174 : Sem (PHP 5 4) (OrbitCatalog reps) t2174 c2174 := by
  apply sem_subhit (M := {((0,3),true),((4,1),false),((4,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_12304, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2175 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),false),((4,3),false)}

def t2175 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n2175 : Sem (PHP 5 4) (OrbitCatalog reps) t2175 c2175 := by
  apply sem_subhit (M := {((2,1),false),((3,2),false),((4,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_01432, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2176 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),false),((4,3),false)}

def t2176 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2176 : Sem (PHP 5 4) (OrbitCatalog reps) t2176 c2176 := by
  apply sem_subhit (M := {((3,1),false),((3,2),false),((4,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01243, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2177 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,0),false),((4,3),false)}

def t2177 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n2177 : Sem (PHP 5 4) (OrbitCatalog reps) t2177 c2177 := by
  apply sem_subhit (M := {((3,2),false),((4,0),false),((4,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01234, p4_1032, by decide +kernel⟩
  · decide +kernel

def c2178 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def t2178 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2178 : Sem (PHP 5 4) (OrbitCatalog reps) t2178 c2178 := by
  apply sem_subhit (M := {((3,1),false),((3,2),false),((4,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01243, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2179 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),false),((3,2),false),((3,3),true),((4,3),false)}

def t2179 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2179 : Sem (PHP 5 4) (OrbitCatalog reps) t2179 c2179 := by
  apply sem_subhit (M := {((3,1),false),((3,2),false),((4,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01243, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2180 : Clause (Fin 5 × Fin 4) := {((4,1),false),((4,2),false),((4,3),false)}

def t2180 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2180 : Sem (PHP 5 4) (OrbitCatalog reps) t2180 c2180 := by
  apply sem_subhit (M := {((4,1),false),((4,2),false),((4,3),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_01234, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2181 : Clause (Fin 5 × Fin 4) := ∅

def t2181 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2181 : Sem (PHP 5 4) (OrbitCatalog reps) t2181 c2181 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1044)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1055)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1049)

def c2182 : Clause (Fin 5 × Fin 4) := {((4,2),true)}

def t2182 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2182 : Sem (PHP 5 4) (OrbitCatalog reps) t2182 c2182 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1045)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1064)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1059)

def c2183 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,2),true)}

def t2183 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2183 : Sem (PHP 5 4) (OrbitCatalog reps) t2183 c2183 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1046)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1070)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1066)

def c2184 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,2),true)}

def t2184 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2184 : Sem (PHP 5 4) (OrbitCatalog reps) t2184 c2184 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1047)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1074)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1071)

def c2185 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,2),true)}

def t2185 : List (Fin 5 × Fin 4) := [(0,0),(0,1)]

theorem n2185 : Sem (PHP 5 4) (OrbitCatalog reps) t2185 c2185 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1048)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1076)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1075)

def c2186 : Clause (Fin 5 × Fin 4) := {((4,2),true)}

def t2186 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2186 : Sem (PHP 5 4) (OrbitCatalog reps) t2186 c2186 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1049)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1144)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1118)

def c2187 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,2),true)}

def t2187 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2187 : Sem (PHP 5 4) (OrbitCatalog reps) t2187 c2187 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1050)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1145)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1119)

def c2188 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,2),true)}

def t2188 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2188 : Sem (PHP 5 4) (OrbitCatalog reps) t2188 c2188 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1051)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1146)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1120)

def c2189 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,2),true)}

def t2189 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2189 : Sem (PHP 5 4) (OrbitCatalog reps) t2189 c2189 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1052)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1147)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1121)

def c2190 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((4,2),true)}

def t2190 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2190 : Sem (PHP 5 4) (OrbitCatalog reps) t2190 c2190 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1053)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1148)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1122)

def c2191 : Clause (Fin 5 × Fin 4) := {((4,2),false)}

def t2191 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2191 : Sem (PHP 5 4) (OrbitCatalog reps) t2191 c2191 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1054)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1150)
  · exact (sem_grid_rename reps p5_01243 p4_2013 (by decide +kernel) (by decide +kernel) n1114)

def c2192 : Clause (Fin 5 × Fin 4) := {((4,2),false)}

def t2192 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2192 : Sem (PHP 5 4) (OrbitCatalog reps) t2192 c2192 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1055)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1152)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1144)

def c2193 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,3),true)}

def t2193 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2193 : Sem (PHP 5 4) (OrbitCatalog reps) t2193 c2193 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1056)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1162)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1156)

def c2194 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,2),true),((4,3),true)}

def t2194 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2194 : Sem (PHP 5 4) (OrbitCatalog reps) t2194 c2194 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n1153)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1163)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1157)

def c2195 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,2),true),((4,3),true)}

def t2195 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2195 : Sem (PHP 5 4) (OrbitCatalog reps) t2195 c2195 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_1023 (by decide +kernel) (by decide +kernel) n1154)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n1164)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n1158)

def c2196 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,3),true)}

def t2196 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2196 : Sem (PHP 5 4) (OrbitCatalog reps) t2196 c2196 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1057)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1168)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1165)

def c2197 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,2),true),((3,2),true),((4,3),true)}

def t2197 : List (Fin 5 × Fin 4) := [(1,0),(1,1)]

theorem n2197 : Sem (PHP 5 4) (OrbitCatalog reps) t2197 c2197 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n1155)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1169)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1166)

def c2198 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,3),true)}

def t2198 : List (Fin 5 × Fin 4) := [(0,0),(0,1)]

theorem n2198 : Sem (PHP 5 4) (OrbitCatalog reps) t2198 c2198 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1058)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1171)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1170)

def c2199 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,3),true)}

def t2199 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2199 : Sem (PHP 5 4) (OrbitCatalog reps) t2199 c2199 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1059)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1227)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1205)

def c2200 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,3),true)}

def t2200 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2200 : Sem (PHP 5 4) (OrbitCatalog reps) t2200 c2200 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1060)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1228)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1206)

def c2201 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,2),true),((4,3),true)}

def t2201 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2201 : Sem (PHP 5 4) (OrbitCatalog reps) t2201 c2201 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n1157)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1229)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1209)

def c2202 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,2),true),((4,3),true)}

def t2202 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2202 : Sem (PHP 5 4) (OrbitCatalog reps) t2202 c2202 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n1158)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n1230)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n1210)

def c2203 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,3),true)}

def t2203 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2203 : Sem (PHP 5 4) (OrbitCatalog reps) t2203 c2203 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1061)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1231)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1207)

def c2204 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,2),true),((4,3),true)}

def t2204 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2204 : Sem (PHP 5 4) (OrbitCatalog reps) t2204 c2204 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n1159)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1232)
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n1211)

def c2205 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((4,3),true)}

def t2205 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2205 : Sem (PHP 5 4) (OrbitCatalog reps) t2205 c2205 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1062)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1233)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1208)

def c2206 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,3),true)}

def t2206 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2206 : Sem (PHP 5 4) (OrbitCatalog reps) t2206 c2206 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1063)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1234)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n1201)

def c2207 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,2),false),((4,3),true)}

def t2207 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2207 : Sem (PHP 5 4) (OrbitCatalog reps) t2207 c2207 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n1160)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1235)
  · exact (sem_grid_rename reps p5_02314 p4_2013 (by decide +kernel) (by decide +kernel) n1202)

#print axioms n2207

end RUPResearch.KernelCoverage

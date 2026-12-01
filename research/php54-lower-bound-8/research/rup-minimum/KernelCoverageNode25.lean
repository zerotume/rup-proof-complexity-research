import KernelCoverageNode24

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c3104 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),false)}

def t3104 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3104 : Sem (PHP 5 4) (OrbitCatalog reps) t3104 c3104 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3104 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3105 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),false)}

def t3105 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3105 : Sem (PHP 5 4) (OrbitCatalog reps) t3105 c3105 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c3105 ((3,0),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((0,3),false),((4,3),false)},((0,3),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true)),({((0,0),false),((2,0),false)},((0,0),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c3106 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),false)}

def t3106 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3106 : Sem (PHP 5 4) (OrbitCatalog reps) t3106 c3106 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_0321, by decide +kernel⟩
  · decide +kernel

def c3107 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),false)}

def t3107 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3107 : Sem (PHP 5 4) (OrbitCatalog reps) t3107 c3107 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_0321, by decide +kernel⟩
  · decide +kernel

def c3108 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),false)}

def t3108 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3108 : Sem (PHP 5 4) (OrbitCatalog reps) t3108 c3108 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_0321, by decide +kernel⟩
  · decide +kernel

def c3109 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),false)}

def t3109 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3109 : Sem (PHP 5 4) (OrbitCatalog reps) t3109 c3109 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_0321, by decide +kernel⟩
  · decide +kernel

def c3110 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3110 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3110 : Sem (PHP 5 4) (OrbitCatalog reps) t3110 c3110 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3110 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3111 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3111 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3111 : Sem (PHP 5 4) (OrbitCatalog reps) t3111 c3111 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3111 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3112 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3112 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3112 : Sem (PHP 5 4) (OrbitCatalog reps) t3112 c3112 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3112 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3113 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3113 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3113 : Sem (PHP 5 4) (OrbitCatalog reps) t3113 c3113 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3113 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3114 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3114 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3114 : Sem (PHP 5 4) (OrbitCatalog reps) t3114 c3114 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3114 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3115 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3115 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3115 : Sem (PHP 5 4) (OrbitCatalog reps) t3115 c3115 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3115 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3116 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3116 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3116 : Sem (PHP 5 4) (OrbitCatalog reps) t3116 c3116 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3116 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3117 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3117 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3117 : Sem (PHP 5 4) (OrbitCatalog reps) t3117 c3117 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_0321, by decide +kernel⟩
  · decide +kernel

def c3118 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3118 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3118 : Sem (PHP 5 4) (OrbitCatalog reps) t3118 c3118 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_0321, by decide +kernel⟩
  · decide +kernel

def c3119 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3119 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3119 : Sem (PHP 5 4) (OrbitCatalog reps) t3119 c3119 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3119 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3120 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3120 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3120 : Sem (PHP 5 4) (OrbitCatalog reps) t3120 c3120 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3120 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3121 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3121 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3121 : Sem (PHP 5 4) (OrbitCatalog reps) t3121 c3121 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3121 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3122 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3122 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3122 : Sem (PHP 5 4) (OrbitCatalog reps) t3122 c3122 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3122 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3123 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3123 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3123 : Sem (PHP 5 4) (OrbitCatalog reps) t3123 c3123 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3123 ((0,3),true) [({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3124 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3124 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3124 : Sem (PHP 5 4) (OrbitCatalog reps) t3124 c3124 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3124 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3125 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3125 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3125 : Sem (PHP 5 4) (OrbitCatalog reps) t3125 c3125 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3125 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3126 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3126 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3126 : Sem (PHP 5 4) (OrbitCatalog reps) t3126 c3126 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3126 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3127 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3127 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3127 : Sem (PHP 5 4) (OrbitCatalog reps) t3127 c3127 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3127 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3128 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3128 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3128 : Sem (PHP 5 4) (OrbitCatalog reps) t3128 c3128 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_0321, by decide +kernel⟩
  · decide +kernel

def c3129 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3129 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3129 : Sem (PHP 5 4) (OrbitCatalog reps) t3129 c3129 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3129 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3130 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3130 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3130 : Sem (PHP 5 4) (OrbitCatalog reps) t3130 c3130 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3130 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3131 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3131 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3131 : Sem (PHP 5 4) (OrbitCatalog reps) t3131 c3131 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3131 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3132 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3132 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3132 : Sem (PHP 5 4) (OrbitCatalog reps) t3132 c3132 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3132 ((0,3),true) [({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3133 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3133 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3133 : Sem (PHP 5 4) (OrbitCatalog reps) t3133 c3133 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3133 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3134 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3134 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3134 : Sem (PHP 5 4) (OrbitCatalog reps) t3134 c3134 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3134 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3135 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3135 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3135 : Sem (PHP 5 4) (OrbitCatalog reps) t3135 c3135 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3135 ((0,3),true) [({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3136 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),false)}

def t3136 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3136 : Sem (PHP 5 4) (OrbitCatalog reps) t3136 c3136 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3136 ((0,3),true) [({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3137 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3137 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3137 : Sem (PHP 5 4) (OrbitCatalog reps) t3137 c3137 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3137 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3138 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3138 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3138 : Sem (PHP 5 4) (OrbitCatalog reps) t3138 c3138 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3138 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3139 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3139 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3139 : Sem (PHP 5 4) (OrbitCatalog reps) t3139 c3139 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3139 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3140 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3140 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3140 : Sem (PHP 5 4) (OrbitCatalog reps) t3140 c3140 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3140 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3141 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3141 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3141 : Sem (PHP 5 4) (OrbitCatalog reps) t3141 c3141 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3142 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3142 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3142 : Sem (PHP 5 4) (OrbitCatalog reps) t3142 c3142 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3142 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3143 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3143 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3143 : Sem (PHP 5 4) (OrbitCatalog reps) t3143 c3143 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3143 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3144 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3144 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3144 : Sem (PHP 5 4) (OrbitCatalog reps) t3144 c3144 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((2,0),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13204, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3145 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3145 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3145 : Sem (PHP 5 4) (OrbitCatalog reps) t3145 c3145 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3145 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3146 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3146 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3146 : Sem (PHP 5 4) (OrbitCatalog reps) t3146 c3146 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,0),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_1320, by decide +kernel⟩
  · decide +kernel

def c3147 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3147 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3147 : Sem (PHP 5 4) (OrbitCatalog reps) t3147 c3147 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_1302, by decide +kernel⟩
  · decide +kernel

def c3148 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3148 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3148 : Sem (PHP 5 4) (OrbitCatalog reps) t3148 c3148 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_1320, by decide +kernel⟩
  · decide +kernel

def c3149 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3149 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3149 : Sem (PHP 5 4) (OrbitCatalog reps) t3149 c3149 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_1302, by decide +kernel⟩
  · decide +kernel

def c3150 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3150 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3150 : Sem (PHP 5 4) (OrbitCatalog reps) t3150 c3150 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3150 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3151 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3151 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3151 : Sem (PHP 5 4) (OrbitCatalog reps) t3151 c3151 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3151 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3152 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3152 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3152 : Sem (PHP 5 4) (OrbitCatalog reps) t3152 c3152 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((2,0),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13204, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3153 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3153 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3153 : Sem (PHP 5 4) (OrbitCatalog reps) t3153 c3153 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3153 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3154 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3154 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3154 : Sem (PHP 5 4) (OrbitCatalog reps) t3154 c3154 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((2,0),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13204, p4_1320, by decide +kernel⟩
  · decide +kernel

def c3155 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3155 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3155 : Sem (PHP 5 4) (OrbitCatalog reps) t3155 c3155 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3155 ((0,3),true) [({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3156 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3156 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3156 : Sem (PHP 5 4) (OrbitCatalog reps) t3156 c3156 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3156 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3157 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3157 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3157 : Sem (PHP 5 4) (OrbitCatalog reps) t3157 c3157 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3157 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3158 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3158 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3158 : Sem (PHP 5 4) (OrbitCatalog reps) t3158 c3158 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3158 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3159 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3159 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3159 : Sem (PHP 5 4) (OrbitCatalog reps) t3159 c3159 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3160 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3160 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3160 : Sem (PHP 5 4) (OrbitCatalog reps) t3160 c3160 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3160 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3161 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3161 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3161 : Sem (PHP 5 4) (OrbitCatalog reps) t3161 c3161 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_1320, by decide +kernel⟩
  · decide +kernel

def c3162 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3162 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3162 : Sem (PHP 5 4) (OrbitCatalog reps) t3162 c3162 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3162 ((0,3),true) [({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3163 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3163 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3163 : Sem (PHP 5 4) (OrbitCatalog reps) t3163 c3163 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3163 ((0,3),true) [({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3164 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3164 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3164 : Sem (PHP 5 4) (OrbitCatalog reps) t3164 c3164 := by
  apply sem_subhit (M := {((2,0),false),((3,1),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01342, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3165 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,1),true),((3,3),true),((4,3),false)}

def t3165 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3165 : Sem (PHP 5 4) (OrbitCatalog reps) t3165 c3165 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3165 ((0,3),true) [({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3166 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,3),true),((4,3),false)}

def t3166 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3166 : Sem (PHP 5 4) (OrbitCatalog reps) t3166 c3166 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3166 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3167 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),false)}

def t3167 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3167 : Sem (PHP 5 4) (OrbitCatalog reps) t3167 c3167 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3167 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3168 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),false)}

def t3168 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3168 : Sem (PHP 5 4) (OrbitCatalog reps) t3168 c3168 := by
  apply sem_subhit (M := {((1,0),true),((3,0),true),((3,1),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3169 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),false)}

def t3169 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3169 : Sem (PHP 5 4) (OrbitCatalog reps) t3169 c3169 := by
  apply sem_subhit (M := {((0,0),true),((3,0),true),((3,1),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3170 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),false)}

def t3170 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3170 : Sem (PHP 5 4) (OrbitCatalog reps) t3170 c3170 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3170 ((1,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3171 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),false)}

def t3171 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3171 : Sem (PHP 5 4) (OrbitCatalog reps) t3171 c3171 := by
  apply sem_subhit (M := {((0,0),true),((3,0),true),((3,1),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3172 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),false)}

def t3172 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3172 : Sem (PHP 5 4) (OrbitCatalog reps) t3172 c3172 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3172 ((0,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((0,2),false),((3,2),false)},((0,2),false)),({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3173 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),false)}

def t3173 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3173 : Sem (PHP 5 4) (OrbitCatalog reps) t3173 c3173 := by
  apply sem_subhit (M := {((2,0),true),((3,0),true),((3,1),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3174 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,3),false)}

def t3174 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3174 : Sem (PHP 5 4) (OrbitCatalog reps) t3174 c3174 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3174 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3175 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,3),false)}

def t3175 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3175 : Sem (PHP 5 4) (OrbitCatalog reps) t3175 c3175 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3175 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3176 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,3),false)}

def t3176 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3176 : Sem (PHP 5 4) (OrbitCatalog reps) t3176 c3176 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3177 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,3),false)}

def t3177 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3177 : Sem (PHP 5 4) (OrbitCatalog reps) t3177 c3177 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3177 ((0,3),true) [({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3178 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,3),false)}

def t3178 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3178 : Sem (PHP 5 4) (OrbitCatalog reps) t3178 c3178 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3178 ((0,3),true) [({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3179 : Clause (Fin 5 × Fin 4) := {((3,3),false),((4,3),false)}

def t3179 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3179 : Sem (PHP 5 4) (OrbitCatalog reps) t3179 c3179 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3180 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,3),false),((4,3),false)}

def t3180 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3180 : Sem (PHP 5 4) (OrbitCatalog reps) t3180 c3180 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3181 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,3),false),((4,3),false)}

def t3181 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3181 : Sem (PHP 5 4) (OrbitCatalog reps) t3181 c3181 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3182 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,3),false),((4,3),false)}

def t3182 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3182 : Sem (PHP 5 4) (OrbitCatalog reps) t3182 c3182 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3183 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,3),false),((4,3),false)}

def t3183 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3183 : Sem (PHP 5 4) (OrbitCatalog reps) t3183 c3183 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3184 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,3),false),((4,3),false)}

def t3184 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3184 : Sem (PHP 5 4) (OrbitCatalog reps) t3184 c3184 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3185 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,3),false),((4,3),false)}

def t3185 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3185 : Sem (PHP 5 4) (OrbitCatalog reps) t3185 c3185 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3186 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,3),false),((4,3),false)}

def t3186 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3186 : Sem (PHP 5 4) (OrbitCatalog reps) t3186 c3186 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3187 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,3),false),((4,3),false)}

def t3187 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3187 : Sem (PHP 5 4) (OrbitCatalog reps) t3187 c3187 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3188 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,3),false),((4,3),false)}

def t3188 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3188 : Sem (PHP 5 4) (OrbitCatalog reps) t3188 c3188 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3189 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,3),false),((4,3),false)}

def t3189 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3189 : Sem (PHP 5 4) (OrbitCatalog reps) t3189 c3189 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3190 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,3),false),((4,3),false)}

def t3190 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3190 : Sem (PHP 5 4) (OrbitCatalog reps) t3190 c3190 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3191 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),true),((3,3),false),((4,3),false)}

def t3191 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3191 : Sem (PHP 5 4) (OrbitCatalog reps) t3191 c3191 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3192 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((3,3),false),((4,3),false)}

def t3192 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3192 : Sem (PHP 5 4) (OrbitCatalog reps) t3192 c3192 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3193 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((3,3),false),((4,3),false)}

def t3193 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3193 : Sem (PHP 5 4) (OrbitCatalog reps) t3193 c3193 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3194 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),true),((3,3),false),((4,3),false)}

def t3194 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3194 : Sem (PHP 5 4) (OrbitCatalog reps) t3194 c3194 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3195 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,0),true),((3,3),false),((4,3),false)}

def t3195 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3195 : Sem (PHP 5 4) (OrbitCatalog reps) t3195 c3195 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3196 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),true),((3,3),false),((4,3),false)}

def t3196 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3196 : Sem (PHP 5 4) (OrbitCatalog reps) t3196 c3196 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3197 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),true),((3,3),false),((4,3),false)}

def t3197 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3197 : Sem (PHP 5 4) (OrbitCatalog reps) t3197 c3197 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3198 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((3,0),true),((3,3),false),((4,3),false)}

def t3198 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3198 : Sem (PHP 5 4) (OrbitCatalog reps) t3198 c3198 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3199 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),true),((3,3),false),((4,3),false)}

def t3199 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3199 : Sem (PHP 5 4) (OrbitCatalog reps) t3199 c3199 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3200 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),true),((3,3),false),((4,3),false)}

def t3200 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3200 : Sem (PHP 5 4) (OrbitCatalog reps) t3200 c3200 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3201 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,0),true),((3,3),false),((4,3),false)}

def t3201 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3201 : Sem (PHP 5 4) (OrbitCatalog reps) t3201 c3201 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3202 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((3,0),true),((3,3),false),((4,3),false)}

def t3202 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3202 : Sem (PHP 5 4) (OrbitCatalog reps) t3202 c3202 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3203 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,3),false),((4,3),false)}

def t3203 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3203 : Sem (PHP 5 4) (OrbitCatalog reps) t3203 c3203 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3204 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3204 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3204 : Sem (PHP 5 4) (OrbitCatalog reps) t3204 c3204 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3205 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3205 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3205 : Sem (PHP 5 4) (OrbitCatalog reps) t3205 c3205 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3206 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3206 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3206 : Sem (PHP 5 4) (OrbitCatalog reps) t3206 c3206 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3207 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3207 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3207 : Sem (PHP 5 4) (OrbitCatalog reps) t3207 c3207 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3208 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3208 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3208 : Sem (PHP 5 4) (OrbitCatalog reps) t3208 c3208 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3209 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3209 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3209 : Sem (PHP 5 4) (OrbitCatalog reps) t3209 c3209 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3210 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3210 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3210 : Sem (PHP 5 4) (OrbitCatalog reps) t3210 c3210 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3211 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3211 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3211 : Sem (PHP 5 4) (OrbitCatalog reps) t3211 c3211 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3212 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3212 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3212 : Sem (PHP 5 4) (OrbitCatalog reps) t3212 c3212 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3213 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3213 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3213 : Sem (PHP 5 4) (OrbitCatalog reps) t3213 c3213 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3214 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3214 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3214 : Sem (PHP 5 4) (OrbitCatalog reps) t3214 c3214 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3215 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3215 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3215 : Sem (PHP 5 4) (OrbitCatalog reps) t3215 c3215 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3216 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3216 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3216 : Sem (PHP 5 4) (OrbitCatalog reps) t3216 c3216 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3217 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),true),((3,1),true),((3,3),false),((4,3),false)}

def t3217 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3217 : Sem (PHP 5 4) (OrbitCatalog reps) t3217 c3217 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3218 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((3,3),false),((4,3),false)}

def t3218 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3218 : Sem (PHP 5 4) (OrbitCatalog reps) t3218 c3218 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3219 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((3,2),true),((3,3),false),((4,3),false)}

def t3219 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3219 : Sem (PHP 5 4) (OrbitCatalog reps) t3219 c3219 := by
  apply sem_subhit (M := {((3,3),false),((4,3),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3220 : Clause (Fin 5 × Fin 4) := ∅

def t3220 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3220 : Sem (PHP 5 4) (OrbitCatalog reps) t3220 c3220 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2818)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3086)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2911)

def c3221 : Clause (Fin 5 × Fin 4) := {((3,0),true)}

def t3221 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3221 : Sem (PHP 5 4) (OrbitCatalog reps) t3221 c3221 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n2819)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3087)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2912)

def c3222 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true)}

def t3222 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3222 : Sem (PHP 5 4) (OrbitCatalog reps) t3222 c3222 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3012 (by decide +kernel) (by decide +kernel) n2823)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3091)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2916)

def c3223 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true)}

def t3223 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3223 : Sem (PHP 5 4) (OrbitCatalog reps) t3223 c3223 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3012 (by decide +kernel) (by decide +kernel) n2827)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3095)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2920)

def c3224 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true)}

def t3224 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3224 : Sem (PHP 5 4) (OrbitCatalog reps) t3224 c3224 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2829)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3097)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2922)

def c3225 : Clause (Fin 5 × Fin 4) := {((3,0),false)}

def t3225 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3225 : Sem (PHP 5 4) (OrbitCatalog reps) t3225 c3225 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3004)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3179)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3012)

def c3226 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,1),true)}

def t3226 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3226 : Sem (PHP 5 4) (OrbitCatalog reps) t3226 c3226 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n2820)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n3088)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n2913)

def c3227 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,1),true)}

def t3227 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3227 : Sem (PHP 5 4) (OrbitCatalog reps) t3227 c3227 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3012 (by decide +kernel) (by decide +kernel) n2824)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n3092)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2917)

def c3228 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,1),true)}

def t3228 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3228 : Sem (PHP 5 4) (OrbitCatalog reps) t3228 c3228 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n2828)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n3096)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2921)

def c3229 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,1),true)}

def t3229 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3229 : Sem (PHP 5 4) (OrbitCatalog reps) t3229 c3229 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3005)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n3180)
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3013)

def c3230 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,1),true)}

def t3230 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3230 : Sem (PHP 5 4) (OrbitCatalog reps) t3230 c3230 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n2825)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n3093)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2918)

def c3231 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,1),true),((3,1),true)}

def t3231 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3231 : Sem (PHP 5 4) (OrbitCatalog reps) t3231 c3231 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3006)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3181)
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3014)

#print axioms n3231

end RUPResearch.KernelCoverage

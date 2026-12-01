import KernelCoverageNode25

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c3232 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true),((2,1),true),((3,1),true)}

def t3232 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3232 : Sem (PHP 5 4) (OrbitCatalog reps) t3232 c3232 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3007)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3182)
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3015)

def c3233 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true)}

def t3233 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3233 : Sem (PHP 5 4) (OrbitCatalog reps) t3233 c3233 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n2830)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3098)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2923)

def c3234 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,1),true)}

def t3234 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3234 : Sem (PHP 5 4) (OrbitCatalog reps) t3234 c3234 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3012 (by decide +kernel) (by decide +kernel) n2842)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3110)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2935)

def c3235 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,1),true)}

def t3235 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3235 : Sem (PHP 5 4) (OrbitCatalog reps) t3235 c3235 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3012 (by decide +kernel) (by decide +kernel) n2851)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3119)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2944)

def c3236 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,1),true)}

def t3236 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3236 : Sem (PHP 5 4) (OrbitCatalog reps) t3236 c3236 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2855)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3123)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2948)

def c3237 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((3,1),true)}

def t3237 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3237 : Sem (PHP 5 4) (OrbitCatalog reps) t3237 c3237 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03142 p4_3012 (by decide +kernel) (by decide +kernel) n2843)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n3111)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n2936)

def c3238 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((3,1),true)}

def t3238 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3238 : Sem (PHP 5 4) (OrbitCatalog reps) t3238 c3238 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23041 p4_3012 (by decide +kernel) (by decide +kernel) n2852)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n3120)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n2945)

def c3239 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,1),true)}

def t3239 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3239 : Sem (PHP 5 4) (OrbitCatalog reps) t3239 c3239 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3012 (by decide +kernel) (by decide +kernel) n2856)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3124)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2949)

def c3240 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true)}

def t3240 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3240 : Sem (PHP 5 4) (OrbitCatalog reps) t3240 c3240 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3012 (by decide +kernel) (by decide +kernel) n2861)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3129)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2954)

def c3241 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true)}

def t3241 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3241 : Sem (PHP 5 4) (OrbitCatalog reps) t3241 c3241 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2864)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3132)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2957)

def c3242 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true)}

def t3242 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3242 : Sem (PHP 5 4) (OrbitCatalog reps) t3242 c3242 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20341 p4_3012 (by decide +kernel) (by decide +kernel) n2862)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n3130)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n2955)

def c3243 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true)}

def t3243 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3243 : Sem (PHP 5 4) (OrbitCatalog reps) t3243 c3243 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3012 (by decide +kernel) (by decide +kernel) n2865)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3133)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2958)

def c3244 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true)}

def t3244 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3244 : Sem (PHP 5 4) (OrbitCatalog reps) t3244 c3244 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2867)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3135)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2960)

def c3245 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true)}

def t3245 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3245 : Sem (PHP 5 4) (OrbitCatalog reps) t3245 c3245 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2868)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3136)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2961)

def c3246 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true)}

def t3246 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3246 : Sem (PHP 5 4) (OrbitCatalog reps) t3246 c3246 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3020)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3187)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3036)

def c3247 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),false),((3,1),true)}

def t3247 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3247 : Sem (PHP 5 4) (OrbitCatalog reps) t3247 c3247 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3021)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3188)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3037)

def c3248 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),false),((3,1),true)}

def t3248 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3248 : Sem (PHP 5 4) (OrbitCatalog reps) t3248 c3248 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3022)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3189)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3038)

def c3249 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),false),((3,1),true)}

def t3249 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3249 : Sem (PHP 5 4) (OrbitCatalog reps) t3249 c3249 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3023)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3190)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3039)

def c3250 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,1),false)}

def t3250 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3250 : Sem (PHP 5 4) (OrbitCatalog reps) t3250 c3250 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3008)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n3183)
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3016)

def c3251 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),false)}

def t3251 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3251 : Sem (PHP 5 4) (OrbitCatalog reps) t3251 c3251 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3052)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3203)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3053)

def c3252 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,2),true)}

def t3252 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3252 : Sem (PHP 5 4) (OrbitCatalog reps) t3252 c3252 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n2821)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3089)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2914)

def c3253 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,2),true)}

def t3253 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3253 : Sem (PHP 5 4) (OrbitCatalog reps) t3253 c3253 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n2826)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n3094)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2919)

def c3254 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,1),true),((3,2),true)}

def t3254 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3254 : Sem (PHP 5 4) (OrbitCatalog reps) t3254 c3254 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3009)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3184)
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3017)

def c3255 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true),((2,1),true),((3,2),true)}

def t3255 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3255 : Sem (PHP 5 4) (OrbitCatalog reps) t3255 c3255 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3010)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3185)
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3018)

def c3256 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,2),true)}

def t3256 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3256 : Sem (PHP 5 4) (OrbitCatalog reps) t3256 c3256 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n2831)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n3099)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n2924)

def c3257 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,2),true)}

def t3257 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3257 : Sem (PHP 5 4) (OrbitCatalog reps) t3257 c3257 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3012 (by decide +kernel) (by decide +kernel) n2844)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n3112)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2937)

def c3258 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,2),true)}

def t3258 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3258 : Sem (PHP 5 4) (OrbitCatalog reps) t3258 c3258 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n2853)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n3121)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2946)

def c3259 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true)}

def t3259 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3259 : Sem (PHP 5 4) (OrbitCatalog reps) t3259 c3259 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3012 (by decide +kernel) (by decide +kernel) n2845)
  · exact (sem_grid_rename reps p5_20314 p4_3012 (by decide +kernel) (by decide +kernel) n3113)
  · exact (sem_grid_rename reps p5_20314 p4_3012 (by decide +kernel) (by decide +kernel) n2938)

def c3260 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true)}

def t3260 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3260 : Sem (PHP 5 4) (OrbitCatalog reps) t3260 c3260 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3012 (by decide +kernel) (by decide +kernel) n2857)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n3125)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2950)

def c3261 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true)}

def t3261 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3261 : Sem (PHP 5 4) (OrbitCatalog reps) t3261 c3261 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n2863)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n3131)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2956)

def c3262 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true)}

def t3262 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3262 : Sem (PHP 5 4) (OrbitCatalog reps) t3262 c3262 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n2866)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n3134)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2959)

def c3263 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((3,2),true)}

def t3263 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3263 : Sem (PHP 5 4) (OrbitCatalog reps) t3263 c3263 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3024)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n3191)
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3040)

def c3264 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true),((3,2),true)}

def t3264 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3264 : Sem (PHP 5 4) (OrbitCatalog reps) t3264 c3264 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3025)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n3192)
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3041)

def c3265 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true),((3,2),true)}

def t3265 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3265 : Sem (PHP 5 4) (OrbitCatalog reps) t3265 c3265 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3026)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n3193)
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n3042)

def c3266 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,1),false),((3,2),true)}

def t3266 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3266 : Sem (PHP 5 4) (OrbitCatalog reps) t3266 c3266 := by
  apply sem_subhit (M := {((1,0),false),((2,1),false),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3267 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((3,2),true)}

def t3267 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3267 : Sem (PHP 5 4) (OrbitCatalog reps) t3267 c3267 := by
  apply sem_subhit (M := {((2,0),false),((2,1),false),((3,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3268 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((3,2),true)}

def t3268 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3268 : Sem (PHP 5 4) (OrbitCatalog reps) t3268 c3268 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n2832)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3100)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2925)

def c3269 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,2),true),((3,2),true)}

def t3269 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3269 : Sem (PHP 5 4) (OrbitCatalog reps) t3269 c3269 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n2846)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n3114)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2939)

def c3270 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,2),true)}

def t3270 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3270 : Sem (PHP 5 4) (OrbitCatalog reps) t3270 c3270 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n2858)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n3126)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2951)

def c3271 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,2),true),((3,2),true)}

def t3271 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3271 : Sem (PHP 5 4) (OrbitCatalog reps) t3271 c3271 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3027)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3194)
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3043)

def c3272 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((2,2),true),((3,2),true)}

def t3272 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3272 : Sem (PHP 5 4) (OrbitCatalog reps) t3272 c3272 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3028)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3195)
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3044)

def c3273 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),false),((2,2),true),((3,2),true)}

def t3273 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3273 : Sem (PHP 5 4) (OrbitCatalog reps) t3273 c3273 := by
  apply sem_subhit (M := {((0,0),false),((1,1),false),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3274 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((2,2),true),((3,2),true)}

def t3274 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3274 : Sem (PHP 5 4) (OrbitCatalog reps) t3274 c3274 := by
  apply sem_subhit (M := {((1,0),false),((1,1),false),((2,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3275 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((3,2),true)}

def t3275 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3275 : Sem (PHP 5 4) (OrbitCatalog reps) t3275 c3275 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n2833)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3101)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n2926)

def c3276 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,2),true),((2,2),true),((3,2),true)}

def t3276 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3276 : Sem (PHP 5 4) (OrbitCatalog reps) t3276 c3276 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3029)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3196)
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3045)

def c3277 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((1,2),true),((2,2),true),((3,2),true)}

def t3277 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3277 : Sem (PHP 5 4) (OrbitCatalog reps) t3277 c3277 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3278 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,2),true)}

def t3278 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3278 : Sem (PHP 5 4) (OrbitCatalog reps) t3278 c3278 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3012 (by decide +kernel) (by decide +kernel) n2869)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3137)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2962)

def c3279 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true)}

def t3279 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3279 : Sem (PHP 5 4) (OrbitCatalog reps) t3279 c3279 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3012 (by decide +kernel) (by decide +kernel) n2882)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3150)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2975)

def c3280 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true)}

def t3280 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3280 : Sem (PHP 5 4) (OrbitCatalog reps) t3280 c3280 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2887)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3155)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2980)

def c3281 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true)}

def t3281 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3281 : Sem (PHP 5 4) (OrbitCatalog reps) t3281 c3281 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3012 (by decide +kernel) (by decide +kernel) n2870)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3138)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2963)

def c3282 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true)}

def t3282 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3282 : Sem (PHP 5 4) (OrbitCatalog reps) t3282 c3282 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20341 p4_3012 (by decide +kernel) (by decide +kernel) n2883)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n3151)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n2976)

def c3283 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true)}

def t3283 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3283 : Sem (PHP 5 4) (OrbitCatalog reps) t3283 c3283 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3012 (by decide +kernel) (by decide +kernel) n2871)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3139)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2964)

def c3284 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true)}

def t3284 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3284 : Sem (PHP 5 4) (OrbitCatalog reps) t3284 c3284 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3012 (by decide +kernel) (by decide +kernel) n2888)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3156)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2981)

def c3285 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true)}

def t3285 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3285 : Sem (PHP 5 4) (OrbitCatalog reps) t3285 c3285 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2894)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3162)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2987)

def c3286 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true)}

def t3286 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3286 : Sem (PHP 5 4) (OrbitCatalog reps) t3286 c3286 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3012 (by decide +kernel) (by decide +kernel) n2889)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3157)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2982)

def c3287 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true)}

def t3287 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3287 : Sem (PHP 5 4) (OrbitCatalog reps) t3287 c3287 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2895)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3163)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2988)

def c3288 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),true),((3,2),true)}

def t3288 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3288 : Sem (PHP 5 4) (OrbitCatalog reps) t3288 c3288 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3102 (by decide +kernel) (by decide +kernel) n2834)
  · exact (sem_grid_rename reps p5_01234 p4_3102 (by decide +kernel) (by decide +kernel) n3102)
  · exact (sem_grid_rename reps p5_01234 p4_3102 (by decide +kernel) (by decide +kernel) n2927)

def c3289 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),false),((3,0),true),((3,2),true)}

def t3289 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3289 : Sem (PHP 5 4) (OrbitCatalog reps) t3289 c3289 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3290 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),false),((3,0),true),((3,2),true)}

def t3290 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3290 : Sem (PHP 5 4) (OrbitCatalog reps) t3290 c3290 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3291 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((3,0),true),((3,2),true)}

def t3291 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3291 : Sem (PHP 5 4) (OrbitCatalog reps) t3291 c3291 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3012 (by decide +kernel) (by decide +kernel) n2896)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3164)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2989)

def c3292 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true)}

def t3292 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3292 : Sem (PHP 5 4) (OrbitCatalog reps) t3292 c3292 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3293 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true)}

def t3293 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3293 : Sem (PHP 5 4) (OrbitCatalog reps) t3293 c3293 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3294 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,2),true)}

def t3294 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3294 : Sem (PHP 5 4) (OrbitCatalog reps) t3294 c3294 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03142 p4_3012 (by decide +kernel) (by decide +kernel) n2872)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n3140)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n2965)

def c3295 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,2),true)}

def t3295 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3295 : Sem (PHP 5 4) (OrbitCatalog reps) t3295 c3295 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23041 p4_3012 (by decide +kernel) (by decide +kernel) n2890)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n3158)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n2983)

def c3296 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true)}

def t3296 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3296 : Sem (PHP 5 4) (OrbitCatalog reps) t3296 c3296 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3297 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true)}

def t3297 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3297 : Sem (PHP 5 4) (OrbitCatalog reps) t3297 c3297 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_3102, by decide +kernel⟩
  · decide +kernel

def c3298 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true)}

def t3298 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3298 : Sem (PHP 5 4) (OrbitCatalog reps) t3298 c3298 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3299 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,2),true),((3,0),true),((3,2),true)}

def t3299 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3299 : Sem (PHP 5 4) (OrbitCatalog reps) t3299 c3299 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_3102, by decide +kernel⟩
  · decide +kernel

def c3300 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3300 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3300 : Sem (PHP 5 4) (OrbitCatalog reps) t3300 c3300 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2897)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3165)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2990)

def c3301 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3301 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3301 : Sem (PHP 5 4) (OrbitCatalog reps) t3301 c3301 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3302 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3302 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3302 : Sem (PHP 5 4) (OrbitCatalog reps) t3302 c3302 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3303 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3303 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3303 : Sem (PHP 5 4) (OrbitCatalog reps) t3303 c3303 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3304 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3304 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3304 : Sem (PHP 5 4) (OrbitCatalog reps) t3304 c3304 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3305 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3305 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3305 : Sem (PHP 5 4) (OrbitCatalog reps) t3305 c3305 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

def c3306 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3306 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3306 : Sem (PHP 5 4) (OrbitCatalog reps) t3306 c3306 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3307 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true)}

def t3307 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3307 : Sem (PHP 5 4) (OrbitCatalog reps) t3307 c3307 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c3308 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),false),((3,2),true)}

def t3308 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3308 : Sem (PHP 5 4) (OrbitCatalog reps) t3308 c3308 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3102 (by decide +kernel) (by decide +kernel) n3030)
  · exact (sem_grid_rename reps p5_01234 p4_3102 (by decide +kernel) (by decide +kernel) n3197)
  · exact (sem_grid_rename reps p5_01243 p4_3102 (by decide +kernel) (by decide +kernel) n3046)

def c3309 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,0),false),((3,2),true)}

def t3309 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3309 : Sem (PHP 5 4) (OrbitCatalog reps) t3309 c3309 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3310 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,0),false),((3,2),true)}

def t3310 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3310 : Sem (PHP 5 4) (OrbitCatalog reps) t3310 c3310 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_24103, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3311 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true)}

def t3311 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3311 : Sem (PHP 5 4) (OrbitCatalog reps) t3311 c3311 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3012 (by decide +kernel) (by decide +kernel) n2873)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n3141)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2966)

def c3312 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true)}

def t3312 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3312 : Sem (PHP 5 4) (OrbitCatalog reps) t3312 c3312 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n2884)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n3152)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2977)

def c3313 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,1),true),((3,2),true)}

def t3313 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3313 : Sem (PHP 5 4) (OrbitCatalog reps) t3313 c3313 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n2891)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n3159)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2984)

def c3314 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,2),true)}

def t3314 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3314 : Sem (PHP 5 4) (OrbitCatalog reps) t3314 c3314 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n2898)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3166)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2991)

def c3315 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,1),true),((3,2),true)}

def t3315 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3315 : Sem (PHP 5 4) (OrbitCatalog reps) t3315 c3315 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3012 (by decide +kernel) (by decide +kernel) n2899)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3167)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2992)

def c3316 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true)}

def t3316 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3316 : Sem (PHP 5 4) (OrbitCatalog reps) t3316 c3316 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3012 (by decide +kernel) (by decide +kernel) n2902)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3170)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2995)

def c3317 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true)}

def t3317 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3317 : Sem (PHP 5 4) (OrbitCatalog reps) t3317 c3317 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2904)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3172)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2997)

def c3318 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)}

def t3318 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3318 : Sem (PHP 5 4) (OrbitCatalog reps) t3318 c3318 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03142 p4_3012 (by decide +kernel) (by decide +kernel) n2900)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n3168)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n2993)

def c3319 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)}

def t3319 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3319 : Sem (PHP 5 4) (OrbitCatalog reps) t3319 c3319 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23041 p4_3012 (by decide +kernel) (by decide +kernel) n2903)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n3171)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n2996)

def c3320 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)}

def t3320 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3320 : Sem (PHP 5 4) (OrbitCatalog reps) t3320 c3320 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3012 (by decide +kernel) (by decide +kernel) n2905)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3173)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2998)

def c3321 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)}

def t3321 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3321 : Sem (PHP 5 4) (OrbitCatalog reps) t3321 c3321 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04123, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3322 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)}

def t3322 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3322 : Sem (PHP 5 4) (OrbitCatalog reps) t3322 c3322 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3323 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)}

def t3323 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3323 : Sem (PHP 5 4) (OrbitCatalog reps) t3323 c3323 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3324 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)}

def t3324 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3324 : Sem (PHP 5 4) (OrbitCatalog reps) t3324 c3324 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04213, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3325 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)}

def t3325 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3325 : Sem (PHP 5 4) (OrbitCatalog reps) t3325 c3325 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3326 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,2),true)}

def t3326 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3326 : Sem (PHP 5 4) (OrbitCatalog reps) t3326 c3326 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((3,0),true),((3,1),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24103, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3327 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),true),((3,1),true),((3,2),true)}

def t3327 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3327 : Sem (PHP 5 4) (OrbitCatalog reps) t3327 c3327 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_3012 (by decide +kernel) (by decide +kernel) n2901)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n3169)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n2994)

def c3328 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((3,2),true)}

def t3328 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3328 : Sem (PHP 5 4) (OrbitCatalog reps) t3328 c3328 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3054)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3204)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3068)

def c3329 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),false),((3,1),true),((3,2),true)}

def t3329 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3329 : Sem (PHP 5 4) (OrbitCatalog reps) t3329 c3329 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3055)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3205)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3069)

def c3330 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),false),((3,1),true),((3,2),true)}

def t3330 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3330 : Sem (PHP 5 4) (OrbitCatalog reps) t3330 c3330 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3056)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3206)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3070)

def c3331 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),false),((3,1),true),((3,2),true)}

def t3331 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3331 : Sem (PHP 5 4) (OrbitCatalog reps) t3331 c3331 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3057)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3207)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3071)

def c3332 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true)}

def t3332 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3332 : Sem (PHP 5 4) (OrbitCatalog reps) t3332 c3332 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3058)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3208)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3072)

def c3333 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true)}

def t3333 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3333 : Sem (PHP 5 4) (OrbitCatalog reps) t3333 c3333 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3059)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3209)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3073)

def c3334 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true)}

def t3334 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3334 : Sem (PHP 5 4) (OrbitCatalog reps) t3334 c3334 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3060)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3210)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3074)

def c3335 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true)}

def t3335 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3335 : Sem (PHP 5 4) (OrbitCatalog reps) t3335 c3335 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3336 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true)}

def t3336 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3336 : Sem (PHP 5 4) (OrbitCatalog reps) t3336 c3336 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3337 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true)}

def t3337 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3337 : Sem (PHP 5 4) (OrbitCatalog reps) t3337 c3337 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3338 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true)}

def t3338 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3338 : Sem (PHP 5 4) (OrbitCatalog reps) t3338 c3338 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04213, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3339 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true)}

def t3339 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3339 : Sem (PHP 5 4) (OrbitCatalog reps) t3339 c3339 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24013, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3340 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),false),((3,1),true),((3,2),true)}

def t3340 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3340 : Sem (PHP 5 4) (OrbitCatalog reps) t3340 c3340 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24103, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3341 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,2),true),((3,1),false),((3,2),true)}

def t3341 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3341 : Sem (PHP 5 4) (OrbitCatalog reps) t3341 c3341 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3102 (by decide +kernel) (by decide +kernel) n3031)
  · exact (sem_grid_rename reps p5_01324 p4_3102 (by decide +kernel) (by decide +kernel) n3198)
  · exact (sem_grid_rename reps p5_01423 p4_3102 (by decide +kernel) (by decide +kernel) n3047)

def c3342 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),false),((2,2),true),((3,1),false),((3,2),true)}

def t3342 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3342 : Sem (PHP 5 4) (OrbitCatalog reps) t3342 c3342 := by
  apply sem_subhit (M := {((1,2),true),((2,0),false),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04132, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3343 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),false),((2,2),true),((3,1),false),((3,2),true)}

def t3343 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3343 : Sem (PHP 5 4) (OrbitCatalog reps) t3343 c3343 := by
  apply sem_subhit (M := {((0,2),true),((2,0),false),((3,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14032, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3344 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),false),((3,2),true)}

def t3344 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3344 : Sem (PHP 5 4) (OrbitCatalog reps) t3344 c3344 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3082)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3218)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n3083)

def c3345 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),false),((3,1),false),((3,2),true)}

def t3345 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3345 : Sem (PHP 5 4) (OrbitCatalog reps) t3345 c3345 := by
  apply sem_subhit (M := {((2,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01423, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3346 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),false),((3,1),false),((3,2),true)}

def t3346 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3346 : Sem (PHP 5 4) (OrbitCatalog reps) t3346 c3346 := by
  apply sem_subhit (M := {((1,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_02413, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3347 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),false),((3,1),false),((3,2),true)}

def t3347 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3347 : Sem (PHP 5 4) (OrbitCatalog reps) t3347 c3347 := by
  apply sem_subhit (M := {((0,2),true),((3,0),false),((3,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_12403, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3348 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,1),false),((3,2),false)}

def t3348 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3348 : Sem (PHP 5 4) (OrbitCatalog reps) t3348 c3348 := by
  apply sem_subhit (M := {((1,0),false),((2,1),false),((3,2),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3349 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((3,2),false)}

def t3349 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3349 : Sem (PHP 5 4) (OrbitCatalog reps) t3349 c3349 := by
  apply sem_subhit (M := {((2,0),false),((2,1),false),((3,2),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3350 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),false),((3,2),false)}

def t3350 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3350 : Sem (PHP 5 4) (OrbitCatalog reps) t3350 c3350 := by
  apply sem_subhit (M := {((3,0),false),((3,1),false),((3,2),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_01243, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3351 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,3),true)}

def t3351 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3351 : Sem (PHP 5 4) (OrbitCatalog reps) t3351 c3351 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n2822)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3090)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n2915)

def c3352 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true),((2,2),true),((3,3),true)}

def t3352 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3352 : Sem (PHP 5 4) (OrbitCatalog reps) t3352 c3352 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3011)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n3186)
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n3019)

def c3353 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((3,3),true)}

def t3353 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3353 : Sem (PHP 5 4) (OrbitCatalog reps) t3353 c3353 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n2835)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3103)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2928)

def c3354 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,2),true),((3,3),true)}

def t3354 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3354 : Sem (PHP 5 4) (OrbitCatalog reps) t3354 c3354 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n2847)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n3115)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2940)

def c3355 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,3),true)}

def t3355 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3355 : Sem (PHP 5 4) (OrbitCatalog reps) t3355 c3355 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n2859)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n3127)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2952)

def c3356 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,2),true),((3,3),true)}

def t3356 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3356 : Sem (PHP 5 4) (OrbitCatalog reps) t3356 c3356 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3032)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3199)
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3048)

def c3357 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((2,2),true),((3,3),true)}

def t3357 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3357 : Sem (PHP 5 4) (OrbitCatalog reps) t3357 c3357 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3033)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n3200)
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n3049)

def c3358 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),false),((2,2),true),((3,3),true)}

def t3358 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3358 : Sem (PHP 5 4) (OrbitCatalog reps) t3358 c3358 := by
  apply sem_subhit (M := {((0,0),false),((1,1),false),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3359 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((2,2),true),((3,3),true)}

def t3359 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2),(4,3)]

theorem n3359 : Sem (PHP 5 4) (OrbitCatalog reps) t3359 c3359 := by
  apply sem_subhit (M := {((1,0),false),((1,1),false),((2,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_3012, by decide +kernel⟩
  · decide +kernel

#print axioms n3359

end RUPResearch.KernelCoverage

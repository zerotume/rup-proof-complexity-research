import KernelCoverageNode23

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c2976 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2976 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2976 : Sem (PHP 5 4) (OrbitCatalog reps) t2976 c2976 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3120 (by decide +kernel) (by decide +kernel) n2320)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2730)
  · exact (sem_grid_rename reps p5_20314 p4_3012 (by decide +kernel) (by decide +kernel) n2606)

def c2977 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2977 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2977 : Sem (PHP 5 4) (OrbitCatalog reps) t2977 c2977 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3021 (by decide +kernel) (by decide +kernel) n2437)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2731)
  · exact (sem_grid_rename reps p5_20314 p4_3012 (by decide +kernel) (by decide +kernel) n2611)

def c2978 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2978 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2978 : Sem (PHP 5 4) (OrbitCatalog reps) t2978 c2978 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20413 p4_3120 (by decide +kernel) (by decide +kernel) n2280)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2729)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n2596)

def c2979 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2979 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2979 : Sem (PHP 5 4) (OrbitCatalog reps) t2979 c2979 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3201 (by decide +kernel) (by decide +kernel) n2444)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2732)
  · exact (sem_grid_rename reps p5_20314 p4_3102 (by decide +kernel) (by decide +kernel) n2615)

def c2980 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2980 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2980 : Sem (PHP 5 4) (OrbitCatalog reps) t2980 c2980 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3120 (by decide +kernel) (by decide +kernel) n2274)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2733)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n2597)

def c2981 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2981 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2981 : Sem (PHP 5 4) (OrbitCatalog reps) t2981 c2981 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3120 (by decide +kernel) (by decide +kernel) n2369)
  · exact (sem_grid_rename reps p5_02314 p4_2013 (by decide +kernel) (by decide +kernel) n2747)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2626)

def c2982 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2982 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2982 : Sem (PHP 5 4) (OrbitCatalog reps) t2982 c2982 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3120 (by decide +kernel) (by decide +kernel) n2387)
  · exact (sem_grid_rename reps p5_02314 p4_2013 (by decide +kernel) (by decide +kernel) n2750)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2633)

def c2983 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2983 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2983 : Sem (PHP 5 4) (OrbitCatalog reps) t2983 c2983 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3120 (by decide +kernel) (by decide +kernel) n2371)
  · exact (sem_grid_rename reps p5_02314 p4_2013 (by decide +kernel) (by decide +kernel) n2748)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2627)

def c2984 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2984 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2984 : Sem (PHP 5 4) (OrbitCatalog reps) t2984 c2984 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_42301 p4_3120 (by decide +kernel) (by decide +kernel) n2480)
  · exact (sem_grid_rename reps p5_02314 p4_2013 (by decide +kernel) (by decide +kernel) n2751)
  · exact (sem_grid_rename reps p5_02314 p4_2013 (by decide +kernel) (by decide +kernel) n2634)

def c2985 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2985 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2985 : Sem (PHP 5 4) (OrbitCatalog reps) t2985 c2985 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13402 p4_3120 (by decide +kernel) (by decide +kernel) n2374)
  · exact (sem_grid_rename reps p5_02314 p4_2013 (by decide +kernel) (by decide +kernel) n2749)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2628)

def c2986 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2986 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2986 : Sem (PHP 5 4) (OrbitCatalog reps) t2986 c2986 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_42301 p4_3210 (by decide +kernel) (by decide +kernel) n2482)
  · exact (sem_grid_rename reps p5_02314 p4_2013 (by decide +kernel) (by decide +kernel) n2752)
  · exact (sem_grid_rename reps p5_02314 p4_2013 (by decide +kernel) (by decide +kernel) n2635)

def c2987 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2987 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2987 : Sem (PHP 5 4) (OrbitCatalog reps) t2987 c2987 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3120 (by decide +kernel) (by decide +kernel) n2370)
  · exact (sem_grid_rename reps p5_02314 p4_2013 (by decide +kernel) (by decide +kernel) n2753)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2629)

def c2988 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2988 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2988 : Sem (PHP 5 4) (OrbitCatalog reps) t2988 c2988 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3120 (by decide +kernel) (by decide +kernel) n2400)
  · exact (sem_grid_rename reps p5_12304 p4_2013 (by decide +kernel) (by decide +kernel) n2759)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2639)

def c2989 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2989 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2989 : Sem (PHP 5 4) (OrbitCatalog reps) t2989 c2989 := by
  apply sem_subhit (M := {((2,0),false),((3,1),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2990 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2990 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2990 : Sem (PHP 5 4) (OrbitCatalog reps) t2990 c2990 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3120 (by decide +kernel) (by decide +kernel) n2372)
  · exact (sem_grid_rename reps p5_23014 p4_2013 (by decide +kernel) (by decide +kernel) n2754)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2630)

def c2991 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,3),true),((4,3),true)}

def t2991 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2991 : Sem (PHP 5 4) (OrbitCatalog reps) t2991 c2991 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3021 (by decide +kernel) (by decide +kernel) n2502)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2761)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2641)

def c2992 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),true)}

def t2992 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2992 : Sem (PHP 5 4) (OrbitCatalog reps) t2992 c2992 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3021 (by decide +kernel) (by decide +kernel) n2503)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2762)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2642)

def c2993 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),true)}

def t2993 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2993 : Sem (PHP 5 4) (OrbitCatalog reps) t2993 c2993 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03142 p4_3021 (by decide +kernel) (by decide +kernel) n2511)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2763)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2645)

def c2994 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),true)}

def t2994 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2994 : Sem (PHP 5 4) (OrbitCatalog reps) t2994 c2994 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_3021 (by decide +kernel) (by decide +kernel) n2512)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n2764)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n2646)

def c2995 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),true)}

def t2995 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2995 : Sem (PHP 5 4) (OrbitCatalog reps) t2995 c2995 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3021 (by decide +kernel) (by decide +kernel) n2504)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2765)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2643)

def c2996 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),true)}

def t2996 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2996 : Sem (PHP 5 4) (OrbitCatalog reps) t2996 c2996 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_3021 (by decide +kernel) (by decide +kernel) n2513)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2766)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n2647)

def c2997 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),true)}

def t2997 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2997 : Sem (PHP 5 4) (OrbitCatalog reps) t2997 c2997 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3021 (by decide +kernel) (by decide +kernel) n2505)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2767)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2644)

def c2998 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),true)}

def t2998 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2998 : Sem (PHP 5 4) (OrbitCatalog reps) t2998 c2998 := by
  apply sem_subhit (M := {((2,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01423, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2999 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,3),true)}

def t2999 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2999 : Sem (PHP 5 4) (OrbitCatalog reps) t2999 c2999 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3120 (by decide +kernel) (by decide +kernel) n2282)
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n2734)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2598)

def c3000 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,3),true)}

def t3000 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3000 : Sem (PHP 5 4) (OrbitCatalog reps) t3000 c3000 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3120 (by decide +kernel) (by decide +kernel) n2324)
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n2735)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2607)

def c3001 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,3),true)}

def t3001 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3001 : Sem (PHP 5 4) (OrbitCatalog reps) t3001 c3001 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3021 (by decide +kernel) (by decide +kernel) n2445)
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n2736)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2616)

def c3002 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,3),true)}

def t3002 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3002 : Sem (PHP 5 4) (OrbitCatalog reps) t3002 c3002 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3120 (by decide +kernel) (by decide +kernel) n2283)
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n2737)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2599)

def c3003 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,3),true)}

def t3003 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3003 : Sem (PHP 5 4) (OrbitCatalog reps) t3003 c3003 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3120 (by decide +kernel) (by decide +kernel) n2375)
  · exact (sem_grid_rename reps p5_23014 p4_2013 (by decide +kernel) (by decide +kernel) n2755)
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n2631)

def c3004 : Clause (Fin 5 × Fin 4) := {((4,3),false)}

def t3004 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3004 : Sem (PHP 5 4) (OrbitCatalog reps) t3004 c3004 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2191)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2770)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n2541)

def c3005 : Clause (Fin 5 × Fin 4) := {((2,0),true),((4,3),false)}

def t3005 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3005 : Sem (PHP 5 4) (OrbitCatalog reps) t3005 c3005 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n2206)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2771)
  · exact (sem_grid_rename reps p5_01342 p4_3012 (by decide +kernel) (by decide +kernel) n2542)

def c3006 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((4,3),false)}

def t3006 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3006 : Sem (PHP 5 4) (OrbitCatalog reps) t3006 c3006 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3012 (by decide +kernel) (by decide +kernel) n2218)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2774)
  · exact (sem_grid_rename reps p5_02341 p4_3012 (by decide +kernel) (by decide +kernel) n2545)

def c3007 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((4,3),false)}

def t3007 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3007 : Sem (PHP 5 4) (OrbitCatalog reps) t3007 c3007 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3012 (by decide +kernel) (by decide +kernel) n2226)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2776)
  · exact (sem_grid_rename reps p5_12340 p4_3012 (by decide +kernel) (by decide +kernel) n2547)

def c3008 : Clause (Fin 5 × Fin 4) := {((2,0),false),((4,3),false)}

def t3008 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3008 : Sem (PHP 5 4) (OrbitCatalog reps) t3008 c3008 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2768)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2777)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2769)

def c3009 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((4,3),false)}

def t3009 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3009 : Sem (PHP 5 4) (OrbitCatalog reps) t3009 c3009 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n2207)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n2772)
  · exact (sem_grid_rename reps p5_03142 p4_3012 (by decide +kernel) (by decide +kernel) n2543)

def c3010 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((4,3),false)}

def t3010 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3010 : Sem (PHP 5 4) (OrbitCatalog reps) t3010 c3010 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n2219)
  · exact (sem_grid_rename reps p5_12034 p4_2013 (by decide +kernel) (by decide +kernel) n2775)
  · exact (sem_grid_rename reps p5_23041 p4_3012 (by decide +kernel) (by decide +kernel) n2546)

def c3011 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((4,3),false)}

def t3011 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3011 : Sem (PHP 5 4) (OrbitCatalog reps) t3011 c3011 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n2208)
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n2773)
  · exact (sem_grid_rename reps p5_30142 p4_3012 (by decide +kernel) (by decide +kernel) n2544)

def c3012 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,3),false)}

def t3012 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3012 : Sem (PHP 5 4) (OrbitCatalog reps) t3012 c3012 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3012 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3013 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,3),true),((4,3),false)}

def t3013 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3013 : Sem (PHP 5 4) (OrbitCatalog reps) t3013 c3013 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3013 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3014 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,3),true),((4,3),false)}

def t3014 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3014 : Sem (PHP 5 4) (OrbitCatalog reps) t3014 c3014 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3014 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3015 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,3),true),((4,3),false)}

def t3015 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3015 : Sem (PHP 5 4) (OrbitCatalog reps) t3015 c3015 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3015 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3016 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,3),true),((4,3),false)}

def t3016 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3016 : Sem (PHP 5 4) (OrbitCatalog reps) t3016 c3016 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3016 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3017 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,3),true),((4,3),false)}

def t3017 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3017 : Sem (PHP 5 4) (OrbitCatalog reps) t3017 c3017 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3017 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3018 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,3),true),((4,3),false)}

def t3018 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3018 : Sem (PHP 5 4) (OrbitCatalog reps) t3018 c3018 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3018 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3019 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,3),true),((4,3),false)}

def t3019 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3019 : Sem (PHP 5 4) (OrbitCatalog reps) t3019 c3019 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3019 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3020 : Clause (Fin 5 × Fin 4) := {((4,0),true),((4,3),false)}

def t3020 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3020 : Sem (PHP 5 4) (OrbitCatalog reps) t3020 c3020 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2408)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2778)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2648)

def c3021 : Clause (Fin 5 × Fin 4) := {((2,0),true),((4,0),true),((4,3),false)}

def t3021 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3021 : Sem (PHP 5 4) (OrbitCatalog reps) t3021 c3021 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n2416)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2779)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2656)

def c3022 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((4,0),true),((4,3),false)}

def t3022 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3022 : Sem (PHP 5 4) (OrbitCatalog reps) t3022 c3022 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3120 (by decide +kernel) (by decide +kernel) n2420)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2780)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2660)

def c3023 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((4,0),true),((4,3),false)}

def t3023 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3023 : Sem (PHP 5 4) (OrbitCatalog reps) t3023 c3023 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n2422)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2781)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2662)

def c3024 : Clause (Fin 5 × Fin 4) := {((2,1),true),((4,0),true),((4,3),false)}

def t3024 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3024 : Sem (PHP 5 4) (OrbitCatalog reps) t3024 c3024 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2409)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2782)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2649)

def c3025 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((4,0),true),((4,3),false)}

def t3025 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3025 : Sem (PHP 5 4) (OrbitCatalog reps) t3025 c3025 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3120 (by decide +kernel) (by decide +kernel) n2417)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2783)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n2657)

def c3026 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((4,0),true),((4,3),false)}

def t3026 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3026 : Sem (PHP 5 4) (OrbitCatalog reps) t3026 c3026 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3120 (by decide +kernel) (by decide +kernel) n2421)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2784)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n2661)

def c3027 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((4,0),true),((4,3),false)}

def t3027 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3027 : Sem (PHP 5 4) (OrbitCatalog reps) t3027 c3027 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2410)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2785)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2650)

def c3028 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((4,0),true),((4,3),false)}

def t3028 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3028 : Sem (PHP 5 4) (OrbitCatalog reps) t3028 c3028 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3120 (by decide +kernel) (by decide +kernel) n2418)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2786)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n2658)

def c3029 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((4,0),true),((4,3),false)}

def t3029 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3029 : Sem (PHP 5 4) (OrbitCatalog reps) t3029 c3029 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2411)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2787)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2651)

def c3030 : Clause (Fin 5 × Fin 4) := {((2,1),false),((4,0),true),((4,3),false)}

def t3030 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3030 : Sem (PHP 5 4) (OrbitCatalog reps) t3030 c3030 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2412)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2788)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2652)

def c3031 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((4,0),true),((4,3),false)}

def t3031 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3031 : Sem (PHP 5 4) (OrbitCatalog reps) t3031 c3031 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n2540)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2789)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2663)

def c3032 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((4,0),true),((4,3),false)}

def t3032 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3032 : Sem (PHP 5 4) (OrbitCatalog reps) t3032 c3032 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2413)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2790)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2653)

def c3033 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((4,0),true),((4,3),false)}

def t3033 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3033 : Sem (PHP 5 4) (OrbitCatalog reps) t3033 c3033 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3120 (by decide +kernel) (by decide +kernel) n2419)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2791)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n2659)

def c3034 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((4,0),true),((4,3),false)}

def t3034 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3034 : Sem (PHP 5 4) (OrbitCatalog reps) t3034 c3034 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2414)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2792)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2654)

def c3035 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((4,0),true),((4,3),false)}

def t3035 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3035 : Sem (PHP 5 4) (OrbitCatalog reps) t3035 c3035 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2415)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2793)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2655)

def c3036 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),true),((4,3),false)}

def t3036 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3036 : Sem (PHP 5 4) (OrbitCatalog reps) t3036 c3036 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3036 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3037 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,3),true),((4,0),true),((4,3),false)}

def t3037 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3037 : Sem (PHP 5 4) (OrbitCatalog reps) t3037 c3037 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3037 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3038 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,3),true),((4,0),true),((4,3),false)}

def t3038 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3038 : Sem (PHP 5 4) (OrbitCatalog reps) t3038 c3038 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3038 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3039 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,3),true),((4,0),true),((4,3),false)}

def t3039 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3039 : Sem (PHP 5 4) (OrbitCatalog reps) t3039 c3039 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3039 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3040 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,3),true),((4,0),true),((4,3),false)}

def t3040 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3040 : Sem (PHP 5 4) (OrbitCatalog reps) t3040 c3040 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3040 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3041 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,3),true),((4,0),true),((4,3),false)}

def t3041 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3041 : Sem (PHP 5 4) (OrbitCatalog reps) t3041 c3041 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3041 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3042 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,3),true),((4,0),true),((4,3),false)}

def t3042 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3042 : Sem (PHP 5 4) (OrbitCatalog reps) t3042 c3042 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3042 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3043 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,3),true),((4,0),true),((4,3),false)}

def t3043 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3043 : Sem (PHP 5 4) (OrbitCatalog reps) t3043 c3043 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3043 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3044 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,3),true),((4,0),true),((4,3),false)}

def t3044 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3044 : Sem (PHP 5 4) (OrbitCatalog reps) t3044 c3044 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3044 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3045 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,3),true),((4,0),true),((4,3),false)}

def t3045 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3045 : Sem (PHP 5 4) (OrbitCatalog reps) t3045 c3045 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3045 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3046 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,3),true),((4,0),true),((4,3),false)}

def t3046 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3046 : Sem (PHP 5 4) (OrbitCatalog reps) t3046 c3046 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3046 ((3,3),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3047 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((3,3),true),((4,0),true),((4,3),false)}

def t3047 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3047 : Sem (PHP 5 4) (OrbitCatalog reps) t3047 c3047 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3047 ((3,3),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3048 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),false)}

def t3048 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3048 : Sem (PHP 5 4) (OrbitCatalog reps) t3048 c3048 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3048 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3049 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),false)}

def t3049 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3049 : Sem (PHP 5 4) (OrbitCatalog reps) t3049 c3049 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3049 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3050 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),false)}

def t3050 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3050 : Sem (PHP 5 4) (OrbitCatalog reps) t3050 c3050 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3050 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3051 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),false)}

def t3051 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3051 : Sem (PHP 5 4) (OrbitCatalog reps) t3051 c3051 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3051 ((3,3),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3052 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,3),false)}

def t3052 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3052 : Sem (PHP 5 4) (OrbitCatalog reps) t3052 c3052 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2794)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2796)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2795)

def c3053 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),false),((4,3),false)}

def t3053 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3053 : Sem (PHP 5 4) (OrbitCatalog reps) t3053 c3053 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3053 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3054 : Clause (Fin 5 × Fin 4) := {((4,0),true),((4,1),true),((4,3),false)}

def t3054 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3054 : Sem (PHP 5 4) (OrbitCatalog reps) t3054 c3054 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2526)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2797)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2664)

def c3055 : Clause (Fin 5 × Fin 4) := {((2,0),true),((4,0),true),((4,1),true),((4,3),false)}

def t3055 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3055 : Sem (PHP 5 4) (OrbitCatalog reps) t3055 c3055 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n2530)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2798)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2668)

def c3056 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((4,0),true),((4,1),true),((4,3),false)}

def t3056 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3056 : Sem (PHP 5 4) (OrbitCatalog reps) t3056 c3056 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3120 (by decide +kernel) (by decide +kernel) n2535)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2800)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2673)

def c3057 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((4,0),true),((4,1),true),((4,3),false)}

def t3057 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3057 : Sem (PHP 5 4) (OrbitCatalog reps) t3057 c3057 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n2538)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2802)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2676)

def c3058 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((4,0),true),((4,1),true),((4,3),false)}

def t3058 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3058 : Sem (PHP 5 4) (OrbitCatalog reps) t3058 c3058 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3120 (by decide +kernel) (by decide +kernel) n2531)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n2799)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n2669)

def c3059 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((4,0),true),((4,1),true),((4,3),false)}

def t3059 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3059 : Sem (PHP 5 4) (OrbitCatalog reps) t3059 c3059 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3120 (by decide +kernel) (by decide +kernel) n2536)
  · exact (sem_grid_rename reps p5_12034 p4_1023 (by decide +kernel) (by decide +kernel) n2801)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n2674)

def c3060 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((4,0),true),((4,1),true),((4,3),false)}

def t3060 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3060 : Sem (PHP 5 4) (OrbitCatalog reps) t3060 c3060 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n2539)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2803)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2677)

def c3061 : Clause (Fin 5 × Fin 4) := {((2,2),true),((4,0),true),((4,1),true),((4,3),false)}

def t3061 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3061 : Sem (PHP 5 4) (OrbitCatalog reps) t3061 c3061 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2527)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2804)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2665)

def c3062 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((4,0),true),((4,1),true),((4,3),false)}

def t3062 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3062 : Sem (PHP 5 4) (OrbitCatalog reps) t3062 c3062 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3120 (by decide +kernel) (by decide +kernel) n2532)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2805)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n2670)

def c3063 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((4,0),true),((4,1),true),((4,3),false)}

def t3063 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3063 : Sem (PHP 5 4) (OrbitCatalog reps) t3063 c3063 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3120 (by decide +kernel) (by decide +kernel) n2537)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2807)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n2675)

def c3064 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((4,0),true),((4,1),true),((4,3),false)}

def t3064 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3064 : Sem (PHP 5 4) (OrbitCatalog reps) t3064 c3064 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3120 (by decide +kernel) (by decide +kernel) n2533)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2806)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n2671)

def c3065 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((4,0),true),((4,1),true),((4,3),false)}

def t3065 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3065 : Sem (PHP 5 4) (OrbitCatalog reps) t3065 c3065 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2528)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2808)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2666)

def c3066 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((4,0),true),((4,1),true),((4,3),false)}

def t3066 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3066 : Sem (PHP 5 4) (OrbitCatalog reps) t3066 c3066 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3120 (by decide +kernel) (by decide +kernel) n2534)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2809)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n2672)

def c3067 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((4,0),true),((4,1),true),((4,3),false)}

def t3067 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3067 : Sem (PHP 5 4) (OrbitCatalog reps) t3067 c3067 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n2529)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2810)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2667)

def c3068 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3068 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3068 : Sem (PHP 5 4) (OrbitCatalog reps) t3068 c3068 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3068 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3069 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3069 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3069 : Sem (PHP 5 4) (OrbitCatalog reps) t3069 c3069 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3069 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3070 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3070 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3070 : Sem (PHP 5 4) (OrbitCatalog reps) t3070 c3070 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3070 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3071 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3071 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3071 : Sem (PHP 5 4) (OrbitCatalog reps) t3071 c3071 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3071 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3072 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3072 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3072 : Sem (PHP 5 4) (OrbitCatalog reps) t3072 c3072 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3072 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3073 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3073 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3073 : Sem (PHP 5 4) (OrbitCatalog reps) t3073 c3073 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3073 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3074 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3074 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3074 : Sem (PHP 5 4) (OrbitCatalog reps) t3074 c3074 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3074 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3075 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3075 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3075 : Sem (PHP 5 4) (OrbitCatalog reps) t3075 c3075 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3075 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3076 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3076 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3076 : Sem (PHP 5 4) (OrbitCatalog reps) t3076 c3076 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3076 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3077 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3077 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3077 : Sem (PHP 5 4) (OrbitCatalog reps) t3077 c3077 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3077 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3078 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3078 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3078 : Sem (PHP 5 4) (OrbitCatalog reps) t3078 c3078 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3078 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3079 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3079 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3079 : Sem (PHP 5 4) (OrbitCatalog reps) t3079 c3079 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3079 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3080 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3080 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3080 : Sem (PHP 5 4) (OrbitCatalog reps) t3080 c3080 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3080 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3081 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,3),true),((4,0),true),((4,1),true),((4,3),false)}

def t3081 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3081 : Sem (PHP 5 4) (OrbitCatalog reps) t3081 c3081 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3081 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3082 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),true),((4,3),false)}

def t3082 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3082 : Sem (PHP 5 4) (OrbitCatalog reps) t3082 c3082 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2811)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2813)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2812)

def c3083 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),false),((4,1),true),((4,3),false)}

def t3083 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3083 : Sem (PHP 5 4) (OrbitCatalog reps) t3083 c3083 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3083 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3084 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),true),((4,2),true),((4,3),false)}

def t3084 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3084 : Sem (PHP 5 4) (OrbitCatalog reps) t3084 c3084 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2814)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2816)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2815)

def c3085 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),false),((4,1),true),((4,2),true),((4,3),false)}

def t3085 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n3085 : Sem (PHP 5 4) (OrbitCatalog reps) t3085 c3085 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3085 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3086 : Clause (Fin 5 × Fin 4) := {((4,3),false)}

def t3086 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3086 : Sem (PHP 5 4) (OrbitCatalog reps) t3086 c3086 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2192)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2817)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2678)

def c3087 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,3),false)}

def t3087 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3087 : Sem (PHP 5 4) (OrbitCatalog reps) t3087 c3087 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3087 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3088 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,3),true),((4,3),false)}

def t3088 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3088 : Sem (PHP 5 4) (OrbitCatalog reps) t3088 c3088 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3088 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3089 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,3),true),((4,3),false)}

def t3089 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3089 : Sem (PHP 5 4) (OrbitCatalog reps) t3089 c3089 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3089 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3090 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,3),true),((4,3),false)}

def t3090 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3090 : Sem (PHP 5 4) (OrbitCatalog reps) t3090 c3090 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3090 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3091 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true),((4,3),false)}

def t3091 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3091 : Sem (PHP 5 4) (OrbitCatalog reps) t3091 c3091 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3091 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3092 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,3),true),((4,3),false)}

def t3092 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3092 : Sem (PHP 5 4) (OrbitCatalog reps) t3092 c3092 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3092 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3093 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),true),((3,3),true),((4,3),false)}

def t3093 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3093 : Sem (PHP 5 4) (OrbitCatalog reps) t3093 c3093 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3093 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3094 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,3),true),((4,3),false)}

def t3094 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3094 : Sem (PHP 5 4) (OrbitCatalog reps) t3094 c3094 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3094 ((2,3),true) [({((2,3),false),((4,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3095 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true),((4,3),false)}

def t3095 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3095 : Sem (PHP 5 4) (OrbitCatalog reps) t3095 c3095 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3095 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3096 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,3),true),((4,3),false)}

def t3096 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3096 : Sem (PHP 5 4) (OrbitCatalog reps) t3096 c3096 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3096 ((1,3),true) [({((1,3),false),((4,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3097 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,3),true),((4,3),false)}

def t3097 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3097 : Sem (PHP 5 4) (OrbitCatalog reps) t3097 c3097 := by
  apply sem_redundant (l := ((0,3),true)) (by decide +kernel)
  exact php_redundant_trace c3097 ((0,3),true) [({((0,3),false),((4,3),false)},((0,3),false))] (by decide +kernel) (by decide +kernel)

def c3098 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,3),true),((4,3),false)}

def t3098 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3098 : Sem (PHP 5 4) (OrbitCatalog reps) t3098 c3098 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3098 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3099 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),true),((3,3),true),((4,3),false)}

def t3099 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3099 : Sem (PHP 5 4) (OrbitCatalog reps) t3099 c3099 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3099 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3100 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),true),((3,3),true),((4,3),false)}

def t3100 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3100 : Sem (PHP 5 4) (OrbitCatalog reps) t3100 c3100 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3100 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3101 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),true),((3,3),true),((4,3),false)}

def t3101 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3101 : Sem (PHP 5 4) (OrbitCatalog reps) t3101 c3101 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3101 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c3102 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),true),((3,3),true),((4,3),false)}

def t3102 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3102 : Sem (PHP 5 4) (OrbitCatalog reps) t3102 c3102 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01342, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3103 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),false)}

def t3103 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n3103 : Sem (PHP 5 4) (OrbitCatalog reps) t3103 c3103 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c3103 ((3,3),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

#print axioms n3103

end RUPResearch.KernelCoverage

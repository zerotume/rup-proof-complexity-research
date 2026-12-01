import KernelCoverageNode22

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c2848 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t2848 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2848 : Sem (PHP 5 4) (OrbitCatalog reps) t2848 c2848 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3120 (by decide +kernel) (by decide +kernel) n2254)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2334)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2325)

def c2849 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t2849 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2849 : Sem (PHP 5 4) (OrbitCatalog reps) t2849 c2849 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n2256)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2335)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2326)

def c2850 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t2850 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2850 : Sem (PHP 5 4) (OrbitCatalog reps) t2850 c2850 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n2259)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2336)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2327)

def c2851 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2851 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2851 : Sem (PHP 5 4) (OrbitCatalog reps) t2851 c2851 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3120 (by decide +kernel) (by decide +kernel) n2233)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2343)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2338)

def c2852 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2852 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2852 : Sem (PHP 5 4) (OrbitCatalog reps) t2852 c2852 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32014 p4_3120 (by decide +kernel) (by decide +kernel) n2306)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2344)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2339)

def c2853 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2853 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2853 : Sem (PHP 5 4) (OrbitCatalog reps) t2853 c2853 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3120 (by decide +kernel) (by decide +kernel) n2237)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2345)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2340)

def c2854 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2854 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2854 : Sem (PHP 5 4) (OrbitCatalog reps) t2854 c2854 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3120 (by decide +kernel) (by decide +kernel) n2255)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2346)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2342)

def c2855 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t2855 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2855 : Sem (PHP 5 4) (OrbitCatalog reps) t2855 c2855 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3120 (by decide +kernel) (by decide +kernel) n2234)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2348)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2347)

def c2856 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2856 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2856 : Sem (PHP 5 4) (OrbitCatalog reps) t2856 c2856 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2349)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2377)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2363)

def c2857 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2857 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2857 : Sem (PHP 5 4) (OrbitCatalog reps) t2857 c2857 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2352)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2378)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2366)

def c2858 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2858 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2858 : Sem (PHP 5 4) (OrbitCatalog reps) t2858 c2858 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2354)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2379)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2368)

def c2859 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2859 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2859 : Sem (PHP 5 4) (OrbitCatalog reps) t2859 c2859 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2359)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2380)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2373)

def c2860 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2860 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2860 : Sem (PHP 5 4) (OrbitCatalog reps) t2860 c2860 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2362)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2381)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2376)

def c2861 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2861 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2861 : Sem (PHP 5 4) (OrbitCatalog reps) t2861 c2861 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n2350)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2388)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2384)

def c2862 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2862 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2862 : Sem (PHP 5 4) (OrbitCatalog reps) t2862 c2862 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2382)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2389)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2385)

def c2863 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2863 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2863 : Sem (PHP 5 4) (OrbitCatalog reps) t2863 c2863 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3120 (by decide +kernel) (by decide +kernel) n2353)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2390)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2386)

def c2864 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2864 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2864 : Sem (PHP 5 4) (OrbitCatalog reps) t2864 c2864 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3120 (by decide +kernel) (by decide +kernel) n2351)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2392)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2391)

def c2865 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2865 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2865 : Sem (PHP 5 4) (OrbitCatalog reps) t2865 c2865 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2393)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2401)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2397)

def c2866 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2866 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2866 : Sem (PHP 5 4) (OrbitCatalog reps) t2866 c2866 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2395)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2402)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2399)

def c2867 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2867 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2867 : Sem (PHP 5 4) (OrbitCatalog reps) t2867 c2867 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3120 (by decide +kernel) (by decide +kernel) n2394)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2404)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2403)

def c2868 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2868 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2868 : Sem (PHP 5 4) (OrbitCatalog reps) t2868 c2868 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2405)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2407)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2406)

def c2869 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2869 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2869 : Sem (PHP 5 4) (OrbitCatalog reps) t2869 c2869 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3120 (by decide +kernel) (by decide +kernel) n2241)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2449)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2432)

def c2870 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2870 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2870 : Sem (PHP 5 4) (OrbitCatalog reps) t2870 c2870 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03241 p4_3120 (by decide +kernel) (by decide +kernel) n2308)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2450)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2433)

def c2871 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2871 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2871 : Sem (PHP 5 4) (OrbitCatalog reps) t2871 c2871 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23140 p4_3120 (by decide +kernel) (by decide +kernel) n2337)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2452)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2435)

def c2872 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2872 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2872 : Sem (PHP 5 4) (OrbitCatalog reps) t2872 c2872 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30241 p4_3120 (by decide +kernel) (by decide +kernel) n2310)
  · exact (sem_grid_rename reps p5_10243 p4_1023 (by decide +kernel) (by decide +kernel) n2451)
  · exact (sem_grid_rename reps p5_10243 p4_1023 (by decide +kernel) (by decide +kernel) n2434)

def c2873 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2873 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2873 : Sem (PHP 5 4) (OrbitCatalog reps) t2873 c2873 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2423)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2453)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2436)

def c2874 : Clause (Fin 5 × Fin 4) := {((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2874 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2874 : Sem (PHP 5 4) (OrbitCatalog reps) t2874 c2874 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3120 (by decide +kernel) (by decide +kernel) n2248)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2454)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2438)

def c2875 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2875 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2875 : Sem (PHP 5 4) (OrbitCatalog reps) t2875 c2875 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31240 p4_3120 (by decide +kernel) (by decide +kernel) n2311)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2455)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2439)

def c2876 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2876 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2876 : Sem (PHP 5 4) (OrbitCatalog reps) t2876 c2876 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2425)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2456)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2440)

def c2877 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2877 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2877 : Sem (PHP 5 4) (OrbitCatalog reps) t2877 c2877 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3120 (by decide +kernel) (by decide +kernel) n2250)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2457)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2441)

def c2878 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2878 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2878 : Sem (PHP 5 4) (OrbitCatalog reps) t2878 c2878 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2426)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2458)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2442)

def c2879 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2879 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2879 : Sem (PHP 5 4) (OrbitCatalog reps) t2879 c2879 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03241 p4_3201 (by decide +kernel) (by decide +kernel) n2427)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2459)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2446)

def c2880 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2880 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2880 : Sem (PHP 5 4) (OrbitCatalog reps) t2880 c2880 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2431)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2461)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2448)

def c2881 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2881 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2881 : Sem (PHP 5 4) (OrbitCatalog reps) t2881 c2881 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10243 p4_1023 (by decide +kernel) (by decide +kernel) n2430)
  · exact (sem_grid_rename reps p5_10243 p4_1023 (by decide +kernel) (by decide +kernel) n2460)
  · exact (sem_grid_rename reps p5_10243 p4_1023 (by decide +kernel) (by decide +kernel) n2447)

def c2882 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2882 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2882 : Sem (PHP 5 4) (OrbitCatalog reps) t2882 c2882 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03142 p4_3120 (by decide +kernel) (by decide +kernel) n2242)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2467)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2462)

def c2883 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2883 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2883 : Sem (PHP 5 4) (OrbitCatalog reps) t2883 c2883 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32041 p4_3120 (by decide +kernel) (by decide +kernel) n2309)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2468)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2463)

def c2884 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2884 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2884 : Sem (PHP 5 4) (OrbitCatalog reps) t2884 c2884 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32041 p4_3021 (by decide +kernel) (by decide +kernel) n2424)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2469)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2464)

def c2885 : Clause (Fin 5 × Fin 4) := {((0,2),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2885 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2885 : Sem (PHP 5 4) (OrbitCatalog reps) t2885 c2885 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23041 p4_3120 (by decide +kernel) (by decide +kernel) n2249)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2470)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2465)

def c2886 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2886 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2886 : Sem (PHP 5 4) (OrbitCatalog reps) t2886 c2886 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32041 p4_3201 (by decide +kernel) (by decide +kernel) n2428)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2471)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2466)

def c2887 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2887 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2887 : Sem (PHP 5 4) (OrbitCatalog reps) t2887 c2887 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_3120 (by decide +kernel) (by decide +kernel) n2243)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2473)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n2472)

def c2888 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2888 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2888 : Sem (PHP 5 4) (OrbitCatalog reps) t2888 c2888 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3120 (by decide +kernel) (by decide +kernel) n2355)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2483)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2477)

def c2889 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2889 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2889 : Sem (PHP 5 4) (OrbitCatalog reps) t2889 c2889 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_21340 p4_3120 (by decide +kernel) (by decide +kernel) n2383)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2484)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2478)

def c2890 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2890 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2890 : Sem (PHP 5 4) (OrbitCatalog reps) t2890 c2890 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3120 (by decide +kernel) (by decide +kernel) n2357)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2485)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2479)

def c2891 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2891 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2891 : Sem (PHP 5 4) (OrbitCatalog reps) t2891 c2891 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2475)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2486)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2480)

def c2892 : Clause (Fin 5 × Fin 4) := {((0,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2892 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2892 : Sem (PHP 5 4) (OrbitCatalog reps) t2892 c2892 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3120 (by decide +kernel) (by decide +kernel) n2360)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2487)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2481)

def c2893 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2893 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2893 : Sem (PHP 5 4) (OrbitCatalog reps) t2893 c2893 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2476)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2488)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2482)

def c2894 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2894 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2894 : Sem (PHP 5 4) (OrbitCatalog reps) t2894 c2894 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20341 p4_3120 (by decide +kernel) (by decide +kernel) n2356)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2490)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2489)

def c2895 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t2895 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2895 : Sem (PHP 5 4) (OrbitCatalog reps) t2895 c2895 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3120 (by decide +kernel) (by decide +kernel) n2396)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2492)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2491)

def c2896 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,3),true),((4,1),true),((4,3),true)}

def t2896 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2896 : Sem (PHP 5 4) (OrbitCatalog reps) t2896 c2896 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2493)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2495)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2494)

def c2897 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,3),true)}

def t2897 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2897 : Sem (PHP 5 4) (OrbitCatalog reps) t2897 c2897 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3120 (by decide +kernel) (by decide +kernel) n2358)
  · exact (sem_grid_rename reps p5_03412 p4_1023 (by decide +kernel) (by decide +kernel) n2497)
  · exact (sem_grid_rename reps p5_03412 p4_1023 (by decide +kernel) (by decide +kernel) n2496)

def c2898 : Clause (Fin 5 × Fin 4) := {((4,0),true),((4,1),true),((4,3),true)}

def t2898 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2898 : Sem (PHP 5 4) (OrbitCatalog reps) t2898 c2898 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2498)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2506)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2502)

def c2899 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2899 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2899 : Sem (PHP 5 4) (OrbitCatalog reps) t2899 c2899 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3021 (by decide +kernel) (by decide +kernel) n2499)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2514)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2510)

def c2900 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2900 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2900 : Sem (PHP 5 4) (OrbitCatalog reps) t2900 c2900 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2507)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2515)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2511)

def c2901 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2901 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2901 : Sem (PHP 5 4) (OrbitCatalog reps) t2901 c2901 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2508)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2516)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n2512)

def c2902 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2902 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2902 : Sem (PHP 5 4) (OrbitCatalog reps) t2902 c2902 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3021 (by decide +kernel) (by decide +kernel) n2500)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2519)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2517)

def c2903 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2903 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2903 : Sem (PHP 5 4) (OrbitCatalog reps) t2903 c2903 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32014 p4_3021 (by decide +kernel) (by decide +kernel) n2509)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2520)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2518)

def c2904 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2904 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2904 : Sem (PHP 5 4) (OrbitCatalog reps) t2904 c2904 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3021 (by decide +kernel) (by decide +kernel) n2501)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2522)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2521)

def c2905 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t2905 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2905 : Sem (PHP 5 4) (OrbitCatalog reps) t2905 c2905 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2523)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2525)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2524)

def c2906 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2906 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2906 : Sem (PHP 5 4) (OrbitCatalog reps) t2906 c2906 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3120 (by decide +kernel) (by decide +kernel) n2251)
  · exact (sem_grid_rename reps p5_01423 p4_2013 (by decide +kernel) (by decide +kernel) n2551)
  · exact (sem_grid_rename reps p5_01423 p4_2013 (by decide +kernel) (by decide +kernel) n2548)

def c2907 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2907 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2907 : Sem (PHP 5 4) (OrbitCatalog reps) t2907 c2907 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32401 p4_3120 (by decide +kernel) (by decide +kernel) n2312)
  · exact (sem_grid_rename reps p5_01423 p4_2013 (by decide +kernel) (by decide +kernel) n2552)
  · exact (sem_grid_rename reps p5_01423 p4_2013 (by decide +kernel) (by decide +kernel) n2549)

def c2908 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2908 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2908 : Sem (PHP 5 4) (OrbitCatalog reps) t2908 c2908 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32401 p4_3021 (by decide +kernel) (by decide +kernel) n2429)
  · exact (sem_grid_rename reps p5_01423 p4_2013 (by decide +kernel) (by decide +kernel) n2553)
  · exact (sem_grid_rename reps p5_01423 p4_2013 (by decide +kernel) (by decide +kernel) n2550)

def c2909 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2909 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2909 : Sem (PHP 5 4) (OrbitCatalog reps) t2909 c2909 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3120 (by decide +kernel) (by decide +kernel) n2252)
  · exact (sem_grid_rename reps p5_01423 p4_2013 (by decide +kernel) (by decide +kernel) n2555)
  · exact (sem_grid_rename reps p5_01423 p4_2013 (by decide +kernel) (by decide +kernel) n2554)

def c2910 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t2910 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2910 : Sem (PHP 5 4) (OrbitCatalog reps) t2910 c2910 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3120 (by decide +kernel) (by decide +kernel) n2361)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2557)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2556)

def c2911 : Clause (Fin 5 × Fin 4) := {((4,3),true)}

def t2911 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2911 : Sem (PHP 5 4) (OrbitCatalog reps) t2911 c2911 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2186)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2678)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2558)

def c2912 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,3),true)}

def t2912 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2912 : Sem (PHP 5 4) (OrbitCatalog reps) t2912 c2912 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2187)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2679)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2559)

def c2913 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,3),true),((4,3),true)}

def t2913 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2913 : Sem (PHP 5 4) (OrbitCatalog reps) t2913 c2913 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n2200)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2680)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2563)

def c2914 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,3),true),((4,3),true)}

def t2914 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2914 : Sem (PHP 5 4) (OrbitCatalog reps) t2914 c2914 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n2201)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n2681)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n2564)

def c2915 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,3),true),((4,3),true)}

def t2915 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2915 : Sem (PHP 5 4) (OrbitCatalog reps) t2915 c2915 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n2202)
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n2682)
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n2565)

def c2916 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true),((4,3),true)}

def t2916 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2916 : Sem (PHP 5 4) (OrbitCatalog reps) t2916 c2916 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2188)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2683)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2560)

def c2917 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,3),true),((4,3),true)}

def t2917 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2917 : Sem (PHP 5 4) (OrbitCatalog reps) t2917 c2917 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n2203)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2684)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n2566)

def c2918 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,3),true),((3,3),true),((4,3),true)}

def t2918 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2918 : Sem (PHP 5 4) (OrbitCatalog reps) t2918 c2918 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_3012 (by decide +kernel) (by decide +kernel) n2217)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2686)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2569)

def c2919 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,3),true),((4,3),true)}

def t2919 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2919 : Sem (PHP 5 4) (OrbitCatalog reps) t2919 c2919 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n2204)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n2685)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n2567)

def c2920 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t2920 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2920 : Sem (PHP 5 4) (OrbitCatalog reps) t2920 c2920 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2189)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2687)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2561)

def c2921 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t2921 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2921 : Sem (PHP 5 4) (OrbitCatalog reps) t2921 c2921 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n2205)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2688)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n2568)

def c2922 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t2922 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2922 : Sem (PHP 5 4) (OrbitCatalog reps) t2922 c2922 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2190)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2689)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2562)

def c2923 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,3),true),((4,3),true)}

def t2923 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2923 : Sem (PHP 5 4) (OrbitCatalog reps) t2923 c2923 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2262)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2690)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2570)

def c2924 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),true),((3,3),true),((4,3),true)}

def t2924 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2924 : Sem (PHP 5 4) (OrbitCatalog reps) t2924 c2924 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2266)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2691)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2571)

def c2925 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),true),((3,3),true),((4,3),true)}

def t2925 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2925 : Sem (PHP 5 4) (OrbitCatalog reps) t2925 c2925 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2269)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2692)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2572)

def c2926 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),true),((3,3),true),((4,3),true)}

def t2926 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2926 : Sem (PHP 5 4) (OrbitCatalog reps) t2926 c2926 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2271)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2693)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2573)

def c2927 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),true),((3,3),true),((4,3),true)}

def t2927 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2927 : Sem (PHP 5 4) (OrbitCatalog reps) t2927 c2927 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2103, by decide +kernel⟩
  · decide +kernel

def c2928 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),true)}

def t2928 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2928 : Sem (PHP 5 4) (OrbitCatalog reps) t2928 c2928 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2276)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2694)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2574)

def c2929 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),true)}

def t2929 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2929 : Sem (PHP 5 4) (OrbitCatalog reps) t2929 c2929 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2278)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2695)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2575)

def c2930 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),true)}

def t2930 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2930 : Sem (PHP 5 4) (OrbitCatalog reps) t2930 c2930 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2284)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2696)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2576)

def c2931 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),true)}

def t2931 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2931 : Sem (PHP 5 4) (OrbitCatalog reps) t2931 c2931 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2288)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2697)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2577)

def c2932 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),true)}

def t2932 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2932 : Sem (PHP 5 4) (OrbitCatalog reps) t2932 c2932 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2289)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2698)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2578)

def c2933 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),true)}

def t2933 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2933 : Sem (PHP 5 4) (OrbitCatalog reps) t2933 c2933 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2291)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2699)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2579)

def c2934 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,3),true)}

def t2934 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2934 : Sem (PHP 5 4) (OrbitCatalog reps) t2934 c2934 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2292)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2700)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2580)

def c2935 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2935 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2935 : Sem (PHP 5 4) (OrbitCatalog reps) t2935 c2935 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2263)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2701)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2581)

def c2936 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2936 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2936 : Sem (PHP 5 4) (OrbitCatalog reps) t2936 c2936 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03142 p4_3120 (by decide +kernel) (by decide +kernel) n2314)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2708)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2600)

def c2937 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2937 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2937 : Sem (PHP 5 4) (OrbitCatalog reps) t2937 c2937 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02143 p4_3120 (by decide +kernel) (by decide +kernel) n2267)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2702)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2582)

def c2938 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2938 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2938 : Sem (PHP 5 4) (OrbitCatalog reps) t2938 c2938 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31042 p4_3120 (by decide +kernel) (by decide +kernel) n2317)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n2709)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n2601)

def c2939 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2939 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2939 : Sem (PHP 5 4) (OrbitCatalog reps) t2939 c2939 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12043 p4_3120 (by decide +kernel) (by decide +kernel) n2270)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2703)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2583)

def c2940 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2940 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2940 : Sem (PHP 5 4) (OrbitCatalog reps) t2940 c2940 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12043 p4_3120 (by decide +kernel) (by decide +kernel) n2277)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2704)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2584)

def c2941 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2941 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2941 : Sem (PHP 5 4) (OrbitCatalog reps) t2941 c2941 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02143 p4_3120 (by decide +kernel) (by decide +kernel) n2285)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2705)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2585)

def c2942 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2942 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2942 : Sem (PHP 5 4) (OrbitCatalog reps) t2942 c2942 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12043 p4_3120 (by decide +kernel) (by decide +kernel) n2287)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2706)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2586)

def c2943 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2943 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2943 : Sem (PHP 5 4) (OrbitCatalog reps) t2943 c2943 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12043 p4_3120 (by decide +kernel) (by decide +kernel) n2290)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2707)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2587)

def c2944 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2944 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2944 : Sem (PHP 5 4) (OrbitCatalog reps) t2944 c2944 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2264)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2710)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2588)

def c2945 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2945 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2945 : Sem (PHP 5 4) (OrbitCatalog reps) t2945 c2945 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_3120 (by decide +kernel) (by decide +kernel) n2315)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2713)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n2602)

def c2946 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2946 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2946 : Sem (PHP 5 4) (OrbitCatalog reps) t2946 c2946 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20143 p4_3120 (by decide +kernel) (by decide +kernel) n2268)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2711)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2589)

def c2947 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2947 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2947 : Sem (PHP 5 4) (OrbitCatalog reps) t2947 c2947 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20143 p4_3120 (by decide +kernel) (by decide +kernel) n2286)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2712)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2590)

def c2948 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2948 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2948 : Sem (PHP 5 4) (OrbitCatalog reps) t2948 c2948 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01243 p4_3120 (by decide +kernel) (by decide +kernel) n2265)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2714)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2591)

def c2949 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2949 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2949 : Sem (PHP 5 4) (OrbitCatalog reps) t2949 c2949 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3120 (by decide +kernel) (by decide +kernel) n2363)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2738)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2618)

def c2950 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2950 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2950 : Sem (PHP 5 4) (OrbitCatalog reps) t2950 c2950 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3120 (by decide +kernel) (by decide +kernel) n2366)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2739)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2619)

def c2951 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2951 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2951 : Sem (PHP 5 4) (OrbitCatalog reps) t2951 c2951 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3120 (by decide +kernel) (by decide +kernel) n2368)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2740)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2620)

def c2952 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2952 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2952 : Sem (PHP 5 4) (OrbitCatalog reps) t2952 c2952 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3120 (by decide +kernel) (by decide +kernel) n2373)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2741)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2621)

def c2953 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2953 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2953 : Sem (PHP 5 4) (OrbitCatalog reps) t2953 c2953 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3120 (by decide +kernel) (by decide +kernel) n2376)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2742)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2622)

def c2954 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2954 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2954 : Sem (PHP 5 4) (OrbitCatalog reps) t2954 c2954 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3120 (by decide +kernel) (by decide +kernel) n2364)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2743)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2623)

def c2955 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2955 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2955 : Sem (PHP 5 4) (OrbitCatalog reps) t2955 c2955 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20341 p4_3120 (by decide +kernel) (by decide +kernel) n2385)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2745)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2632)

def c2956 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2956 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2956 : Sem (PHP 5 4) (OrbitCatalog reps) t2956 c2956 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10342 p4_3120 (by decide +kernel) (by decide +kernel) n2367)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2744)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2624)

def c2957 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2957 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2957 : Sem (PHP 5 4) (OrbitCatalog reps) t2957 c2957 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01342 p4_3120 (by decide +kernel) (by decide +kernel) n2365)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2746)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2625)

def c2958 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2958 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2958 : Sem (PHP 5 4) (OrbitCatalog reps) t2958 c2958 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3120 (by decide +kernel) (by decide +kernel) n2397)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2756)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2636)

def c2959 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2959 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2959 : Sem (PHP 5 4) (OrbitCatalog reps) t2959 c2959 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3120 (by decide +kernel) (by decide +kernel) n2399)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2757)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2637)

def c2960 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2960 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2960 : Sem (PHP 5 4) (OrbitCatalog reps) t2960 c2960 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3120 (by decide +kernel) (by decide +kernel) n2398)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2758)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2638)

def c2961 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,3),true)}

def t2961 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2961 : Sem (PHP 5 4) (OrbitCatalog reps) t2961 c2961 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3120 (by decide +kernel) (by decide +kernel) n2406)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2760)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2640)

def c2962 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2962 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2962 : Sem (PHP 5 4) (OrbitCatalog reps) t2962 c2962 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3120 (by decide +kernel) (by decide +kernel) n2272)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2715)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n2592)

def c2963 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2963 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2963 : Sem (PHP 5 4) (OrbitCatalog reps) t2963 c2963 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3120 (by decide +kernel) (by decide +kernel) n2319)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2718)
  · exact (sem_grid_rename reps p5_02314 p4_3012 (by decide +kernel) (by decide +kernel) n2603)

def c2964 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2964 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2964 : Sem (PHP 5 4) (OrbitCatalog reps) t2964 c2964 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3120 (by decide +kernel) (by decide +kernel) n2341)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2721)
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n2608)

def c2965 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2965 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2965 : Sem (PHP 5 4) (OrbitCatalog reps) t2965 c2965 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3120 (by decide +kernel) (by decide +kernel) n2321)
  · exact (sem_grid_rename reps p5_10324 p4_2013 (by decide +kernel) (by decide +kernel) n2719)
  · exact (sem_grid_rename reps p5_20314 p4_3012 (by decide +kernel) (by decide +kernel) n2604)

def c2966 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2966 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2966 : Sem (PHP 5 4) (OrbitCatalog reps) t2966 c2966 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3021 (by decide +kernel) (by decide +kernel) n2436)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2722)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2609)

def c2967 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2967 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2967 : Sem (PHP 5 4) (OrbitCatalog reps) t2967 c2967 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02413 p4_3120 (by decide +kernel) (by decide +kernel) n2279)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2716)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n2593)

def c2968 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2968 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2968 : Sem (PHP 5 4) (OrbitCatalog reps) t2968 c2968 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31402 p4_3120 (by decide +kernel) (by decide +kernel) n2323)
  · exact (sem_grid_rename reps p5_10324 p4_2013 (by decide +kernel) (by decide +kernel) n2720)
  · exact (sem_grid_rename reps p5_20314 p4_3012 (by decide +kernel) (by decide +kernel) n2605)

def c2969 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2969 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2969 : Sem (PHP 5 4) (OrbitCatalog reps) t2969 c2969 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31402 p4_3021 (by decide +kernel) (by decide +kernel) n2440)
  · exact (sem_grid_rename reps p5_10324 p4_2013 (by decide +kernel) (by decide +kernel) n2723)
  · exact (sem_grid_rename reps p5_10324 p4_2013 (by decide +kernel) (by decide +kernel) n2610)

def c2970 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2970 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2970 : Sem (PHP 5 4) (OrbitCatalog reps) t2970 c2970 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12403 p4_3120 (by decide +kernel) (by decide +kernel) n2281)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2717)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n2594)

def c2971 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2971 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2971 : Sem (PHP 5 4) (OrbitCatalog reps) t2971 c2971 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3201 (by decide +kernel) (by decide +kernel) n2442)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2724)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2612)

def c2972 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2972 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2972 : Sem (PHP 5 4) (OrbitCatalog reps) t2972 c2972 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3201 (by decide +kernel) (by decide +kernel) n2443)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2725)
  · exact (sem_grid_rename reps p5_02314 p4_3102 (by decide +kernel) (by decide +kernel) n2613)

def c2973 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2973 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2973 : Sem (PHP 5 4) (OrbitCatalog reps) t2973 c2973 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3201 (by decide +kernel) (by decide +kernel) n2474)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2727)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2617)

def c2974 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2974 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2974 : Sem (PHP 5 4) (OrbitCatalog reps) t2974 c2974 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3201 (by decide +kernel) (by decide +kernel) n2447)
  · exact (sem_grid_rename reps p5_10324 p4_2013 (by decide +kernel) (by decide +kernel) n2726)
  · exact (sem_grid_rename reps p5_10324 p4_2013 (by decide +kernel) (by decide +kernel) n2614)

def c2975 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,3),true)}

def t2975 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2975 : Sem (PHP 5 4) (OrbitCatalog reps) t2975 c2975 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_3120 (by decide +kernel) (by decide +kernel) n2273)
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2728)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n2595)

#print axioms n2975

end RUPResearch.KernelCoverage

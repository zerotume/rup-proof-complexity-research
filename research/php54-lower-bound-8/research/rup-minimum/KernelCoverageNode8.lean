import KernelCoverageNode7

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c928 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t928 : List (Fin 5 × Fin 4) := []

theorem n928 : Sem (PHP 5 4) (OrbitCatalog reps) t928 c928 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1230, by decide +kernel⟩
  · decide +kernel

def c929 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t929 : List (Fin 5 × Fin 4) := []

theorem n929 : Sem (PHP 5 4) (OrbitCatalog reps) t929 c929 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c930 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t930 : List (Fin 5 × Fin 4) := []

theorem n930 : Sem (PHP 5 4) (OrbitCatalog reps) t930 c930 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_0231, by decide +kernel⟩
  · decide +kernel

def c931 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t931 : List (Fin 5 × Fin 4) := []

theorem n931 : Sem (PHP 5 4) (OrbitCatalog reps) t931 c931 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c931 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c932 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),false),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t932 : List (Fin 5 × Fin 4) := []

theorem n932 : Sem (PHP 5 4) (OrbitCatalog reps) t932 c932 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_1203, by decide +kernel⟩
  · decide +kernel

def c933 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t933 : List (Fin 5 × Fin 4) := []

theorem n933 : Sem (PHP 5 4) (OrbitCatalog reps) t933 c933 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c933 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c934 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t934 : List (Fin 5 × Fin 4) := []

theorem n934 : Sem (PHP 5 4) (OrbitCatalog reps) t934 c934 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1230, by decide +kernel⟩
  · decide +kernel

def c935 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,3),true)}

def t935 : List (Fin 5 × Fin 4) := []

theorem n935 : Sem (PHP 5 4) (OrbitCatalog reps) t935 c935 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c935 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c936 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,3),true)}

def t936 : List (Fin 5 × Fin 4) := []

theorem n936 : Sem (PHP 5 4) (OrbitCatalog reps) t936 c936 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1230, by decide +kernel⟩
  · decide +kernel

def c937 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,2),true),((4,0),true),((4,1),true),((4,3),true)}

def t937 : List (Fin 5 × Fin 4) := []

theorem n937 : Sem (PHP 5 4) (OrbitCatalog reps) t937 c937 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c937 ((3,2),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c938 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t938 : List (Fin 5 × Fin 4) := []

theorem n938 : Sem (PHP 5 4) (OrbitCatalog reps) t938 c938 := by
  apply sem_subhit (M := {((3,2),false),((4,0),true),((4,1),true),((4,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c939 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t939 : List (Fin 5 × Fin 4) := []

theorem n939 : Sem (PHP 5 4) (OrbitCatalog reps) t939 c939 := by
  apply sem_subhit (M := {((2,0),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_3210, by decide +kernel⟩
  · decide +kernel

def c940 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t940 : List (Fin 5 × Fin 4) := []

theorem n940 : Sem (PHP 5 4) (OrbitCatalog reps) t940 c940 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_3210, by decide +kernel⟩
  · decide +kernel

def c941 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t941 : List (Fin 5 × Fin 4) := []

theorem n941 : Sem (PHP 5 4) (OrbitCatalog reps) t941 c941 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_3210, by decide +kernel⟩
  · decide +kernel

def c942 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t942 : List (Fin 5 × Fin 4) := []

theorem n942 : Sem (PHP 5 4) (OrbitCatalog reps) t942 c942 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_3210, by decide +kernel⟩
  · decide +kernel

def c943 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t943 : List (Fin 5 × Fin 4) := []

theorem n943 : Sem (PHP 5 4) (OrbitCatalog reps) t943 c943 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_3210, by decide +kernel⟩
  · decide +kernel

def c944 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t944 : List (Fin 5 × Fin 4) := []

theorem n944 : Sem (PHP 5 4) (OrbitCatalog reps) t944 c944 := by
  apply sem_subhit (M := {((2,0),true),((2,1),true),((3,2),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01423, p4_3210, by decide +kernel⟩
  · decide +kernel

def c945 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t945 : List (Fin 5 × Fin 4) := []

theorem n945 : Sem (PHP 5 4) (OrbitCatalog reps) t945 c945 := by
  apply sem_subhit (M := {((3,2),false),((4,0),true),((4,1),true),((4,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c946 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t946 : List (Fin 5 × Fin 4) := []

theorem n946 : Sem (PHP 5 4) (OrbitCatalog reps) t946 c946 := by
  apply sem_subhit (M := {((2,0),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_3210, by decide +kernel⟩
  · decide +kernel

def c947 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t947 : List (Fin 5 × Fin 4) := []

theorem n947 : Sem (PHP 5 4) (OrbitCatalog reps) t947 c947 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_3210, by decide +kernel⟩
  · decide +kernel

def c948 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t948 : List (Fin 5 × Fin 4) := []

theorem n948 : Sem (PHP 5 4) (OrbitCatalog reps) t948 c948 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_3210, by decide +kernel⟩
  · decide +kernel

def c949 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t949 : List (Fin 5 × Fin 4) := []

theorem n949 : Sem (PHP 5 4) (OrbitCatalog reps) t949 c949 := by
  apply sem_subhit (M := {((2,1),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_3201, by decide +kernel⟩
  · decide +kernel

def c950 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t950 : List (Fin 5 × Fin 4) := []

theorem n950 : Sem (PHP 5 4) (OrbitCatalog reps) t950 c950 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_3210, by decide +kernel⟩
  · decide +kernel

def c951 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t951 : List (Fin 5 × Fin 4) := []

theorem n951 : Sem (PHP 5 4) (OrbitCatalog reps) t951 c951 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_3210, by decide +kernel⟩
  · decide +kernel

def c952 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t952 : List (Fin 5 × Fin 4) := []

theorem n952 : Sem (PHP 5 4) (OrbitCatalog reps) t952 c952 := by
  apply sem_subhit (M := {((1,1),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_3201, by decide +kernel⟩
  · decide +kernel

def c953 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t953 : List (Fin 5 × Fin 4) := []

theorem n953 : Sem (PHP 5 4) (OrbitCatalog reps) t953 c953 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_3210, by decide +kernel⟩
  · decide +kernel

def c954 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t954 : List (Fin 5 × Fin 4) := []

theorem n954 : Sem (PHP 5 4) (OrbitCatalog reps) t954 c954 := by
  apply sem_subhit (M := {((0,1),true),((3,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_3201, by decide +kernel⟩
  · decide +kernel

def c955 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,2),false),((4,0),true),((4,1),true),((4,3),true)}

def t955 : List (Fin 5 × Fin 4) := []

theorem n955 : Sem (PHP 5 4) (OrbitCatalog reps) t955 c955 := by
  apply sem_subhit (M := {((3,2),false),((4,0),true),((4,1),true),((4,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c956 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),false),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t956 : List (Fin 5 × Fin 4) := []

theorem n956 : Sem (PHP 5 4) (OrbitCatalog reps) t956 c956 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_3210, by decide +kernel⟩
  · decide +kernel

def c957 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t957 : List (Fin 5 × Fin 4) := []

theorem n957 : Sem (PHP 5 4) (OrbitCatalog reps) t957 c957 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_3201, by decide +kernel⟩
  · decide +kernel

def c958 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t958 : List (Fin 5 × Fin 4) := []

theorem n958 : Sem (PHP 5 4) (OrbitCatalog reps) t958 c958 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_3210, by decide +kernel⟩
  · decide +kernel

def c959 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,2),false),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t959 : List (Fin 5 × Fin 4) := []

theorem n959 : Sem (PHP 5 4) (OrbitCatalog reps) t959 c959 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((4,0),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_3201, by decide +kernel⟩
  · decide +kernel

def c960 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t960 : List (Fin 5 × Fin 4) := []

theorem n960 : Sem (PHP 5 4) (OrbitCatalog reps) t960 c960 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c960 ((4,0),false) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c961 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t961 : List (Fin 5 × Fin 4) := []

theorem n961 : Sem (PHP 5 4) (OrbitCatalog reps) t961 c961 := by
  apply sem_subhit (M := {((2,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01234, p4_3021, by decide +kernel⟩
  · decide +kernel

def c962 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t962 : List (Fin 5 × Fin 4) := []

theorem n962 : Sem (PHP 5 4) (OrbitCatalog reps) t962 c962 := by
  apply sem_subhit (M := {((1,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02134, p4_3021, by decide +kernel⟩
  · decide +kernel

def c963 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t963 : List (Fin 5 × Fin 4) := []

theorem n963 : Sem (PHP 5 4) (OrbitCatalog reps) t963 c963 := by
  apply sem_subhit (M := {((0,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12034, p4_3021, by decide +kernel⟩
  · decide +kernel

def c964 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t964 : List (Fin 5 × Fin 4) := []

theorem n964 : Sem (PHP 5 4) (OrbitCatalog reps) t964 c964 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c964 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c965 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t965 : List (Fin 5 × Fin 4) := []

theorem n965 : Sem (PHP 5 4) (OrbitCatalog reps) t965 c965 := by
  apply sem_subhit (M := {((1,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02134, p4_3021, by decide +kernel⟩
  · decide +kernel

def c966 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t966 : List (Fin 5 × Fin 4) := []

theorem n966 : Sem (PHP 5 4) (OrbitCatalog reps) t966 c966 := by
  apply sem_subhit (M := {((0,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12034, p4_3021, by decide +kernel⟩
  · decide +kernel

def c967 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t967 : List (Fin 5 × Fin 4) := []

theorem n967 : Sem (PHP 5 4) (OrbitCatalog reps) t967 c967 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c967 ((1,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c968 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t968 : List (Fin 5 × Fin 4) := []

theorem n968 : Sem (PHP 5 4) (OrbitCatalog reps) t968 c968 := by
  apply sem_subhit (M := {((0,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12034, p4_3021, by decide +kernel⟩
  · decide +kernel

def c969 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t969 : List (Fin 5 × Fin 4) := []

theorem n969 : Sem (PHP 5 4) (OrbitCatalog reps) t969 c969 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c969 ((0,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c970 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t970 : List (Fin 5 × Fin 4) := []

theorem n970 : Sem (PHP 5 4) (OrbitCatalog reps) t970 c970 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c970 ((4,0),false) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c971 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t971 : List (Fin 5 × Fin 4) := []

theorem n971 : Sem (PHP 5 4) (OrbitCatalog reps) t971 c971 := by
  apply sem_subhit (M := {((2,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01234, p4_3021, by decide +kernel⟩
  · decide +kernel

def c972 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t972 : List (Fin 5 × Fin 4) := []

theorem n972 : Sem (PHP 5 4) (OrbitCatalog reps) t972 c972 := by
  apply sem_subhit (M := {((1,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02134, p4_3021, by decide +kernel⟩
  · decide +kernel

def c973 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t973 : List (Fin 5 × Fin 4) := []

theorem n973 : Sem (PHP 5 4) (OrbitCatalog reps) t973 c973 := by
  apply sem_subhit (M := {((0,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12034, p4_3021, by decide +kernel⟩
  · decide +kernel

def c974 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t974 : List (Fin 5 × Fin 4) := []

theorem n974 : Sem (PHP 5 4) (OrbitCatalog reps) t974 c974 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c974 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c975 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t975 : List (Fin 5 × Fin 4) := []

theorem n975 : Sem (PHP 5 4) (OrbitCatalog reps) t975 c975 := by
  apply sem_subhit (M := {((1,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02134, p4_3021, by decide +kernel⟩
  · decide +kernel

def c976 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t976 : List (Fin 5 × Fin 4) := []

theorem n976 : Sem (PHP 5 4) (OrbitCatalog reps) t976 c976 := by
  apply sem_subhit (M := {((0,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12034, p4_3021, by decide +kernel⟩
  · decide +kernel

def c977 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t977 : List (Fin 5 × Fin 4) := []

theorem n977 : Sem (PHP 5 4) (OrbitCatalog reps) t977 c977 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c977 ((1,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c978 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t978 : List (Fin 5 × Fin 4) := []

theorem n978 : Sem (PHP 5 4) (OrbitCatalog reps) t978 c978 := by
  apply sem_subhit (M := {((0,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12034, p4_3021, by decide +kernel⟩
  · decide +kernel

def c979 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,1),true),((3,2),false),((4,0),false),((4,1),true),((4,3),true)}

def t979 : List (Fin 5 × Fin 4) := []

theorem n979 : Sem (PHP 5 4) (OrbitCatalog reps) t979 c979 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c979 ((0,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c980 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t980 : List (Fin 5 × Fin 4) := []

theorem n980 : Sem (PHP 5 4) (OrbitCatalog reps) t980 c980 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03124, p4_3021, by decide +kernel⟩
  · decide +kernel

def c981 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t981 : List (Fin 5 × Fin 4) := []

theorem n981 : Sem (PHP 5 4) (OrbitCatalog reps) t981 c981 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_13024, p4_3021, by decide +kernel⟩
  · decide +kernel

def c982 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t982 : List (Fin 5 × Fin 4) := []

theorem n982 : Sem (PHP 5 4) (OrbitCatalog reps) t982 c982 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_13024, p4_3021, by decide +kernel⟩
  · decide +kernel

def c983 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t983 : List (Fin 5 × Fin 4) := []

theorem n983 : Sem (PHP 5 4) (OrbitCatalog reps) t983 c983 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_1023, by decide +kernel⟩
  · decide +kernel

def c984 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t984 : List (Fin 5 × Fin 4) := []

theorem n984 : Sem (PHP 5 4) (OrbitCatalog reps) t984 c984 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03124, p4_3021, by decide +kernel⟩
  · decide +kernel

def c985 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t985 : List (Fin 5 × Fin 4) := []

theorem n985 : Sem (PHP 5 4) (OrbitCatalog reps) t985 c985 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_13024, p4_3021, by decide +kernel⟩
  · decide +kernel

def c986 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),true),((2,2),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t986 : List (Fin 5 × Fin 4) := []

theorem n986 : Sem (PHP 5 4) (OrbitCatalog reps) t986 c986 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_1023, by decide +kernel⟩
  · decide +kernel

def c987 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t987 : List (Fin 5 × Fin 4) := []

theorem n987 : Sem (PHP 5 4) (OrbitCatalog reps) t987 c987 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_13024, p4_3021, by decide +kernel⟩
  · decide +kernel

def c988 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),true),((2,2),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t988 : List (Fin 5 × Fin 4) := []

theorem n988 : Sem (PHP 5 4) (OrbitCatalog reps) t988 c988 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_1023, by decide +kernel⟩
  · decide +kernel

def c989 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),false),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t989 : List (Fin 5 × Fin 4) := []

theorem n989 : Sem (PHP 5 4) (OrbitCatalog reps) t989 c989 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03214, p4_1023, by decide +kernel⟩
  · decide +kernel

def c990 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),false),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t990 : List (Fin 5 × Fin 4) := []

theorem n990 : Sem (PHP 5 4) (OrbitCatalog reps) t990 c990 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_23014, p4_3021, by decide +kernel⟩
  · decide +kernel

def c991 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),false),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t991 : List (Fin 5 × Fin 4) := []

theorem n991 : Sem (PHP 5 4) (OrbitCatalog reps) t991 c991 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03214, p4_1023, by decide +kernel⟩
  · decide +kernel

def c992 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),false),((1,3),true),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t992 : List (Fin 5 × Fin 4) := []

theorem n992 : Sem (PHP 5 4) (OrbitCatalog reps) t992 c992 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_23104, p4_1023, by decide +kernel⟩
  · decide +kernel

def c993 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t993 : List (Fin 5 × Fin 4) := []

theorem n993 : Sem (PHP 5 4) (OrbitCatalog reps) t993 c993 := by
  apply sem_subhit (M := {((2,2),false),((3,1),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_3021, by decide +kernel⟩
  · decide +kernel

def c994 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,0),false),((3,3),true),((4,1),false),((4,3),true)}

def t994 : List (Fin 5 × Fin 4) := []

theorem n994 : Sem (PHP 5 4) (OrbitCatalog reps) t994 c994 := by
  apply sem_subhit (M := {((2,2),false),((3,0),false),((4,1),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_3012, by decide +kernel⟩
  · decide +kernel

def c995 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,0),false),((4,1),false),((4,3),true)}

def t995 : List (Fin 5 × Fin 4) := []

theorem n995 : Sem (PHP 5 4) (OrbitCatalog reps) t995 c995 := by
  apply sem_subhit (M := {((3,2),false),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c996 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t996 : List (Fin 5 × Fin 4) := []

theorem n996 : Sem (PHP 5 4) (OrbitCatalog reps) t996 c996 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c996 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c997 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t997 : List (Fin 5 × Fin 4) := []

theorem n997 : Sem (PHP 5 4) (OrbitCatalog reps) t997 c997 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c997 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c998 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t998 : List (Fin 5 × Fin 4) := []

theorem n998 : Sem (PHP 5 4) (OrbitCatalog reps) t998 c998 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

def c999 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t999 : List (Fin 5 × Fin 4) := []

theorem n999 : Sem (PHP 5 4) (OrbitCatalog reps) t999 c999 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1000 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1000 : List (Fin 5 × Fin 4) := []

theorem n1000 : Sem (PHP 5 4) (OrbitCatalog reps) t1000 c1000 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1001 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1001 : List (Fin 5 × Fin 4) := []

theorem n1001 : Sem (PHP 5 4) (OrbitCatalog reps) t1001 c1001 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,0),false),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24301, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1002 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1002 : List (Fin 5 × Fin 4) := []

theorem n1002 : Sem (PHP 5 4) (OrbitCatalog reps) t1002 c1002 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c1002 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c1003 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1003 : List (Fin 5 × Fin 4) := []

theorem n1003 : Sem (PHP 5 4) (OrbitCatalog reps) t1003 c1003 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1004 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1004 : List (Fin 5 × Fin 4) := []

theorem n1004 : Sem (PHP 5 4) (OrbitCatalog reps) t1004 c1004 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c1004 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c1005 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1005 : List (Fin 5 × Fin 4) := []

theorem n1005 : Sem (PHP 5 4) (OrbitCatalog reps) t1005 c1005 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2130, by decide +kernel⟩
  · decide +kernel

def c1006 : Clause (Fin 5 × Fin 4) := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1006 : List (Fin 5 × Fin 4) := []

theorem n1006 : Sem (PHP 5 4) (OrbitCatalog reps) t1006 c1006 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1007 : Clause (Fin 5 × Fin 4) := {((3,0),true),((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1007 : List (Fin 5 × Fin 4) := []

theorem n1007 : Sem (PHP 5 4) (OrbitCatalog reps) t1007 c1007 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1008 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1008 : List (Fin 5 × Fin 4) := []

theorem n1008 : Sem (PHP 5 4) (OrbitCatalog reps) t1008 c1008 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1009 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1009 : List (Fin 5 × Fin 4) := []

theorem n1009 : Sem (PHP 5 4) (OrbitCatalog reps) t1009 c1009 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1010 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1010 : List (Fin 5 × Fin 4) := []

theorem n1010 : Sem (PHP 5 4) (OrbitCatalog reps) t1010 c1010 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1011 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1011 : List (Fin 5 × Fin 4) := []

theorem n1011 : Sem (PHP 5 4) (OrbitCatalog reps) t1011 c1011 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1012 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1012 : List (Fin 5 × Fin 4) := []

theorem n1012 : Sem (PHP 5 4) (OrbitCatalog reps) t1012 c1012 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1013 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1013 : List (Fin 5 × Fin 4) := []

theorem n1013 : Sem (PHP 5 4) (OrbitCatalog reps) t1013 c1013 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1014 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1014 : List (Fin 5 × Fin 4) := []

theorem n1014 : Sem (PHP 5 4) (OrbitCatalog reps) t1014 c1014 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1015 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1015 : List (Fin 5 × Fin 4) := []

theorem n1015 : Sem (PHP 5 4) (OrbitCatalog reps) t1015 c1015 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1016 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,2),true),((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1016 : List (Fin 5 × Fin 4) := []

theorem n1016 : Sem (PHP 5 4) (OrbitCatalog reps) t1016 c1016 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1017 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,2),true),((4,0),true),((4,1),true),((4,2),true),((4,3),true)}

def t1017 : List (Fin 5 × Fin 4) := []

theorem n1017 : Sem (PHP 5 4) (OrbitCatalog reps) t1017 c1017 := by
  apply sem_subhit (M := {((4,0),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_40123, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1018 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1018 : List (Fin 5 × Fin 4) := []

theorem n1018 : Sem (PHP 5 4) (OrbitCatalog reps) t1018 c1018 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1018 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1019 : Clause (Fin 5 × Fin 4) := {((3,1),true),((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1019 : List (Fin 5 × Fin 4) := []

theorem n1019 : Sem (PHP 5 4) (OrbitCatalog reps) t1019 c1019 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1019 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1020 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1020 : List (Fin 5 × Fin 4) := []

theorem n1020 : Sem (PHP 5 4) (OrbitCatalog reps) t1020 c1020 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1020 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1021 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1021 : List (Fin 5 × Fin 4) := []

theorem n1021 : Sem (PHP 5 4) (OrbitCatalog reps) t1021 c1021 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1021 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1022 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1022 : List (Fin 5 × Fin 4) := []

theorem n1022 : Sem (PHP 5 4) (OrbitCatalog reps) t1022 c1022 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1022 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1023 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1023 : List (Fin 5 × Fin 4) := []

theorem n1023 : Sem (PHP 5 4) (OrbitCatalog reps) t1023 c1023 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1023 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1024 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1024 : List (Fin 5 × Fin 4) := []

theorem n1024 : Sem (PHP 5 4) (OrbitCatalog reps) t1024 c1024 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1024 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1025 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1025 : List (Fin 5 × Fin 4) := []

theorem n1025 : Sem (PHP 5 4) (OrbitCatalog reps) t1025 c1025 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1025 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1026 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1026 : List (Fin 5 × Fin 4) := []

theorem n1026 : Sem (PHP 5 4) (OrbitCatalog reps) t1026 c1026 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1026 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1027 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1027 : List (Fin 5 × Fin 4) := []

theorem n1027 : Sem (PHP 5 4) (OrbitCatalog reps) t1027 c1027 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1027 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1028 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,3),true),((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1028 : List (Fin 5 × Fin 4) := []

theorem n1028 : Sem (PHP 5 4) (OrbitCatalog reps) t1028 c1028 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1028 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1029 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,3),true),((4,0),false),((4,1),true),((4,2),true),((4,3),true)}

def t1029 : List (Fin 5 × Fin 4) := []

theorem n1029 : Sem (PHP 5 4) (OrbitCatalog reps) t1029 c1029 := by
  apply sem_redundant (l := ((4,0),false)) (by decide +kernel)
  exact php_redundant_trace c1029 ((4,0),false) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true))] (by decide +kernel) (by decide +kernel)

def c1030 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t1030 : List (Fin 5 × Fin 4) := []

theorem n1030 : Sem (PHP 5 4) (OrbitCatalog reps) t1030 c1030 := by
  apply sem_redundant (l := ((3,0),false)) (by decide +kernel)
  exact php_redundant_trace c1030 ((3,0),false) [({((2,1),false),((4,1),false)},((2,1),false)),({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true))] (by decide +kernel) (by decide +kernel)

def c1031 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t1031 : List (Fin 5 × Fin 4) := []

theorem n1031 : Sem (PHP 5 4) (OrbitCatalog reps) t1031 c1031 := by
  apply sem_leaf
  exact php_safe c1031 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),true),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u708838033930 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),true),((4,2),false),((4,3),false)} (by decide +kernel) good708838033930) (by decide +kernel)

def c1032 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t1032 : List (Fin 5 × Fin 4) := []

theorem n1032 : Sem (PHP 5 4) (OrbitCatalog reps) t1032 c1032 := by
  apply sem_subhit (M := {((3,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1033 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t1033 : List (Fin 5 × Fin 4) := []

theorem n1033 : Sem (PHP 5 4) (OrbitCatalog reps) t1033 c1033 := by
  apply sem_subhit (M := {((2,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01324, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1034 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t1034 : List (Fin 5 × Fin 4) := []

theorem n1034 : Sem (PHP 5 4) (OrbitCatalog reps) t1034 c1034 := by
  apply sem_subhit (M := {((1,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_02314, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1035 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t1035 : List (Fin 5 × Fin 4) := []

theorem n1035 : Sem (PHP 5 4) (OrbitCatalog reps) t1035 c1035 := by
  apply sem_subhit (M := {((0,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_12304, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1036 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t1036 : List (Fin 5 × Fin 4) := []

theorem n1036 : Sem (PHP 5 4) (OrbitCatalog reps) t1036 c1036 := by
  apply sem_subhit (M := {((3,2),false),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1037 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,3),true),((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t1037 : List (Fin 5 × Fin 4) := []

theorem n1037 : Sem (PHP 5 4) (OrbitCatalog reps) t1037 c1037 := by
  apply sem_subhit (M := {((2,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01324, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1038 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,3),true),((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t1038 : List (Fin 5 × Fin 4) := []

theorem n1038 : Sem (PHP 5 4) (OrbitCatalog reps) t1038 c1038 := by
  apply sem_subhit (M := {((1,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_02314, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1039 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,3),true),((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t1039 : List (Fin 5 × Fin 4) := []

theorem n1039 : Sem (PHP 5 4) (OrbitCatalog reps) t1039 c1039 := by
  apply sem_subhit (M := {((0,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_12304, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1040 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,3),true),((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t1040 : List (Fin 5 × Fin 4) := []

theorem n1040 : Sem (PHP 5 4) (OrbitCatalog reps) t1040 c1040 := by
  apply sem_subhit (M := {((0,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_12304, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1041 : Clause (Fin 5 × Fin 4) := {((3,2),true),((3,3),true),((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t1041 : List (Fin 5 × Fin 4) := []

theorem n1041 : Sem (PHP 5 4) (OrbitCatalog reps) t1041 c1041 := by
  apply sem_subhit (M := {((3,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1042 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),false),((3,3),true),((4,2),false),((4,3),true)}

def t1042 : List (Fin 5 × Fin 4) := []

theorem n1042 : Sem (PHP 5 4) (OrbitCatalog reps) t1042 c1042 := by
  apply sem_subhit (M := {((3,0),false),((3,1),false),((4,2),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01243, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1043 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),false),((4,2),false),((4,3),true)}

def t1043 : List (Fin 5 × Fin 4) := []

theorem n1043 : Sem (PHP 5 4) (OrbitCatalog reps) t1043 c1043 := by
  apply sem_subhit (M := {((4,0),false),((4,1),false),((4,2),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1044 : Clause (Fin 5 × Fin 4) := ∅

def t1044 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1044 : Sem (PHP 5 4) (OrbitCatalog reps) t1044 c1044 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n0)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n6)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1)

def c1045 : Clause (Fin 5 × Fin 4) := {((4,1),true)}

def t1045 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1045 : Sem (PHP 5 4) (OrbitCatalog reps) t1045 c1045 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n11)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n7)

def c1046 : Clause (Fin 5 × Fin 4) := {((3,1),true),((4,1),true)}

def t1046 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1046 : Sem (PHP 5 4) (OrbitCatalog reps) t1046 c1046 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n14)
  · exact (sem_grid_rename reps p5_01423 p4_1023 (by decide +kernel) (by decide +kernel) n8)

def c1047 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((4,1),true)}

def t1047 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1047 : Sem (PHP 5 4) (OrbitCatalog reps) t1047 c1047 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n15)
  · exact (sem_grid_rename reps p5_04123 p4_1023 (by decide +kernel) (by decide +kernel) n9)

def c1048 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((4,1),true)}

def t1048 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1048 : Sem (PHP 5 4) (OrbitCatalog reps) t1048 c1048 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n16)
  · exact (sem_grid_rename reps p5_40123 p4_1023 (by decide +kernel) (by decide +kernel) n10)

def c1049 : Clause (Fin 5 × Fin 4) := {((4,1),true)}

def t1049 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1049 : Sem (PHP 5 4) (OrbitCatalog reps) t1049 c1049 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n39)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n17)

def c1050 : Clause (Fin 5 × Fin 4) := {((3,1),true),((4,1),true)}

def t1050 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1050 : Sem (PHP 5 4) (OrbitCatalog reps) t1050 c1050 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n40)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n18)

def c1051 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((4,1),true)}

def t1051 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1051 : Sem (PHP 5 4) (OrbitCatalog reps) t1051 c1051 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n41)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n19)

def c1052 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((4,1),true)}

def t1052 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1052 : Sem (PHP 5 4) (OrbitCatalog reps) t1052 c1052 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n42)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n20)

def c1053 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((4,1),true)}

def t1053 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1053 : Sem (PHP 5 4) (OrbitCatalog reps) t1053 c1053 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n43)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n21)

def c1054 : Clause (Fin 5 × Fin 4) := {((4,1),false)}

def t1054 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1054 : Sem (PHP 5 4) (OrbitCatalog reps) t1054 c1054 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n6)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n44)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n11)

def c1055 : Clause (Fin 5 × Fin 4) := {((4,1),false)}

def t1055 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1055 : Sem (PHP 5 4) (OrbitCatalog reps) t1055 c1055 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n6)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n45)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n39)

#print axioms n1055

end RUPResearch.KernelCoverage

import KernelCoverageData

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c0 : Clause (Fin 5 × Fin 4) := ∅

def t0 : List (Fin 5 × Fin 4) := []

theorem n0 : Sem (PHP 5 4) (OrbitCatalog reps) t0 c0 := by
  apply sem_leaf
  exact php_safe c0 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c1 : Clause (Fin 5 × Fin 4) := {((4,0),true)}

def t1 : List (Fin 5 × Fin 4) := []

theorem n1 : Sem (PHP 5 4) (OrbitCatalog reps) t1 c1 := by
  apply sem_leaf
  exact php_safe c1 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c2 : Clause (Fin 5 × Fin 4) := {((3,0),true),((4,0),true)}

def t2 : List (Fin 5 × Fin 4) := []

theorem n2 : Sem (PHP 5 4) (OrbitCatalog reps) t2 c2 := by
  apply sem_leaf
  exact php_safe c2 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c3 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((4,0),true)}

def t3 : List (Fin 5 × Fin 4) := []

theorem n3 : Sem (PHP 5 4) (OrbitCatalog reps) t3 c3 := by
  apply sem_leaf
  exact php_safe c3 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c4 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((4,0),true)}

def t4 : List (Fin 5 × Fin 4) := []

theorem n4 : Sem (PHP 5 4) (OrbitCatalog reps) t4 c4 := by
  apply sem_leaf
  exact php_safe c4 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c5 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((4,0),true)}

def t5 : List (Fin 5 × Fin 4) := []

theorem n5 : Sem (PHP 5 4) (OrbitCatalog reps) t5 c5 := by
  apply sem_leaf
  exact php_safe c5 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c6 : Clause (Fin 5 × Fin 4) := {((4,0),false)}

def t6 : List (Fin 5 × Fin 4) := []

theorem n6 : Sem (PHP 5 4) (OrbitCatalog reps) t6 c6 := by
  apply sem_leaf
  exact php_safe c6 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u726017903114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) good726017903114) (by decide +kernel)

def c7 : Clause (Fin 5 × Fin 4) := {((3,0),true),((4,1),true)}

def t7 : List (Fin 5 × Fin 4) := []

theorem n7 : Sem (PHP 5 4) (OrbitCatalog reps) t7 c7 := by
  apply sem_leaf
  exact php_safe c7 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c8 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((4,1),true)}

def t8 : List (Fin 5 × Fin 4) := []

theorem n8 : Sem (PHP 5 4) (OrbitCatalog reps) t8 c8 := by
  apply sem_leaf
  exact php_safe c8 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c9 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((4,1),true)}

def t9 : List (Fin 5 × Fin 4) := []

theorem n9 : Sem (PHP 5 4) (OrbitCatalog reps) t9 c9 := by
  apply sem_leaf
  exact php_safe c9 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c10 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((4,1),true)}

def t10 : List (Fin 5 × Fin 4) := []

theorem n10 : Sem (PHP 5 4) (OrbitCatalog reps) t10 c10 := by
  apply sem_leaf
  exact php_safe c10 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c11 : Clause (Fin 5 × Fin 4) := {((3,0),false),((4,1),true)}

def t11 : List (Fin 5 × Fin 4) := []

theorem n11 : Sem (PHP 5 4) (OrbitCatalog reps) t11 c11 := by
  apply sem_leaf
  exact php_safe c11 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)} (good_php_transport p5_01243 p4_0123 u726017903114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false)} (by decide +kernel) good726017903114) (by decide +kernel)

def c12 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,1),true),((4,1),true)}

def t12 : List (Fin 5 × Fin 4) := []

theorem n12 : Sem (PHP 5 4) (OrbitCatalog reps) t12 c12 := by
  apply sem_leaf
  exact php_safe c12 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c13 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,1),true),((4,1),true)}

def t13 : List (Fin 5 × Fin 4) := []

theorem n13 : Sem (PHP 5 4) (OrbitCatalog reps) t13 c13 := by
  apply sem_leaf
  exact php_safe c13 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c14 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,1),true),((4,1),true)}

def t14 : List (Fin 5 × Fin 4) := []

theorem n14 : Sem (PHP 5 4) (OrbitCatalog reps) t14 c14 := by
  apply sem_leaf
  exact php_safe c14 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01342 p4_0123 u726017903114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good726017903114) (by decide +kernel)

def c15 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,1),true),((3,1),true),((4,1),true)}

def t15 : List (Fin 5 × Fin 4) := []

theorem n15 : Sem (PHP 5 4) (OrbitCatalog reps) t15 c15 := by
  apply sem_leaf
  exact php_safe c15 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_02341 p4_0123 u726017903114 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good726017903114) (by decide +kernel)

def c16 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true),((2,1),true),((3,1),true),((4,1),true)}

def t16 : List (Fin 5 × Fin 4) := []

theorem n16 : Sem (PHP 5 4) (OrbitCatalog reps) t16 c16 := by
  apply sem_leaf
  exact php_safe c16 {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_12340 p4_0123 u726017903114 {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good726017903114) (by decide +kernel)

def c17 : Clause (Fin 5 × Fin 4) := {((4,0),true),((4,1),true)}

def t17 : List (Fin 5 × Fin 4) := []

theorem n17 : Sem (PHP 5 4) (OrbitCatalog reps) t17 c17 := by
  apply sem_leaf
  exact php_safe c17 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c18 : Clause (Fin 5 × Fin 4) := {((3,0),true),((4,0),true),((4,1),true)}

def t18 : List (Fin 5 × Fin 4) := []

theorem n18 : Sem (PHP 5 4) (OrbitCatalog reps) t18 c18 := by
  apply sem_leaf
  exact php_safe c18 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c19 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((4,0),true),((4,1),true)}

def t19 : List (Fin 5 × Fin 4) := []

theorem n19 : Sem (PHP 5 4) (OrbitCatalog reps) t19 c19 := by
  apply sem_leaf
  exact php_safe c19 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c20 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,1),true)}

def t20 : List (Fin 5 × Fin 4) := []

theorem n20 : Sem (PHP 5 4) (OrbitCatalog reps) t20 c20 := by
  apply sem_leaf
  exact php_safe c20 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c21 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,1),true)}

def t21 : List (Fin 5 × Fin 4) := []

theorem n21 : Sem (PHP 5 4) (OrbitCatalog reps) t21 c21 := by
  apply sem_leaf
  exact php_safe c21 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c22 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,1),true),((4,0),true),((4,1),true)}

def t22 : List (Fin 5 × Fin 4) := []

theorem n22 : Sem (PHP 5 4) (OrbitCatalog reps) t22 c22 := by
  apply sem_leaf
  exact php_safe c22 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c23 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,1),true),((4,0),true),((4,1),true)}

def t23 : List (Fin 5 × Fin 4) := []

theorem n23 : Sem (PHP 5 4) (OrbitCatalog reps) t23 c23 := by
  apply sem_leaf
  exact php_safe c23 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c24 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,1),true),((4,0),true),((4,1),true)}

def t24 : List (Fin 5 × Fin 4) := []

theorem n24 : Sem (PHP 5 4) (OrbitCatalog reps) t24 c24 := by
  apply sem_leaf
  exact php_safe c24 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c25 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,1),true),((4,0),true),((4,1),true)}

def t25 : List (Fin 5 × Fin 4) := []

theorem n25 : Sem (PHP 5 4) (OrbitCatalog reps) t25 c25 := by
  apply sem_leaf
  exact php_safe c25 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c26 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((4,0),true),((4,1),true)}

def t26 : List (Fin 5 × Fin 4) := []

theorem n26 : Sem (PHP 5 4) (OrbitCatalog reps) t26 c26 := by
  apply sem_leaf
  exact php_safe c26 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c27 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true)}

def t27 : List (Fin 5 × Fin 4) := []

theorem n27 : Sem (PHP 5 4) (OrbitCatalog reps) t27 c27 := by
  apply sem_leaf
  exact php_safe c27 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c28 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true)}

def t28 : List (Fin 5 × Fin 4) := []

theorem n28 : Sem (PHP 5 4) (OrbitCatalog reps) t28 c28 := by
  apply sem_leaf
  exact php_safe c28 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c29 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true)}

def t29 : List (Fin 5 × Fin 4) := []

theorem n29 : Sem (PHP 5 4) (OrbitCatalog reps) t29 c29 := by
  apply sem_leaf
  exact php_safe c29 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c30 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true)}

def t30 : List (Fin 5 × Fin 4) := []

theorem n30 : Sem (PHP 5 4) (OrbitCatalog reps) t30 c30 := by
  apply sem_leaf
  exact php_safe c30 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

def c31 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true)}

def t31 : List (Fin 5 × Fin 4) := []

theorem n31 : Sem (PHP 5 4) (OrbitCatalog reps) t31 c31 := by
  apply sem_leaf
  exact php_safe c31 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (good_php_transport p5_01234 p4_0123 u43118103050 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),false),((4,1),false)} (by decide +kernel) good43118103050) (by decide +kernel)

#print axioms n31

end RUPResearch.KernelCoverage

import KernelCoverageNode1

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c160 : Clause (Fin 5 × Fin 4) := {((3,1),false),((4,0),false),((4,2),true)}

def t160 : List (Fin 5 × Fin 4) := []

theorem n160 : Sem (PHP 5 4) (OrbitCatalog reps) t160 c160 := by
  apply sem_leaf
  exact php_safe c160 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u689889647210 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)

def c161 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),true),((4,0),false),((4,2),true)}

def t161 : List (Fin 5 × Fin 4) := []

theorem n161 : Sem (PHP 5 4) (OrbitCatalog reps) t161 c161 := by
  apply sem_subhit (M := {((2,1),false),((3,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_3012, by decide +kernel⟩
  · decide +kernel

def c162 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,2),true),((4,0),false),((4,2),true)}

def t162 : List (Fin 5 × Fin 4) := []

theorem n162 : Sem (PHP 5 4) (OrbitCatalog reps) t162 c162 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03214, p4_3012, by decide +kernel⟩
  · decide +kernel

def c163 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,2),true),((4,0),false),((4,2),true)}

def t163 : List (Fin 5 × Fin 4) := []

theorem n163 : Sem (PHP 5 4) (OrbitCatalog reps) t163 c163 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_23104, p4_3012, by decide +kernel⟩
  · decide +kernel

def c164 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,1),true),((4,2),true)}

def t164 : List (Fin 5 × Fin 4) := []

theorem n164 : Sem (PHP 5 4) (OrbitCatalog reps) t164 c164 := by
  apply sem_leaf
  exact php_safe c164 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (good_php_transport p5_01234 p4_0123 u172369775114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (by decide +kernel) good172369775114) (by decide +kernel)

def c165 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,1),true),((4,2),true)}

def t165 : List (Fin 5 × Fin 4) := []

theorem n165 : Sem (PHP 5 4) (OrbitCatalog reps) t165 c165 := by
  apply sem_leaf
  exact php_safe c165 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (good_php_transport p5_01234 p4_0123 u172369775114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (by decide +kernel) good172369775114) (by decide +kernel)

def c166 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,1),true),((4,2),true)}

def t166 : List (Fin 5 × Fin 4) := []

theorem n166 : Sem (PHP 5 4) (OrbitCatalog reps) t166 c166 := by
  apply sem_leaf
  exact php_safe c166 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (good_php_transport p5_01234 p4_0123 u172369775114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (by decide +kernel) good172369775114) (by decide +kernel)

def c167 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,1),true),((4,2),true)}

def t167 : List (Fin 5 × Fin 4) := []

theorem n167 : Sem (PHP 5 4) (OrbitCatalog reps) t167 c167 := by
  apply sem_leaf
  exact php_safe c167 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (good_php_transport p5_01234 p4_0123 u172369775114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (by decide +kernel) good172369775114) (by decide +kernel)

def c168 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,1),true),((4,2),true)}

def t168 : List (Fin 5 × Fin 4) := []

theorem n168 : Sem (PHP 5 4) (OrbitCatalog reps) t168 c168 := by
  apply sem_leaf
  exact php_safe c168 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (good_php_transport p5_01234 p4_0123 u172369775114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (by decide +kernel) good172369775114) (by decide +kernel)

def c169 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,1),true),((4,2),true)}

def t169 : List (Fin 5 × Fin 4) := []

theorem n169 : Sem (PHP 5 4) (OrbitCatalog reps) t169 c169 := by
  apply sem_leaf
  exact php_safe c169 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (good_php_transport p5_01234 p4_0123 u172369775114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (by decide +kernel) good172369775114) (by decide +kernel)

def c170 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,1),true),((4,2),true)}

def t170 : List (Fin 5 × Fin 4) := []

theorem n170 : Sem (PHP 5 4) (OrbitCatalog reps) t170 c170 := by
  apply sem_leaf
  exact php_safe c170 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (good_php_transport p5_01234 p4_0123 u172369775114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (by decide +kernel) good172369775114) (by decide +kernel)

def c171 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,2),true),((4,1),true),((4,2),true)}

def t171 : List (Fin 5 × Fin 4) := []

theorem n171 : Sem (PHP 5 4) (OrbitCatalog reps) t171 c171 := by
  apply sem_leaf
  exact php_safe c171 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (good_php_transport p5_01234 p4_0123 u172371347978 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (by decide +kernel) good172371347978) (by decide +kernel)

def c172 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,1),true),((4,2),true)}

def t172 : List (Fin 5 × Fin 4) := []

theorem n172 : Sem (PHP 5 4) (OrbitCatalog reps) t172 c172 := by
  apply sem_leaf
  exact php_safe c172 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (good_php_transport p5_01234 p4_0123 u172371347978 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,1),false),((4,2),false)} (by decide +kernel) good172371347978) (by decide +kernel)

def c173 : Clause (Fin 5 × Fin 4) := {((4,0),true),((4,1),true),((4,2),true)}

def t173 : List (Fin 5 × Fin 4) := []

theorem n173 : Sem (PHP 5 4) (OrbitCatalog reps) t173 c173 := by
  apply sem_leaf
  exact php_safe c173 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_01234 p4_3012 u726017903114 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) good726017903114) (by decide +kernel)

def c174 : Clause (Fin 5 × Fin 4) := {((3,0),true),((4,0),true),((4,1),true),((4,2),true)}

def t174 : List (Fin 5 × Fin 4) := []

theorem n174 : Sem (PHP 5 4) (OrbitCatalog reps) t174 c174 := by
  apply sem_leaf
  exact php_safe c174 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_01234 p4_3012 u726017903114 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) good726017903114) (by decide +kernel)

def c175 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((4,0),true),((4,1),true),((4,2),true)}

def t175 : List (Fin 5 × Fin 4) := []

theorem n175 : Sem (PHP 5 4) (OrbitCatalog reps) t175 c175 := by
  apply sem_leaf
  exact php_safe c175 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_01234 p4_3012 u726017903114 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) good726017903114) (by decide +kernel)

def c176 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,1),true),((4,2),true)}

def t176 : List (Fin 5 × Fin 4) := []

theorem n176 : Sem (PHP 5 4) (OrbitCatalog reps) t176 c176 := by
  apply sem_leaf
  exact php_safe c176 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_01234 p4_3012 u726017903114 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) good726017903114) (by decide +kernel)

def c177 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,1),true),((4,2),true)}

def t177 : List (Fin 5 × Fin 4) := []

theorem n177 : Sem (PHP 5 4) (OrbitCatalog reps) t177 c177 := by
  apply sem_leaf
  exact php_safe c177 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_01234 p4_3012 u726017903114 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) good726017903114) (by decide +kernel)

def c178 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t178 : List (Fin 5 × Fin 4) := []

theorem n178 : Sem (PHP 5 4) (OrbitCatalog reps) t178 c178 := by
  apply sem_leaf
  exact php_safe c178 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_01234 p4_3012 u726420556298 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) good726420556298) (by decide +kernel)

def c179 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t179 : List (Fin 5 × Fin 4) := []

theorem n179 : Sem (PHP 5 4) (OrbitCatalog reps) t179 c179 := by
  apply sem_leaf
  exact php_safe c179 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_01234 p4_3012 u726420556298 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) good726420556298) (by decide +kernel)

def c180 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t180 : List (Fin 5 × Fin 4) := []

theorem n180 : Sem (PHP 5 4) (OrbitCatalog reps) t180 c180 := by
  apply sem_leaf
  exact php_safe c180 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_01234 p4_3012 u726420556298 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) good726420556298) (by decide +kernel)

def c181 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t181 : List (Fin 5 × Fin 4) := []

theorem n181 : Sem (PHP 5 4) (OrbitCatalog reps) t181 c181 := by
  apply sem_leaf
  exact php_safe c181 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_01234 p4_3012 u726422129162 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,1),false),((2,3),false),((3,1),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) good726422129162) (by decide +kernel)

def c182 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t182 : List (Fin 5 × Fin 4) := []

theorem n182 : Sem (PHP 5 4) (OrbitCatalog reps) t182 c182 := by
  apply sem_leaf
  exact php_safe c182 {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_43012 p4_0123 RUPResearch.KernelBase.u689889647210 {((0,2),false),((0,3),false),((1,2),false),((1,3),false),((2,2),false),((2,3),false),((3,0),false),((3,1),false),((3,2),true),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)

def c183 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t183 : List (Fin 5 × Fin 4) := []

theorem n183 : Sem (PHP 5 4) (OrbitCatalog reps) t183 c183 := by
  apply sem_subhit (M := {((2,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01234, p4_3210, by decide +kernel⟩
  · decide +kernel

def c184 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t184 : List (Fin 5 × Fin 4) := []

theorem n184 : Sem (PHP 5 4) (OrbitCatalog reps) t184 c184 := by
  apply sem_subhit (M := {((1,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_02134, p4_3210, by decide +kernel⟩
  · decide +kernel

def c185 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t185 : List (Fin 5 × Fin 4) := []

theorem n185 : Sem (PHP 5 4) (OrbitCatalog reps) t185 c185 := by
  apply sem_subhit (M := {((0,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_12034, p4_3210, by decide +kernel⟩
  · decide +kernel

def c186 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t186 : List (Fin 5 × Fin 4) := []

theorem n186 : Sem (PHP 5 4) (OrbitCatalog reps) t186 c186 := by
  apply sem_subhit (M := {((1,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_02134, p4_3210, by decide +kernel⟩
  · decide +kernel

def c187 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t187 : List (Fin 5 × Fin 4) := []

theorem n187 : Sem (PHP 5 4) (OrbitCatalog reps) t187 c187 := by
  apply sem_subhit (M := {((0,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_12034, p4_3210, by decide +kernel⟩
  · decide +kernel

def c188 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t188 : List (Fin 5 × Fin 4) := []

theorem n188 : Sem (PHP 5 4) (OrbitCatalog reps) t188 c188 := by
  apply sem_subhit (M := {((2,0),true),((2,1),true),((3,0),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01324, p4_3210, by decide +kernel⟩
  · decide +kernel

def c189 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t189 : List (Fin 5 × Fin 4) := []

theorem n189 : Sem (PHP 5 4) (OrbitCatalog reps) t189 c189 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,1),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_3210, by decide +kernel⟩
  · decide +kernel

def c190 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t190 : List (Fin 5 × Fin 4) := []

theorem n190 : Sem (PHP 5 4) (OrbitCatalog reps) t190 c190 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_3210, by decide +kernel⟩
  · decide +kernel

def c191 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t191 : List (Fin 5 × Fin 4) := []

theorem n191 : Sem (PHP 5 4) (OrbitCatalog reps) t191 c191 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_3210, by decide +kernel⟩
  · decide +kernel

def c192 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t192 : List (Fin 5 × Fin 4) := []

theorem n192 : Sem (PHP 5 4) (OrbitCatalog reps) t192 c192 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03214, p4_3210, by decide +kernel⟩
  · decide +kernel

def c193 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t193 : List (Fin 5 × Fin 4) := []

theorem n193 : Sem (PHP 5 4) (OrbitCatalog reps) t193 c193 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_3210, by decide +kernel⟩
  · decide +kernel

def c194 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,2),true)}

def t194 : List (Fin 5 × Fin 4) := []

theorem n194 : Sem (PHP 5 4) (OrbitCatalog reps) t194 c194 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((4,0),true),((4,1),true),((4,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23104, p4_3210, by decide +kernel⟩
  · decide +kernel

def c195 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,2),true),((4,0),true),((4,1),true),((4,2),true)}

def t195 : List (Fin 5 × Fin 4) := []

theorem n195 : Sem (PHP 5 4) (OrbitCatalog reps) t195 c195 := by
  apply sem_leaf
  exact php_safe c195 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,1),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_01243 p4_3012 u561183328778 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,1),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) good561183328778) (by decide +kernel)

def c196 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,2),true),((4,0),true),((4,1),true),((4,2),true)}

def t196 : List (Fin 5 × Fin 4) := []

theorem n196 : Sem (PHP 5 4) (OrbitCatalog reps) t196 c196 := by
  apply sem_leaf
  exact php_safe c196 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,1),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (good_php_transport p5_01243 p4_3012 u561183328778 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,1),false),((2,3),false),((3,2),false),((3,3),false),((4,0),false),((4,1),false),((4,2),false),((4,3),true)} (by decide +kernel) good561183328778) (by decide +kernel)

def c197 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),true),((4,2),true)}

def t197 : List (Fin 5 × Fin 4) := []

theorem n197 : Sem (PHP 5 4) (OrbitCatalog reps) t197 c197 := by
  apply sem_leaf
  exact php_safe c197 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u726017903114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) good726017903114) (by decide +kernel)

def c198 : Clause (Fin 5 × Fin 4) := {((3,1),true),((4,0),false),((4,1),true),((4,2),true)}

def t198 : List (Fin 5 × Fin 4) := []

theorem n198 : Sem (PHP 5 4) (OrbitCatalog reps) t198 c198 := by
  apply sem_leaf
  exact php_safe c198 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u726017903114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) good726017903114) (by decide +kernel)

def c199 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((4,0),false),((4,1),true),((4,2),true)}

def t199 : List (Fin 5 × Fin 4) := []

theorem n199 : Sem (PHP 5 4) (OrbitCatalog reps) t199 c199 := by
  apply sem_leaf
  exact php_safe c199 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u726017903114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) good726017903114) (by decide +kernel)

def c200 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((4,0),false),((4,1),true),((4,2),true)}

def t200 : List (Fin 5 × Fin 4) := []

theorem n200 : Sem (PHP 5 4) (OrbitCatalog reps) t200 c200 := by
  apply sem_leaf
  exact php_safe c200 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u726017903114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) good726017903114) (by decide +kernel)

def c201 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((4,0),false),((4,1),true),((4,2),true)}

def t201 : List (Fin 5 × Fin 4) := []

theorem n201 : Sem (PHP 5 4) (OrbitCatalog reps) t201 c201 := by
  apply sem_leaf
  exact php_safe c201 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u726017903114 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) good726017903114) (by decide +kernel)

def c202 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t202 : List (Fin 5 × Fin 4) := []

theorem n202 : Sem (PHP 5 4) (OrbitCatalog reps) t202 c202 := by
  apply sem_leaf
  exact php_safe c202 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u726420556298 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) good726420556298) (by decide +kernel)

def c203 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t203 : List (Fin 5 × Fin 4) := []

theorem n203 : Sem (PHP 5 4) (OrbitCatalog reps) t203 c203 := by
  apply sem_leaf
  exact php_safe c203 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u726420556298 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) good726420556298) (by decide +kernel)

def c204 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t204 : List (Fin 5 × Fin 4) := []

theorem n204 : Sem (PHP 5 4) (OrbitCatalog reps) t204 c204 := by
  apply sem_leaf
  exact php_safe c204 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u726420556298 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) good726420556298) (by decide +kernel)

def c205 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t205 : List (Fin 5 × Fin 4) := []

theorem n205 : Sem (PHP 5 4) (OrbitCatalog reps) t205 c205 := by
  apply sem_leaf
  exact php_safe c205 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u726422129162 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) good726422129162) (by decide +kernel)

def c206 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t206 : List (Fin 5 × Fin 4) := []

theorem n206 : Sem (PHP 5 4) (OrbitCatalog reps) t206 c206 := by
  apply sem_leaf
  exact php_safe c206 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_34012 p4_1203 RUPResearch.KernelBase.u689889647210 {((0,0),false),((0,3),false),((1,0),false),((1,3),false),((2,0),false),((2,3),false),((3,0),false),((3,1),false),((3,2),false),((3,3),true),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)

def c207 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t207 : List (Fin 5 × Fin 4) := []

theorem n207 : Sem (PHP 5 4) (OrbitCatalog reps) t207 c207 := by
  apply sem_subhit (M := {((2,1),true),((3,1),true),((3,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_3021, by decide +kernel⟩
  · decide +kernel

def c208 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t208 : List (Fin 5 × Fin 4) := []

theorem n208 : Sem (PHP 5 4) (OrbitCatalog reps) t208 c208 := by
  apply sem_subhit (M := {((1,1),true),((3,1),true),((3,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_3021, by decide +kernel⟩
  · decide +kernel

def c209 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t209 : List (Fin 5 × Fin 4) := []

theorem n209 : Sem (PHP 5 4) (OrbitCatalog reps) t209 c209 := by
  apply sem_subhit (M := {((0,1),true),((3,1),true),((3,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_3021, by decide +kernel⟩
  · decide +kernel

def c210 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t210 : List (Fin 5 × Fin 4) := []

theorem n210 : Sem (PHP 5 4) (OrbitCatalog reps) t210 c210 := by
  apply sem_subhit (M := {((1,1),true),((3,1),true),((3,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_3021, by decide +kernel⟩
  · decide +kernel

def c211 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t211 : List (Fin 5 × Fin 4) := []

theorem n211 : Sem (PHP 5 4) (OrbitCatalog reps) t211 c211 := by
  apply sem_subhit (M := {((0,1),true),((3,1),true),((3,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_3021, by decide +kernel⟩
  · decide +kernel

def c212 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t212 : List (Fin 5 × Fin 4) := []

theorem n212 : Sem (PHP 5 4) (OrbitCatalog reps) t212 c212 := by
  apply sem_subhit (M := {((2,1),true),((2,2),true),((3,1),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_3021, by decide +kernel⟩
  · decide +kernel

def c213 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t213 : List (Fin 5 × Fin 4) := []

theorem n213 : Sem (PHP 5 4) (OrbitCatalog reps) t213 c213 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_3021, by decide +kernel⟩
  · decide +kernel

def c214 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t214 : List (Fin 5 × Fin 4) := []

theorem n214 : Sem (PHP 5 4) (OrbitCatalog reps) t214 c214 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_3021, by decide +kernel⟩
  · decide +kernel

def c215 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t215 : List (Fin 5 × Fin 4) := []

theorem n215 : Sem (PHP 5 4) (OrbitCatalog reps) t215 c215 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_3021, by decide +kernel⟩
  · decide +kernel

def c216 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t216 : List (Fin 5 × Fin 4) := []

theorem n216 : Sem (PHP 5 4) (OrbitCatalog reps) t216 c216 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_3021, by decide +kernel⟩
  · decide +kernel

def c217 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t217 : List (Fin 5 × Fin 4) := []

theorem n217 : Sem (PHP 5 4) (OrbitCatalog reps) t217 c217 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_3021, by decide +kernel⟩
  · decide +kernel

def c218 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,0),false),((4,1),true),((4,2),true)}

def t218 : List (Fin 5 × Fin 4) := []

theorem n218 : Sem (PHP 5 4) (OrbitCatalog reps) t218 c218 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_3021, by decide +kernel⟩
  · decide +kernel

def c219 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,2),true),((4,1),false),((4,2),true)}

def t219 : List (Fin 5 × Fin 4) := []

theorem n219 : Sem (PHP 5 4) (OrbitCatalog reps) t219 c219 := by
  apply sem_leaf
  exact php_safe c219 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)} (good_php_transport p5_43012 p4_2301 RUPResearch.KernelBase.u689889647210 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),true),((3,1),false),((3,2),false),((3,3),false),((4,0),false),((4,1),true),((4,2),false),((4,3),false)} (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)

def c220 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),false),((3,2),true),((4,1),false),((4,2),true)}

def t220 : List (Fin 5 × Fin 4) := []

theorem n220 : Sem (PHP 5 4) (OrbitCatalog reps) t220 c220 := by
  apply sem_subhit (M := {((2,2),true),((3,0),false),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_3012, by decide +kernel⟩
  · decide +kernel

def c221 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),false),((3,2),true),((4,1),false),((4,2),true)}

def t221 : List (Fin 5 × Fin 4) := []

theorem n221 : Sem (PHP 5 4) (OrbitCatalog reps) t221 c221 := by
  apply sem_subhit (M := {((1,2),true),((3,0),false),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_3012, by decide +kernel⟩
  · decide +kernel

def c222 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),false),((3,2),true),((4,1),false),((4,2),true)}

def t222 : List (Fin 5 × Fin 4) := []

theorem n222 : Sem (PHP 5 4) (OrbitCatalog reps) t222 c222 := by
  apply sem_subhit (M := {((0,2),true),((3,0),false),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_3012, by decide +kernel⟩
  · decide +kernel

def c223 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),false),((4,2),true)}

def t223 : List (Fin 5 × Fin 4) := []

theorem n223 : Sem (PHP 5 4) (OrbitCatalog reps) t223 c223 := by
  apply sem_leaf
  exact php_safe c223 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),true),((4,2),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u708838033930 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),false),((4,0),true),((4,1),true),((4,2),false),((4,3),false)} (by decide +kernel) good708838033930) (by decide +kernel)

def c224 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,0),false),((4,1),false),((4,2),true)}

def t224 : List (Fin 5 × Fin 4) := []

theorem n224 : Sem (PHP 5 4) (OrbitCatalog reps) t224 c224 := by
  apply sem_subhit (M := {((3,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c225 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,0),false),((4,1),false),((4,2),true)}

def t225 : List (Fin 5 × Fin 4) := []

theorem n225 : Sem (PHP 5 4) (OrbitCatalog reps) t225 c225 := by
  apply sem_subhit (M := {((2,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01324, p4_3012, by decide +kernel⟩
  · decide +kernel

def c226 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,0),false),((4,1),false),((4,2),true)}

def t226 : List (Fin 5 × Fin 4) := []

theorem n226 : Sem (PHP 5 4) (OrbitCatalog reps) t226 c226 := by
  apply sem_subhit (M := {((1,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_02314, p4_3012, by decide +kernel⟩
  · decide +kernel

def c227 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((4,0),false),((4,1),false),((4,2),true)}

def t227 : List (Fin 5 × Fin 4) := []

theorem n227 : Sem (PHP 5 4) (OrbitCatalog reps) t227 c227 := by
  apply sem_subhit (M := {((0,2),true),((4,0),false),((4,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_12304, p4_3012, by decide +kernel⟩
  · decide +kernel

def c228 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,1),false),((4,2),false)}

def t228 : List (Fin 5 × Fin 4) := []

theorem n228 : Sem (PHP 5 4) (OrbitCatalog reps) t228 c228 := by
  apply sem_subhit (M := {((2,0),false),((3,1),false),((4,2),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_01432, p4_3012, by decide +kernel⟩
  · decide +kernel

def c229 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),false),((4,2),false)}

def t229 : List (Fin 5 × Fin 4) := []

theorem n229 : Sem (PHP 5 4) (OrbitCatalog reps) t229 c229 := by
  apply sem_subhit (M := {((3,0),false),((3,1),false),((4,2),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01243, p4_3012, by decide +kernel⟩
  · decide +kernel

def c230 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),false),((4,2),false)}

def t230 : List (Fin 5 × Fin 4) := []

theorem n230 : Sem (PHP 5 4) (OrbitCatalog reps) t230 c230 := by
  apply sem_subhit (M := {((4,0),false),((4,1),false),((4,2),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c231 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,2),true),((4,3),true)}

def t231 : List (Fin 5 × Fin 4) := []

theorem n231 : Sem (PHP 5 4) (OrbitCatalog reps) t231 c231 := by
  apply sem_leaf
  exact php_safe c231 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c232 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,2),true),((4,3),true)}

def t232 : List (Fin 5 × Fin 4) := []

theorem n232 : Sem (PHP 5 4) (OrbitCatalog reps) t232 c232 := by
  apply sem_leaf
  exact php_safe c232 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c233 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,1),true),((3,2),true),((4,3),true)}

def t233 : List (Fin 5 × Fin 4) := []

theorem n233 : Sem (PHP 5 4) (OrbitCatalog reps) t233 c233 := by
  apply sem_leaf
  exact php_safe c233 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_02314 p4_0123 u561183328778 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good561183328778) (by decide +kernel)

def c234 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((2,1),true),((3,2),true),((4,3),true)}

def t234 : List (Fin 5 × Fin 4) := []

theorem n234 : Sem (PHP 5 4) (OrbitCatalog reps) t234 c234 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c234 ((0,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c235 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true),((2,1),true),((3,2),true),((4,3),true)}

def t235 : List (Fin 5 × Fin 4) := []

theorem n235 : Sem (PHP 5 4) (OrbitCatalog reps) t235 c235 := by
  apply sem_leaf
  exact php_safe c235 {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_12304 p4_0123 u561183328778 {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good561183328778) (by decide +kernel)

def c236 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,2),true),((4,3),true)}

def t236 : List (Fin 5 × Fin 4) := []

theorem n236 : Sem (PHP 5 4) (OrbitCatalog reps) t236 c236 := by
  apply sem_leaf
  exact php_safe c236 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c237 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,2),true),((4,3),true)}

def t237 : List (Fin 5 × Fin 4) := []

theorem n237 : Sem (PHP 5 4) (OrbitCatalog reps) t237 c237 := by
  apply sem_leaf
  exact php_safe c237 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c238 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,2),true),((4,3),true)}

def t238 : List (Fin 5 × Fin 4) := []

theorem n238 : Sem (PHP 5 4) (OrbitCatalog reps) t238 c238 := by
  apply sem_leaf
  exact php_safe c238 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c239 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((4,3),true)}

def t239 : List (Fin 5 × Fin 4) := []

theorem n239 : Sem (PHP 5 4) (OrbitCatalog reps) t239 c239 := by
  apply sem_leaf
  exact php_safe c239 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c240 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((4,3),true)}

def t240 : List (Fin 5 × Fin 4) := []

theorem n240 : Sem (PHP 5 4) (OrbitCatalog reps) t240 c240 := by
  apply sem_leaf
  exact php_safe c240 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c241 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((4,3),true)}

def t241 : List (Fin 5 × Fin 4) := []

theorem n241 : Sem (PHP 5 4) (OrbitCatalog reps) t241 c241 := by
  apply sem_leaf
  exact php_safe c241 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c242 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((4,3),true)}

def t242 : List (Fin 5 × Fin 4) := []

theorem n242 : Sem (PHP 5 4) (OrbitCatalog reps) t242 c242 := by
  apply sem_leaf
  exact php_safe c242 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c243 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((3,2),true),((4,3),true)}

def t243 : List (Fin 5 × Fin 4) := []

theorem n243 : Sem (PHP 5 4) (OrbitCatalog reps) t243 c243 := by
  apply sem_leaf
  exact php_safe c243 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01324 p4_0123 u561183328778 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good561183328778) (by decide +kernel)

def c244 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true),((3,2),true),((4,3),true)}

def t244 : List (Fin 5 × Fin 4) := []

theorem n244 : Sem (PHP 5 4) (OrbitCatalog reps) t244 c244 := by
  apply sem_leaf
  exact php_safe c244 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01324 p4_0123 u561183328778 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good561183328778) (by decide +kernel)

def c245 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),false),((2,1),true),((3,2),true),((4,3),true)}

def t245 : List (Fin 5 × Fin 4) := []

theorem n245 : Sem (PHP 5 4) (OrbitCatalog reps) t245 c245 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c245 ((0,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((2,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c246 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true),((3,2),true),((4,3),true)}

def t246 : List (Fin 5 × Fin 4) := []

theorem n246 : Sem (PHP 5 4) (OrbitCatalog reps) t246 c246 := by
  apply sem_leaf
  exact php_safe c246 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01324 p4_0123 u561183328778 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),true),((2,1),false),((2,2),false),((2,3),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good561183328778) (by decide +kernel)

def c247 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,1),false),((3,2),true),((4,3),true)}

def t247 : List (Fin 5 × Fin 4) := []

theorem n247 : Sem (PHP 5 4) (OrbitCatalog reps) t247 c247 := by
  apply sem_subhit (M := {((1,0),false),((2,1),false),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_3012, by decide +kernel⟩
  · decide +kernel

def c248 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((2,1),false),((3,2),true),((4,3),true)}

def t248 : List (Fin 5 × Fin 4) := []

theorem n248 : Sem (PHP 5 4) (OrbitCatalog reps) t248 c248 := by
  apply sem_subhit (M := {((1,0),false),((2,1),false),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_3012, by decide +kernel⟩
  · decide +kernel

def c249 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((3,2),true),((4,3),true)}

def t249 : List (Fin 5 × Fin 4) := []

theorem n249 : Sem (PHP 5 4) (OrbitCatalog reps) t249 c249 := by
  apply sem_subhit (M := {((2,0),false),((2,1),false),((3,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_3012, by decide +kernel⟩
  · decide +kernel

def c250 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),true),((3,2),true),((4,3),true)}

def t250 : List (Fin 5 × Fin 4) := []

theorem n250 : Sem (PHP 5 4) (OrbitCatalog reps) t250 c250 := by
  apply sem_leaf
  exact php_safe c250 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c251 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,2),true),((3,2),true),((4,3),true)}

def t251 : List (Fin 5 × Fin 4) := []

theorem n251 : Sem (PHP 5 4) (OrbitCatalog reps) t251 c251 := by
  apply sem_leaf
  exact php_safe c251 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c252 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,2),true),((4,3),true)}

def t252 : List (Fin 5 × Fin 4) := []

theorem n252 : Sem (PHP 5 4) (OrbitCatalog reps) t252 c252 := by
  apply sem_leaf
  exact php_safe c252 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c253 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,2),true),((3,2),true),((4,3),true)}

def t253 : List (Fin 5 × Fin 4) := []

theorem n253 : Sem (PHP 5 4) (OrbitCatalog reps) t253 c253 := by
  apply sem_leaf
  exact php_safe c253 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_23014 p4_0213 u561183328778 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good561183328778) (by decide +kernel)

def c254 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((2,2),true),((3,2),true),((4,3),true)}

def t254 : List (Fin 5 × Fin 4) := []

theorem n254 : Sem (PHP 5 4) (OrbitCatalog reps) t254 c254 := by
  apply sem_leaf
  exact php_safe c254 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_23014 p4_0213 u561183328778 {((0,0),false),((0,1),false),((1,0),true),((1,1),false),((1,2),false),((1,3),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good561183328778) (by decide +kernel)

def c255 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),false),((2,2),true),((3,2),true),((4,3),true)}

def t255 : List (Fin 5 × Fin 4) := []

theorem n255 : Sem (PHP 5 4) (OrbitCatalog reps) t255 c255 := by
  apply sem_subhit (M := {((0,0),false),((1,1),false),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_3012, by decide +kernel⟩
  · decide +kernel

def c256 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((2,2),true),((3,2),true),((4,3),true)}

def t256 : List (Fin 5 × Fin 4) := []

theorem n256 : Sem (PHP 5 4) (OrbitCatalog reps) t256 c256 := by
  apply sem_subhit (M := {((1,0),false),((1,1),false),((2,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_3012, by decide +kernel⟩
  · decide +kernel

def c257 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),true),((3,2),true),((4,3),true)}

def t257 : List (Fin 5 × Fin 4) := []

theorem n257 : Sem (PHP 5 4) (OrbitCatalog reps) t257 c257 := by
  apply sem_leaf
  exact php_safe c257 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_12304 p4_0213 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c258 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,2),true),((2,2),true),((3,2),true),((4,3),true)}

def t258 : List (Fin 5 × Fin 4) := []

theorem n258 : Sem (PHP 5 4) (OrbitCatalog reps) t258 c258 := by
  apply sem_leaf
  exact php_safe c258 {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_12340 p4_0231 u726420556298 {((0,0),true),((0,1),false),((0,2),false),((0,3),false),((1,0),false),((1,2),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good726420556298) (by decide +kernel)

def c259 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((1,2),true),((2,2),true),((3,2),true),((4,3),true)}

def t259 : List (Fin 5 × Fin 4) := []

theorem n259 : Sem (PHP 5 4) (OrbitCatalog reps) t259 c259 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3012, by decide +kernel⟩
  · decide +kernel

def c260 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t260 : List (Fin 5 × Fin 4) := []

theorem n260 : Sem (PHP 5 4) (OrbitCatalog reps) t260 c260 := by
  apply sem_leaf
  exact php_safe c260 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c261 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t261 : List (Fin 5 × Fin 4) := []

theorem n261 : Sem (PHP 5 4) (OrbitCatalog reps) t261 c261 := by
  apply sem_leaf
  exact php_safe c261 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c262 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t262 : List (Fin 5 × Fin 4) := []

theorem n262 : Sem (PHP 5 4) (OrbitCatalog reps) t262 c262 := by
  apply sem_leaf
  exact php_safe c262 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c263 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t263 : List (Fin 5 × Fin 4) := []

theorem n263 : Sem (PHP 5 4) (OrbitCatalog reps) t263 c263 := by
  apply sem_leaf
  exact php_safe c263 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c264 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t264 : List (Fin 5 × Fin 4) := []

theorem n264 : Sem (PHP 5 4) (OrbitCatalog reps) t264 c264 := by
  apply sem_leaf
  exact php_safe c264 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c265 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t265 : List (Fin 5 × Fin 4) := []

theorem n265 : Sem (PHP 5 4) (OrbitCatalog reps) t265 c265 := by
  apply sem_leaf
  exact php_safe c265 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c266 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t266 : List (Fin 5 × Fin 4) := []

theorem n266 : Sem (PHP 5 4) (OrbitCatalog reps) t266 c266 := by
  apply sem_leaf
  exact php_safe c266 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c267 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t267 : List (Fin 5 × Fin 4) := []

theorem n267 : Sem (PHP 5 4) (OrbitCatalog reps) t267 c267 := by
  apply sem_leaf
  exact php_safe c267 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c268 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t268 : List (Fin 5 × Fin 4) := []

theorem n268 : Sem (PHP 5 4) (OrbitCatalog reps) t268 c268 := by
  apply sem_leaf
  exact php_safe c268 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c269 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t269 : List (Fin 5 × Fin 4) := []

theorem n269 : Sem (PHP 5 4) (OrbitCatalog reps) t269 c269 := by
  apply sem_leaf
  exact php_safe c269 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558916831754 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558916831754) (by decide +kernel)

def c270 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),true),((3,2),true),((4,3),true)}

def t270 : List (Fin 5 × Fin 4) := []

theorem n270 : Sem (PHP 5 4) (OrbitCatalog reps) t270 c270 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c270 ((4,3),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c271 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),false),((3,0),true),((3,2),true),((4,3),true)}

def t271 : List (Fin 5 × Fin 4) := []

theorem n271 : Sem (PHP 5 4) (OrbitCatalog reps) t271 c271 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3120, by decide +kernel⟩
  · decide +kernel

def c272 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),false),((3,0),true),((3,2),true),((4,3),true)}

def t272 : List (Fin 5 × Fin 4) := []

theorem n272 : Sem (PHP 5 4) (OrbitCatalog reps) t272 c272 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c273 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),false),((3,0),true),((3,2),true),((4,3),true)}

def t273 : List (Fin 5 × Fin 4) := []

theorem n273 : Sem (PHP 5 4) (OrbitCatalog reps) t273 c273 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c273 ((1,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c274 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),false),((3,0),true),((3,2),true),((4,3),true)}

def t274 : List (Fin 5 × Fin 4) := []

theorem n274 : Sem (PHP 5 4) (OrbitCatalog reps) t274 c274 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c275 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,3),true)}

def t275 : List (Fin 5 × Fin 4) := []

theorem n275 : Sem (PHP 5 4) (OrbitCatalog reps) t275 c275 := by
  apply sem_redundant (l := ((4,3),true)) (by decide +kernel)
  exact php_redundant_trace c275 ((4,3),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,3),true)),({((3,3),false),((4,3),false)},((4,3),false))] (by decide +kernel) (by decide +kernel)

def c276 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,3),true)}

def t276 : List (Fin 5 × Fin 4) := []

theorem n276 : Sem (PHP 5 4) (OrbitCatalog reps) t276 c276 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_3120, by decide +kernel⟩
  · decide +kernel

def c277 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,3),true)}

def t277 : List (Fin 5 × Fin 4) := []

theorem n277 : Sem (PHP 5 4) (OrbitCatalog reps) t277 c277 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c278 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,3),true)}

def t278 : List (Fin 5 × Fin 4) := []

theorem n278 : Sem (PHP 5 4) (OrbitCatalog reps) t278 c278 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c278 ((1,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c279 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),false),((3,0),true),((3,2),true),((4,3),true)}

def t279 : List (Fin 5 × Fin 4) := []

theorem n279 : Sem (PHP 5 4) (OrbitCatalog reps) t279 c279 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_3120, by decide +kernel⟩
  · decide +kernel

def c280 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t280 : List (Fin 5 × Fin 4) := []

theorem n280 : Sem (PHP 5 4) (OrbitCatalog reps) t280 c280 := by
  apply sem_leaf
  exact php_safe c280 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c281 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t281 : List (Fin 5 × Fin 4) := []

theorem n281 : Sem (PHP 5 4) (OrbitCatalog reps) t281 c281 := by
  apply sem_leaf
  exact php_safe c281 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

def c282 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t282 : List (Fin 5 × Fin 4) := []

theorem n282 : Sem (PHP 5 4) (OrbitCatalog reps) t282 c282 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_3120, by decide +kernel⟩
  · decide +kernel

def c283 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t283 : List (Fin 5 × Fin 4) := []

theorem n283 : Sem (PHP 5 4) (OrbitCatalog reps) t283 c283 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_3102, by decide +kernel⟩
  · decide +kernel

def c284 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t284 : List (Fin 5 × Fin 4) := []

theorem n284 : Sem (PHP 5 4) (OrbitCatalog reps) t284 c284 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_3120, by decide +kernel⟩
  · decide +kernel

def c285 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),false),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t285 : List (Fin 5 × Fin 4) := []

theorem n285 : Sem (PHP 5 4) (OrbitCatalog reps) t285 c285 := by
  apply sem_subhit (M := {((1,1),false),((2,2),true),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_3102, by decide +kernel⟩
  · decide +kernel

def c286 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t286 : List (Fin 5 × Fin 4) := []

theorem n286 : Sem (PHP 5 4) (OrbitCatalog reps) t286 c286 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((3,0),true),((3,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_3102, by decide +kernel⟩
  · decide +kernel

def c287 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t287 : List (Fin 5 × Fin 4) := []

theorem n287 : Sem (PHP 5 4) (OrbitCatalog reps) t287 c287 := by
  apply sem_leaf
  exact php_safe c287 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u558918404618 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,2),false),((3,0),false),((3,2),false),((4,0),false),((4,3),false)} (by decide +kernel) good558918404618) (by decide +kernel)

#print axioms n287

end RUPResearch.KernelCoverage

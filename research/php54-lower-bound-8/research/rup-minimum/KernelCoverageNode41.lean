import KernelCoverageNode40

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c5152 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true)}

def t5152 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5152 : Sem (PHP 5 4) (OrbitCatalog reps) t5152 c5152 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n5057)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5119)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5072)

def c5153 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true)}

def t5153 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5153 : Sem (PHP 5 4) (OrbitCatalog reps) t5153 c5153 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n5086)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5133)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n5089)

def c5154 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true)}

def t5154 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5154 : Sem (PHP 5 4) (OrbitCatalog reps) t5154 c5154 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5059)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5121)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5074)

def c5155 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true)}

def t5155 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5155 : Sem (PHP 5 4) (OrbitCatalog reps) t5155 c5155 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n5063)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5125)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5078)

def c5156 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true)}

def t5156 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5156 : Sem (PHP 5 4) (OrbitCatalog reps) t5156 c5156 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n5064)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5126)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5079)

def c5157 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true)}

def t5157 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5157 : Sem (PHP 5 4) (OrbitCatalog reps) t5157 c5157 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5091)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5135)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5097)

def c5158 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true)}

def t5158 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5158 : Sem (PHP 5 4) (OrbitCatalog reps) t5158 c5158 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5092)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5136)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5098)

def c5159 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),false)}

def t5159 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5159 : Sem (PHP 5 4) (OrbitCatalog reps) t5159 c5159 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n5087)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5134)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n5090)

def c5160 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false)}

def t5160 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5160 : Sem (PHP 5 4) (OrbitCatalog reps) t5160 c5160 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5103)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5141)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5104)

def c5161 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true)}

def t5161 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5161 : Sem (PHP 5 4) (OrbitCatalog reps) t5161 c5161 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n5060)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5122)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5075)

def c5162 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,2),true)}

def t5162 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5162 : Sem (PHP 5 4) (OrbitCatalog reps) t5162 c5162 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n5093)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5137)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n5099)

def c5163 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((1,2),true)}

def t5163 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5163 : Sem (PHP 5 4) (OrbitCatalog reps) t5163 c5163 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5164 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true)}

def t5164 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5164 : Sem (PHP 5 4) (OrbitCatalog reps) t5164 c5164 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n5065)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5127)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5080)

def c5165 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true)}

def t5165 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5165 : Sem (PHP 5 4) (OrbitCatalog reps) t5165 c5165 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3102 (by decide +kernel) (by decide +kernel) n5061)
  · exact (sem_grid_rename reps p5_01234 p4_3102 (by decide +kernel) (by decide +kernel) n5123)
  · exact (sem_grid_rename reps p5_01234 p4_3102 (by decide +kernel) (by decide +kernel) n5076)

def c5166 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true)}

def t5166 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5166 : Sem (PHP 5 4) (OrbitCatalog reps) t5166 c5166 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n5066)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5128)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5081)

def c5167 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),false),((1,2),true)}

def t5167 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5167 : Sem (PHP 5 4) (OrbitCatalog reps) t5167 c5167 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3102 (by decide +kernel) (by decide +kernel) n5094)
  · exact (sem_grid_rename reps p5_01234 p4_3102 (by decide +kernel) (by decide +kernel) n5138)
  · exact (sem_grid_rename reps p5_02134 p4_3102 (by decide +kernel) (by decide +kernel) n5100)

def c5168 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true)}

def t5168 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5168 : Sem (PHP 5 4) (OrbitCatalog reps) t5168 c5168 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5067)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5129)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5082)

def c5169 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true)}

def t5169 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5169 : Sem (PHP 5 4) (OrbitCatalog reps) t5169 c5169 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n5068)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5130)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5083)

def c5170 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true)}

def t5170 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5170 : Sem (PHP 5 4) (OrbitCatalog reps) t5170 c5170 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n5069)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5131)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5084)

def c5171 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,2),true)}

def t5171 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5171 : Sem (PHP 5 4) (OrbitCatalog reps) t5171 c5171 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5105)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5142)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5109)

def c5172 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((1,2),true)}

def t5172 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5172 : Sem (PHP 5 4) (OrbitCatalog reps) t5172 c5172 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5106)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5143)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5110)

def c5173 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((1,2),true)}

def t5173 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5173 : Sem (PHP 5 4) (OrbitCatalog reps) t5173 c5173 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5107)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5144)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5111)

def c5174 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,2),true),((1,1),false),((1,2),true)}

def t5174 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5174 : Sem (PHP 5 4) (OrbitCatalog reps) t5174 c5174 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3102 (by decide +kernel) (by decide +kernel) n5095)
  · exact (sem_grid_rename reps p5_10234 p4_3102 (by decide +kernel) (by decide +kernel) n5139)
  · exact (sem_grid_rename reps p5_20134 p4_3102 (by decide +kernel) (by decide +kernel) n5101)

def c5175 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((1,2),true)}

def t5175 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5175 : Sem (PHP 5 4) (OrbitCatalog reps) t5175 c5175 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5113)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5146)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5114)

def c5176 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,1),false),((1,2),true)}

def t5176 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5176 : Sem (PHP 5 4) (OrbitCatalog reps) t5176 c5176 := by
  apply sem_subhit (M := {((0,2),true),((1,0),false),((1,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5177 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((1,2),false)}

def t5177 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5177 : Sem (PHP 5 4) (OrbitCatalog reps) t5177 c5177 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,2),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5178 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((1,2),false)}

def t5178 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5178 : Sem (PHP 5 4) (OrbitCatalog reps) t5178 c5178 := by
  apply sem_subhit (M := {((1,0),false),((1,1),false),((1,2),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_02341, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5179 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true)}

def t5179 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5179 : Sem (PHP 5 4) (OrbitCatalog reps) t5179 c5179 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5179 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((2,3),false)},((2,3),false)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5180 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((0,2),true),((1,3),true)}

def t5180 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5180 : Sem (PHP 5 4) (OrbitCatalog reps) t5180 c5180 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n5108)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n5145)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n5112)

def c5181 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((0,2),true),((1,3),true)}

def t5181 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5181 : Sem (PHP 5 4) (OrbitCatalog reps) t5181 c5181 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_2013, by decide +kernel⟩
  · decide +kernel

def c5182 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true)}

def t5182 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5182 : Sem (PHP 5 4) (OrbitCatalog reps) t5182 c5182 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n5062)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n5124)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n5077)

def c5183 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,3),true)}

def t5183 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5183 : Sem (PHP 5 4) (OrbitCatalog reps) t5183 c5183 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c5183 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((2,3),false)},((2,3),false)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c5184 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,0),true),((1,3),true)}

def t5184 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5184 : Sem (PHP 5 4) (OrbitCatalog reps) t5184 c5184 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c5184 ((0,2),true) [({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,2),true)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c5185 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),true),((1,0),true),((1,3),true)}

def t5185 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5185 : Sem (PHP 5 4) (OrbitCatalog reps) t5185 c5185 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c5185 ((0,2),true) [({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,2),true)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c5186 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false),((1,0),true),((1,3),true)}

def t5186 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5186 : Sem (PHP 5 4) (OrbitCatalog reps) t5186 c5186 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((1,0),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3120, by decide +kernel⟩
  · decide +kernel

def c5187 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),false),((1,0),true),((1,3),true)}

def t5187 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5187 : Sem (PHP 5 4) (OrbitCatalog reps) t5187 c5187 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((1,0),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3120, by decide +kernel⟩
  · decide +kernel

def c5188 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,0),false),((1,3),true)}

def t5188 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5188 : Sem (PHP 5 4) (OrbitCatalog reps) t5188 c5188 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n5096)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n5140)
  · exact (sem_grid_rename reps p5_02134 p4_3120 (by decide +kernel) (by decide +kernel) n5102)

def c5189 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false),((1,0),false),((1,3),true)}

def t5189 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5189 : Sem (PHP 5 4) (OrbitCatalog reps) t5189 c5189 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((1,0),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3120, by decide +kernel⟩
  · decide +kernel

def c5190 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,3),true)}

def t5190 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5190 : Sem (PHP 5 4) (OrbitCatalog reps) t5190 c5190 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c5190 ((0,2),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,2),true)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c5191 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),true),((1,1),true),((1,3),true)}

def t5191 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5191 : Sem (PHP 5 4) (OrbitCatalog reps) t5191 c5191 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,1),true),((1,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_23401, p4_0132, by decide +kernel⟩
  · decide +kernel

def c5192 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,0),true),((1,1),true),((1,3),true)}

def t5192 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5192 : Sem (PHP 5 4) (OrbitCatalog reps) t5192 c5192 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,1),true),((1,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_23401, p4_0132, by decide +kernel⟩
  · decide +kernel

def c5193 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),false),((1,0),true),((1,1),true),((1,3),true)}

def t5193 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5193 : Sem (PHP 5 4) (OrbitCatalog reps) t5193 c5193 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,1),true),((1,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_23401, p4_0132, by decide +kernel⟩
  · decide +kernel

def c5194 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),false),((1,1),true),((1,3),true)}

def t5194 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5194 : Sem (PHP 5 4) (OrbitCatalog reps) t5194 c5194 := by
  apply sem_redundant (l := ((1,0),false)) (by decide +kernel)
  exact php_redundant_trace c5194 ((1,0),false) [({((0,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((1,2),false)},((1,2),false)),({((0,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((2,2),false)},((2,2),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true))] (by decide +kernel) (by decide +kernel)

def c5195 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),false),((1,0),false),((1,1),true),((1,3),true)}

def t5195 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5195 : Sem (PHP 5 4) (OrbitCatalog reps) t5195 c5195 := by
  apply sem_redundant (l := ((1,0),false)) (by decide +kernel)
  exact php_redundant_trace c5195 ((1,0),false) [({((0,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((1,2),false)},((1,2),false)),({((0,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((2,2),false)},((2,2),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true))] (by decide +kernel) (by decide +kernel)

def c5196 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),false),((1,1),false),((1,3),true)}

def t5196 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5196 : Sem (PHP 5 4) (OrbitCatalog reps) t5196 c5196 := by
  apply sem_subhit (M := {((0,2),false),((1,0),false),((1,1),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5197 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((1,3),true)}

def t5197 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5197 : Sem (PHP 5 4) (OrbitCatalog reps) t5197 c5197 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((1,2),true),((1,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_10234, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5198 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((1,3),true)}

def t5198 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5198 : Sem (PHP 5 4) (OrbitCatalog reps) t5198 c5198 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((1,2),true),((1,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_10234, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5199 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((1,3),true)}

def t5199 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5199 : Sem (PHP 5 4) (OrbitCatalog reps) t5199 c5199 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((1,2),true),((1,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_10234, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5200 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,2),true),((1,3),true)}

def t5200 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5200 : Sem (PHP 5 4) (OrbitCatalog reps) t5200 c5200 := by
  apply sem_redundant (l := ((1,0),false)) (by decide +kernel)
  exact php_redundant_trace c5200 ((1,0),false) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true))] (by decide +kernel) (by decide +kernel)

def c5201 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((1,2),true),((1,3),true)}

def t5201 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5201 : Sem (PHP 5 4) (OrbitCatalog reps) t5201 c5201 := by
  apply sem_redundant (l := ((1,0),false)) (by decide +kernel)
  exact php_redundant_trace c5201 ((1,0),false) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true))] (by decide +kernel) (by decide +kernel)

def c5202 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((1,2),true),((1,3),true)}

def t5202 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5202 : Sem (PHP 5 4) (OrbitCatalog reps) t5202 c5202 := by
  apply sem_redundant (l := ((1,0),false)) (by decide +kernel)
  exact php_redundant_trace c5202 ((1,0),false) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true))] (by decide +kernel) (by decide +kernel)

def c5203 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,2),true),((0,3),true),((1,1),false),((1,2),true),((1,3),true)}

def t5203 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5203 : Sem (PHP 5 4) (OrbitCatalog reps) t5203 c5203 := by
  apply sem_redundant (l := ((0,0),false)) (by decide +kernel)
  exact php_redundant_trace c5203 ((0,0),false) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,0),true))] (by decide +kernel) (by decide +kernel)

def c5204 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((1,2),true),((1,3),true)}

def t5204 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5204 : Sem (PHP 5 4) (OrbitCatalog reps) t5204 c5204 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5115)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5147)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n5116)

def c5205 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,1),false),((1,2),true),((1,3),true)}

def t5205 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5205 : Sem (PHP 5 4) (OrbitCatalog reps) t5205 c5205 := by
  apply sem_subhit (M := {((0,2),true),((1,0),false),((1,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5206 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),false),((1,1),false),((1,2),true),((1,3),true)}

def t5206 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5206 : Sem (PHP 5 4) (OrbitCatalog reps) t5206 c5206 := by
  apply sem_subhit (M := {((0,2),false),((1,0),false),((1,1),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5207 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,0),false),((1,1),false),((1,2),true),((1,3),true)}

def t5207 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5207 : Sem (PHP 5 4) (OrbitCatalog reps) t5207 c5207 := by
  apply sem_subhit (M := {((0,2),true),((1,0),false),((1,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5208 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((0,3),true),((1,2),false),((1,3),true)}

def t5208 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5208 : Sem (PHP 5 4) (OrbitCatalog reps) t5208 c5208 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,2),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5209 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((1,2),false),((1,3),true)}

def t5209 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5209 : Sem (PHP 5 4) (OrbitCatalog reps) t5209 c5209 := by
  apply sem_subhit (M := {((1,0),false),((1,1),false),((1,2),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_02341, p4_3012, by decide +kernel⟩
  · decide +kernel

def c5210 : Clause (Fin 5 × Fin 4) := ∅

def t5210 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5210 : Sem (PHP 5 4) (OrbitCatalog reps) t5210 c5210 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5148)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5151)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5149)

def c5211 : Clause (Fin 5 × Fin 4) := {((1,1),true)}

def t5211 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5211 : Sem (PHP 5 4) (OrbitCatalog reps) t5211 c5211 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5149)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5153)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5152)

def c5212 : Clause (Fin 5 × Fin 4) := {((1,1),true)}

def t5212 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5212 : Sem (PHP 5 4) (OrbitCatalog reps) t5212 c5212 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5149)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5157)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5154)

def c5213 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true)}

def t5213 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5213 : Sem (PHP 5 4) (OrbitCatalog reps) t5213 c5213 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5150)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5158)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5155)

def c5214 : Clause (Fin 5 × Fin 4) := {((1,1),false)}

def t5214 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5214 : Sem (PHP 5 4) (OrbitCatalog reps) t5214 c5214 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5151)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5159)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n5153)

def c5215 : Clause (Fin 5 × Fin 4) := {((1,1),false)}

def t5215 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5215 : Sem (PHP 5 4) (OrbitCatalog reps) t5215 c5215 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5151)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5160)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5157)

def c5216 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true)}

def t5216 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5216 : Sem (PHP 5 4) (OrbitCatalog reps) t5216 c5216 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5152)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5162)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5161)

def c5217 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true)}

def t5217 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5217 : Sem (PHP 5 4) (OrbitCatalog reps) t5217 c5217 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5153)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5163)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5162)

def c5218 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true)}

def t5218 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5218 : Sem (PHP 5 4) (OrbitCatalog reps) t5218 c5218 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5154)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5165)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n5161)

def c5219 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true)}

def t5219 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5219 : Sem (PHP 5 4) (OrbitCatalog reps) t5219 c5219 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5155)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5166)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5164)

def c5220 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,2),true)}

def t5220 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5220 : Sem (PHP 5 4) (OrbitCatalog reps) t5220 c5220 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5157)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5167)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n5162)

def c5221 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true)}

def t5221 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5221 : Sem (PHP 5 4) (OrbitCatalog reps) t5221 c5221 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5153)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5167)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5165)

def c5222 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true)}

def t5222 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5222 : Sem (PHP 5 4) (OrbitCatalog reps) t5222 c5222 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5154)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5171)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5168)

def c5223 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true)}

def t5223 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5223 : Sem (PHP 5 4) (OrbitCatalog reps) t5223 c5223 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5155)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5172)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5169)

def c5224 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true)}

def t5224 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5224 : Sem (PHP 5 4) (OrbitCatalog reps) t5224 c5224 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5156)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5173)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5170)

def c5225 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true)}

def t5225 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5225 : Sem (PHP 5 4) (OrbitCatalog reps) t5225 c5225 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5158)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5174)
  · exact (sem_grid_rename reps p5_10234 p4_2103 (by decide +kernel) (by decide +kernel) n5166)

def c5226 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true)}

def t5226 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5226 : Sem (PHP 5 4) (OrbitCatalog reps) t5226 c5226 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5157)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5175)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5171)

def c5227 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true)}

def t5227 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5227 : Sem (PHP 5 4) (OrbitCatalog reps) t5227 c5227 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5158)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5176)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5172)

def c5228 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),false)}

def t5228 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5228 : Sem (PHP 5 4) (OrbitCatalog reps) t5228 c5228 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5159)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5177)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n5167)

def c5229 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,2),false)}

def t5229 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5229 : Sem (PHP 5 4) (OrbitCatalog reps) t5229 c5229 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5160)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n5177)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n5163)

def c5230 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),false)}

def t5230 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5230 : Sem (PHP 5 4) (OrbitCatalog reps) t5230 c5230 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5160)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5178)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5175)

def c5231 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true)}

def t5231 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5231 : Sem (PHP 5 4) (OrbitCatalog reps) t5231 c5231 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5161)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5180)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5179)

def c5232 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,3),true)}

def t5232 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5232 : Sem (PHP 5 4) (OrbitCatalog reps) t5232 c5232 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5162)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5181)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5180)

def c5233 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false),((1,3),true)}

def t5233 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5233 : Sem (PHP 5 4) (OrbitCatalog reps) t5233 c5233 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((1,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5234 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true)}

def t5234 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5234 : Sem (PHP 5 4) (OrbitCatalog reps) t5234 c5234 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0321 (by decide +kernel) (by decide +kernel) n5161)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5184)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5182)

def c5235 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true)}

def t5235 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5235 : Sem (PHP 5 4) (OrbitCatalog reps) t5235 c5235 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n5164)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5185)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5183)

def c5236 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),true),((1,3),true)}

def t5236 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5236 : Sem (PHP 5 4) (OrbitCatalog reps) t5236 c5236 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n5165)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5186)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5184)

def c5237 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,0),true),((1,3),true)}

def t5237 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5237 : Sem (PHP 5 4) (OrbitCatalog reps) t5237 c5237 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n5166)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5187)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5185)

def c5238 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,3),true)}

def t5238 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5238 : Sem (PHP 5 4) (OrbitCatalog reps) t5238 c5238 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0321 (by decide +kernel) (by decide +kernel) n5162)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5188)
  · exact (sem_grid_rename reps p5_10234 p4_1032 (by decide +kernel) (by decide +kernel) n5184)

def c5239 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),false),((1,3),true)}

def t5239 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5239 : Sem (PHP 5 4) (OrbitCatalog reps) t5239 c5239 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n5167)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5189)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n5188)

def c5240 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false),((1,3),true)}

def t5240 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5240 : Sem (PHP 5 4) (OrbitCatalog reps) t5240 c5240 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((1,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5241 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,3),true)}

def t5241 : List (Fin 5 × Fin 4) := [(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5241 : Sem (PHP 5 4) (OrbitCatalog reps) t5241 c5241 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n5168)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5191)
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n5179)

def c5242 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,3),true)}

def t5242 : List (Fin 5 × Fin 4) := [(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5242 : Sem (PHP 5 4) (OrbitCatalog reps) t5242 c5242 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n5169)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5192)
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n5183)

def c5243 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),true),((1,1),true),((1,3),true)}

def t5243 : List (Fin 5 × Fin 4) := [(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5243 : Sem (PHP 5 4) (OrbitCatalog reps) t5243 c5243 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c5243 ((1,0),true) [({((0,0),false),((1,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c5244 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,3),true)}

def t5244 : List (Fin 5 × Fin 4) := [(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5244 : Sem (PHP 5 4) (OrbitCatalog reps) t5244 c5244 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n5170)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5193)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5190)

def c5245 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,0),true),((1,1),true),((1,3),true)}

def t5245 : List (Fin 5 × Fin 4) := [(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5245 : Sem (PHP 5 4) (OrbitCatalog reps) t5245 c5245 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c5245 ((1,0),true) [({((0,0),false),((1,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c5246 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,3),true)}

def t5246 : List (Fin 5 × Fin 4) := [(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5246 : Sem (PHP 5 4) (OrbitCatalog reps) t5246 c5246 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n5171)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5194)
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n5180)

def c5247 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((1,3),true)}

def t5247 : List (Fin 5 × Fin 4) := [(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5247 : Sem (PHP 5 4) (OrbitCatalog reps) t5247 c5247 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n5172)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5195)
  · exact (sem_grid_rename reps p5_10234 p4_1032 (by decide +kernel) (by decide +kernel) n5185)

def c5248 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),false),((1,1),true),((1,3),true)}

def t5248 : List (Fin 5 × Fin 4) := [(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5248 : Sem (PHP 5 4) (OrbitCatalog reps) t5248 c5248 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c5248 ((1,1),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((1,0),false),((4,0),false)},((4,0),false)),({((0,1),false),((1,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c5249 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,1),true),((1,3),true)}

def t5249 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5249 : Sem (PHP 5 4) (OrbitCatalog reps) t5249 c5249 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5165)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5194)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5191)

def c5250 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),false),((1,1),true),((1,3),true)}

def t5250 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5250 : Sem (PHP 5 4) (OrbitCatalog reps) t5250 c5250 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5166)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5195)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5192)

def c5251 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((1,3),true)}

def t5251 : List (Fin 5 × Fin 4) := [(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5251 : Sem (PHP 5 4) (OrbitCatalog reps) t5251 c5251 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n5175)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5196)
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n5181)

def c5252 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,1),false),((1,3),true)}

def t5252 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5252 : Sem (PHP 5 4) (OrbitCatalog reps) t5252 c5252 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5167)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5196)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5194)

def c5253 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((1,3),true)}

def t5253 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5253 : Sem (PHP 5 4) (OrbitCatalog reps) t5253 c5253 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5168)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5200)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5197)

def c5254 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((1,3),true)}

def t5254 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5254 : Sem (PHP 5 4) (OrbitCatalog reps) t5254 c5254 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5169)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5201)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5198)

def c5255 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((1,3),true)}

def t5255 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5255 : Sem (PHP 5 4) (OrbitCatalog reps) t5255 c5255 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5170)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5202)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5199)

def c5256 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,2),true),((1,3),true)}

def t5256 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5256 : Sem (PHP 5 4) (OrbitCatalog reps) t5256 c5256 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((0,3),true),((1,1),true),((1,2),true),((1,3),true)})
  · exact ⟨{((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23401, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5257 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,1),false),((1,2),true),((1,3),true)}

def t5257 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5257 : Sem (PHP 5 4) (OrbitCatalog reps) t5257 c5257 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5173)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5203)
  · exact (sem_grid_rename reps p5_10234 p4_3201 (by decide +kernel) (by decide +kernel) n5193)

def c5258 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((1,2),true),((1,3),true)}

def t5258 : List (Fin 5 × Fin 4) := [(0,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5258 : Sem (PHP 5 4) (OrbitCatalog reps) t5258 c5258 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5204)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5206)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5205)

def c5259 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((1,3),true)}

def t5259 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5259 : Sem (PHP 5 4) (OrbitCatalog reps) t5259 c5259 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5171)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5204)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5200)

def c5260 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((1,3),true)}

def t5260 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5260 : Sem (PHP 5 4) (OrbitCatalog reps) t5260 c5260 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5172)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5205)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5201)

def c5261 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,1),false),((1,2),true),((1,3),true)}

def t5261 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5261 : Sem (PHP 5 4) (OrbitCatalog reps) t5261 c5261 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5173)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5207)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5202)

def c5262 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((0,3),true),((1,1),false),((1,2),true),((1,3),true)}

def t5262 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5262 : Sem (PHP 5 4) (OrbitCatalog reps) t5262 c5262 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c5262 ((0,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c5263 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,3),true),((1,2),false),((1,3),true)}

def t5263 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5263 : Sem (PHP 5 4) (OrbitCatalog reps) t5263 c5263 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5174)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5208)
  · exact (sem_grid_rename reps p5_10234 p4_3021 (by decide +kernel) (by decide +kernel) n5195)

def c5264 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,3),true),((1,0),true),((1,2),false),((1,3),true)}

def t5264 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5264 : Sem (PHP 5 4) (OrbitCatalog reps) t5264 c5264 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c5264 ((1,0),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((0,0),false),((1,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c5265 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),false),((1,2),false),((1,3),true)}

def t5265 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5265 : Sem (PHP 5 4) (OrbitCatalog reps) t5265 c5265 := by
  apply sem_subhit (M := {((0,3),true),((1,0),false),((1,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_1023, by decide +kernel⟩
  · decide +kernel

def c5266 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),false),((1,1),true),((1,2),false),((1,3),true)}

def t5266 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5266 : Sem (PHP 5 4) (OrbitCatalog reps) t5266 c5266 := by
  apply sem_subhit (M := {((0,3),true),((1,0),false),((1,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_1023, by decide +kernel⟩
  · decide +kernel

def c5267 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),false),((1,3),true)}

def t5267 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5267 : Sem (PHP 5 4) (OrbitCatalog reps) t5267 c5267 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n5175)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n5209)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5204)

def c5268 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,1),false),((1,2),false),((1,3),true)}

def t5268 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5268 : Sem (PHP 5 4) (OrbitCatalog reps) t5268 c5268 := by
  apply sem_subhit (M := {((0,3),true),((1,1),false),((1,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5269 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false),((1,3),false)}

def t5269 : List (Fin 5 × Fin 4) := [(0,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5269 : Sem (PHP 5 4) (OrbitCatalog reps) t5269 c5269 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((1,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5270 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),false),((1,3),false)}

def t5270 : List (Fin 5 × Fin 4) := [(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5270 : Sem (PHP 5 4) (OrbitCatalog reps) t5270 c5270 := by
  apply sem_subhit (M := {((0,2),false),((1,0),false),((1,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_1032, by decide +kernel⟩
  · decide +kernel

def c5271 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false),((0,3),true),((1,3),false)}

def t5271 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5271 : Sem (PHP 5 4) (OrbitCatalog reps) t5271 c5271 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((1,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5272 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),false),((0,3),true),((1,3),false)}

def t5272 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5272 : Sem (PHP 5 4) (OrbitCatalog reps) t5272 c5272 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((1,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5273 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),false),((1,3),false)}

def t5273 : List (Fin 5 × Fin 4) := [(1,0),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5273 : Sem (PHP 5 4) (OrbitCatalog reps) t5273 c5273 := by
  apply sem_subhit (M := {((1,1),false),((1,2),false),((1,3),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_02341, p4_0123, by decide +kernel⟩
  · decide +kernel

def c5274 : Clause (Fin 5 × Fin 4) := ∅

def t5274 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5274 : Sem (PHP 5 4) (OrbitCatalog reps) t5274 c5274 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5210)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5215)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5212)

def c5275 : Clause (Fin 5 × Fin 4) := {((1,2),true)}

def t5275 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5275 : Sem (PHP 5 4) (OrbitCatalog reps) t5275 c5275 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5211)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5217)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5216)

def c5276 : Clause (Fin 5 × Fin 4) := {((1,2),true)}

def t5276 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5276 : Sem (PHP 5 4) (OrbitCatalog reps) t5276 c5276 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5212)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5226)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5222)

def c5277 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true)}

def t5277 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5277 : Sem (PHP 5 4) (OrbitCatalog reps) t5277 c5277 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5213)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5227)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5223)

def c5278 : Clause (Fin 5 × Fin 4) := {((1,2),false)}

def t5278 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5278 : Sem (PHP 5 4) (OrbitCatalog reps) t5278 c5278 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5214)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5228)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n5221)

def c5279 : Clause (Fin 5 × Fin 4) := {((1,2),false)}

def t5279 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5279 : Sem (PHP 5 4) (OrbitCatalog reps) t5279 c5279 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5215)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n5230)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n5226)

#print axioms n5279

end RUPResearch.KernelCoverage

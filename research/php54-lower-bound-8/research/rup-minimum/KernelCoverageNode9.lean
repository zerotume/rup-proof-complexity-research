import KernelCoverageNode8

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c1056 : Clause (Fin 5 × Fin 4) := {((3,1),true),((4,2),true)}

def t1056 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1056 : Sem (PHP 5 4) (OrbitCatalog reps) t1056 c1056 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n7)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n49)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n46)

def c1057 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((4,2),true)}

def t1057 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1057 : Sem (PHP 5 4) (OrbitCatalog reps) t1057 c1057 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n8)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n51)
  · exact (sem_grid_rename reps p5_03124 p4_1023 (by decide +kernel) (by decide +kernel) n47)

def c1058 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((4,2),true)}

def t1058 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1058 : Sem (PHP 5 4) (OrbitCatalog reps) t1058 c1058 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n9)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n52)
  · exact (sem_grid_rename reps p5_30124 p4_1023 (by decide +kernel) (by decide +kernel) n48)

def c1059 : Clause (Fin 5 × Fin 4) := {((3,1),true),((4,2),true)}

def t1059 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1059 : Sem (PHP 5 4) (OrbitCatalog reps) t1059 c1059 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n7)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n66)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n53)

def c1060 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((4,2),true)}

def t1060 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1060 : Sem (PHP 5 4) (OrbitCatalog reps) t1060 c1060 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n8)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n67)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n54)

def c1061 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((4,2),true)}

def t1061 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1061 : Sem (PHP 5 4) (OrbitCatalog reps) t1061 c1061 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n9)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n68)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n55)

def c1062 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((4,2),true)}

def t1062 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1062 : Sem (PHP 5 4) (OrbitCatalog reps) t1062 c1062 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n10)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n69)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n56)

def c1063 : Clause (Fin 5 × Fin 4) := {((3,1),false),((4,2),true)}

def t1063 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1063 : Sem (PHP 5 4) (OrbitCatalog reps) t1063 c1063 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n11)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n70)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n49)

def c1064 : Clause (Fin 5 × Fin 4) := {((3,1),false),((4,2),true)}

def t1064 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1064 : Sem (PHP 5 4) (OrbitCatalog reps) t1064 c1064 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n11)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n71)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n66)

def c1065 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),true),((4,2),true)}

def t1065 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1065 : Sem (PHP 5 4) (OrbitCatalog reps) t1065 c1065 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n12)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n72)
  · exact (sem_grid_rename reps p5_40123 p4_2013 (by decide +kernel) (by decide +kernel) n50)

def c1066 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),true),((4,2),true)}

def t1066 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1066 : Sem (PHP 5 4) (OrbitCatalog reps) t1066 c1066 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_2103 (by decide +kernel) (by decide +kernel) n8)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n80)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n73)

def c1067 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),true),((4,2),true)}

def t1067 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1067 : Sem (PHP 5 4) (OrbitCatalog reps) t1067 c1067 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n12)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n81)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n74)

def c1068 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,2),true),((4,2),true)}

def t1068 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1068 : Sem (PHP 5 4) (OrbitCatalog reps) t1068 c1068 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n13)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n82)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n75)

def c1069 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),true),((4,2),true)}

def t1069 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1069 : Sem (PHP 5 4) (OrbitCatalog reps) t1069 c1069 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n14)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n83)
  · exact (sem_grid_rename reps p5_04123 p4_2013 (by decide +kernel) (by decide +kernel) n51)

def c1070 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),true),((4,2),true)}

def t1070 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1070 : Sem (PHP 5 4) (OrbitCatalog reps) t1070 c1070 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n14)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n84)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n80)

def c1071 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,2),true),((4,2),true)}

def t1071 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1071 : Sem (PHP 5 4) (OrbitCatalog reps) t1071 c1071 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_2103 (by decide +kernel) (by decide +kernel) n9)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n88)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n85)

def c1072 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,2),true),((4,2),true)}

def t1072 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1072 : Sem (PHP 5 4) (OrbitCatalog reps) t1072 c1072 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_2103 (by decide +kernel) (by decide +kernel) n13)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n89)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n86)

def c1073 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,2),true),((4,2),true)}

def t1073 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1073 : Sem (PHP 5 4) (OrbitCatalog reps) t1073 c1073 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n15)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n90)
  · exact (sem_grid_rename reps p5_40123 p4_2013 (by decide +kernel) (by decide +kernel) n52)

def c1074 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,2),true),((4,2),true)}

def t1074 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1074 : Sem (PHP 5 4) (OrbitCatalog reps) t1074 c1074 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n15)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n91)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n88)

def c1075 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,2),true),((4,2),true)}

def t1075 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1075 : Sem (PHP 5 4) (OrbitCatalog reps) t1075 c1075 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_2103 (by decide +kernel) (by decide +kernel) n10)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n93)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n92)

def c1076 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,2),true),((4,2),true)}

def t1076 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1076 : Sem (PHP 5 4) (OrbitCatalog reps) t1076 c1076 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n16)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n94)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n93)

def c1077 : Clause (Fin 5 × Fin 4) := {((4,0),true),((4,2),true)}

def t1077 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1077 : Sem (PHP 5 4) (OrbitCatalog reps) t1077 c1077 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n17)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n115)
  · exact (sem_grid_rename reps p5_01243 p4_0213 (by decide +kernel) (by decide +kernel) n53)

def c1078 : Clause (Fin 5 × Fin 4) := {((2,0),true),((4,0),true),((4,2),true)}

def t1078 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1078 : Sem (PHP 5 4) (OrbitCatalog reps) t1078 c1078 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n18)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n116)
  · exact (sem_grid_rename reps p5_01243 p4_0213 (by decide +kernel) (by decide +kernel) n54)

def c1079 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((4,0),true),((4,2),true)}

def t1079 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1079 : Sem (PHP 5 4) (OrbitCatalog reps) t1079 c1079 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n19)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n117)
  · exact (sem_grid_rename reps p5_01243 p4_0213 (by decide +kernel) (by decide +kernel) n55)

def c1080 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((4,0),true),((4,2),true)}

def t1080 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1080 : Sem (PHP 5 4) (OrbitCatalog reps) t1080 c1080 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0213 (by decide +kernel) (by decide +kernel) n20)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n118)
  · exact (sem_grid_rename reps p5_01243 p4_0213 (by decide +kernel) (by decide +kernel) n56)

def c1081 : Clause (Fin 5 × Fin 4) := {((3,0),true),((4,0),true),((4,2),true)}

def t1081 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1081 : Sem (PHP 5 4) (OrbitCatalog reps) t1081 c1081 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n18)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n119)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n95)

def c1082 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((4,0),true),((4,2),true)}

def t1082 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1082 : Sem (PHP 5 4) (OrbitCatalog reps) t1082 c1082 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n19)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n120)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n96)

def c1083 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,2),true)}

def t1083 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1083 : Sem (PHP 5 4) (OrbitCatalog reps) t1083 c1083 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n20)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n121)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n97)

def c1084 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,2),true)}

def t1084 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1084 : Sem (PHP 5 4) (OrbitCatalog reps) t1084 c1084 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n21)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n122)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n98)

def c1085 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1085 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1085 : Sem (PHP 5 4) (OrbitCatalog reps) t1085 c1085 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n22)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n130)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n57)

def c1086 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1086 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1086 : Sem (PHP 5 4) (OrbitCatalog reps) t1086 c1086 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n23)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n131)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n58)

def c1087 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1087 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1087 : Sem (PHP 5 4) (OrbitCatalog reps) t1087 c1087 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n22)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n132)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n99)

def c1088 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1088 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1088 : Sem (PHP 5 4) (OrbitCatalog reps) t1088 c1088 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n23)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n133)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n100)

def c1089 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1089 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1089 : Sem (PHP 5 4) (OrbitCatalog reps) t1089 c1089 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n24)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n134)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n101)

def c1090 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,2),true),((4,0),true),((4,2),true)}

def t1090 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1090 : Sem (PHP 5 4) (OrbitCatalog reps) t1090 c1090 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_1203 (by decide +kernel) (by decide +kernel) n23)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n136)
  · exact (sem_grid_rename reps p5_04123 p4_0213 (by decide +kernel) (by decide +kernel) n102)

def c1091 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,2),true),((4,0),true),((4,2),true)}

def t1091 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1091 : Sem (PHP 5 4) (OrbitCatalog reps) t1091 c1091 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n25)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n137)
  · exact (sem_grid_rename reps p5_04123 p4_0213 (by decide +kernel) (by decide +kernel) n103)

def c1092 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,2),true),((4,0),true),((4,2),true)}

def t1092 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1092 : Sem (PHP 5 4) (OrbitCatalog reps) t1092 c1092 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_1203 (by decide +kernel) (by decide +kernel) n24)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n138)
  · exact (sem_grid_rename reps p5_40123 p4_0213 (by decide +kernel) (by decide +kernel) n104)

def c1093 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1093 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1093 : Sem (PHP 5 4) (OrbitCatalog reps) t1093 c1093 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n26)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n143)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n59)

def c1094 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1094 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1094 : Sem (PHP 5 4) (OrbitCatalog reps) t1094 c1094 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n27)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n144)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n60)

def c1095 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1095 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1095 : Sem (PHP 5 4) (OrbitCatalog reps) t1095 c1095 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n28)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n145)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n61)

def c1096 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1096 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1096 : Sem (PHP 5 4) (OrbitCatalog reps) t1096 c1096 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n27)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n146)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n105)

def c1097 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1097 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1097 : Sem (PHP 5 4) (OrbitCatalog reps) t1097 c1097 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n28)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n147)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n106)

def c1098 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1098 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1098 : Sem (PHP 5 4) (OrbitCatalog reps) t1098 c1098 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n29)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n148)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n107)

def c1099 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1099 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1099 : Sem (PHP 5 4) (OrbitCatalog reps) t1099 c1099 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n30)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n149)
  · exact (sem_grid_rename reps p5_04123 p4_0213 (by decide +kernel) (by decide +kernel) n62)

def c1100 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1100 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1100 : Sem (PHP 5 4) (OrbitCatalog reps) t1100 c1100 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n30)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n150)
  · exact (sem_grid_rename reps p5_04123 p4_0213 (by decide +kernel) (by decide +kernel) n108)

def c1101 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1101 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1101 : Sem (PHP 5 4) (OrbitCatalog reps) t1101 c1101 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n31)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n151)
  · exact (sem_grid_rename reps p5_04123 p4_0213 (by decide +kernel) (by decide +kernel) n109)

def c1102 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1102 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1102 : Sem (PHP 5 4) (OrbitCatalog reps) t1102 c1102 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_1203 (by decide +kernel) (by decide +kernel) n31)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n152)
  · exact (sem_grid_rename reps p5_40123 p4_0213 (by decide +kernel) (by decide +kernel) n110)

def c1103 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1103 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1103 : Sem (PHP 5 4) (OrbitCatalog reps) t1103 c1103 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n32)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n153)
  · exact (sem_grid_rename reps p5_04123 p4_0213 (by decide +kernel) (by decide +kernel) n63)

def c1104 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1104 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1104 : Sem (PHP 5 4) (OrbitCatalog reps) t1104 c1104 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n33)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n154)
  · exact (sem_grid_rename reps p5_04123 p4_0213 (by decide +kernel) (by decide +kernel) n64)

def c1105 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1105 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1105 : Sem (PHP 5 4) (OrbitCatalog reps) t1105 c1105 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n33)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n155)
  · exact (sem_grid_rename reps p5_04123 p4_0213 (by decide +kernel) (by decide +kernel) n111)

def c1106 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1106 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1106 : Sem (PHP 5 4) (OrbitCatalog reps) t1106 c1106 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n34)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n156)
  · exact (sem_grid_rename reps p5_04123 p4_0213 (by decide +kernel) (by decide +kernel) n112)

def c1107 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1107 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1107 : Sem (PHP 5 4) (OrbitCatalog reps) t1107 c1107 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n35)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n157)
  · exact (sem_grid_rename reps p5_40123 p4_0213 (by decide +kernel) (by decide +kernel) n113)

def c1108 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1108 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1108 : Sem (PHP 5 4) (OrbitCatalog reps) t1108 c1108 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n36)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n158)
  · exact (sem_grid_rename reps p5_40123 p4_0213 (by decide +kernel) (by decide +kernel) n65)

def c1109 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,2),true),((4,0),true),((4,2),true)}

def t1109 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1109 : Sem (PHP 5 4) (OrbitCatalog reps) t1109 c1109 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n37)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n159)
  · exact (sem_grid_rename reps p5_40123 p4_0213 (by decide +kernel) (by decide +kernel) n114)

def c1110 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,2),true)}

def t1110 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1110 : Sem (PHP 5 4) (OrbitCatalog reps) t1110 c1110 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n39)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n160)
  · exact (sem_grid_rename reps p5_01243 p4_0213 (by decide +kernel) (by decide +kernel) n66)

def c1111 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,0),false),((4,2),true)}

def t1111 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1111 : Sem (PHP 5 4) (OrbitCatalog reps) t1111 c1111 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n40)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n161)
  · exact (sem_grid_rename reps p5_01423 p4_0213 (by decide +kernel) (by decide +kernel) n67)

def c1112 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,0),false),((4,2),true)}

def t1112 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1112 : Sem (PHP 5 4) (OrbitCatalog reps) t1112 c1112 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n41)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n162)
  · exact (sem_grid_rename reps p5_04123 p4_0213 (by decide +kernel) (by decide +kernel) n68)

def c1113 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,0),false),((4,2),true)}

def t1113 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1113 : Sem (PHP 5 4) (OrbitCatalog reps) t1113 c1113 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n42)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n163)
  · exact (sem_grid_rename reps p5_40123 p4_0213 (by decide +kernel) (by decide +kernel) n69)

def c1114 : Clause (Fin 5 × Fin 4) := {((3,1),false),((4,2),true)}

def t1114 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1114 : Sem (PHP 5 4) (OrbitCatalog reps) t1114 c1114 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n11)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n160)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n115)

def c1115 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),true),((4,2),true)}

def t1115 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1115 : Sem (PHP 5 4) (OrbitCatalog reps) t1115 c1115 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n14)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n161)
  · exact (sem_grid_rename reps p5_01324 p4_2103 (by decide +kernel) (by decide +kernel) n116)

def c1116 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,2),true),((4,2),true)}

def t1116 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1116 : Sem (PHP 5 4) (OrbitCatalog reps) t1116 c1116 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n15)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n162)
  · exact (sem_grid_rename reps p5_03124 p4_2103 (by decide +kernel) (by decide +kernel) n117)

def c1117 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,2),true),((4,2),true)}

def t1117 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1117 : Sem (PHP 5 4) (OrbitCatalog reps) t1117 c1117 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n16)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n163)
  · exact (sem_grid_rename reps p5_30124 p4_2103 (by decide +kernel) (by decide +kernel) n118)

def c1118 : Clause (Fin 5 × Fin 4) := {((4,1),true),((4,2),true)}

def t1118 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1118 : Sem (PHP 5 4) (OrbitCatalog reps) t1118 c1118 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n17)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n197)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n173)

def c1119 : Clause (Fin 5 × Fin 4) := {((3,1),true),((4,1),true),((4,2),true)}

def t1119 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1119 : Sem (PHP 5 4) (OrbitCatalog reps) t1119 c1119 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n18)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n198)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n174)

def c1120 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((4,1),true),((4,2),true)}

def t1120 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1120 : Sem (PHP 5 4) (OrbitCatalog reps) t1120 c1120 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n19)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n199)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n175)

def c1121 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((4,1),true),((4,2),true)}

def t1121 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1121 : Sem (PHP 5 4) (OrbitCatalog reps) t1121 c1121 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n20)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n200)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n176)

def c1122 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((4,1),true),((4,2),true)}

def t1122 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1122 : Sem (PHP 5 4) (OrbitCatalog reps) t1122 c1122 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n21)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n201)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n177)

def c1123 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1123 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1123 : Sem (PHP 5 4) (OrbitCatalog reps) t1123 c1123 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n22)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n202)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n178)

def c1124 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1124 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1124 : Sem (PHP 5 4) (OrbitCatalog reps) t1124 c1124 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n23)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n203)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n179)

def c1125 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1125 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1125 : Sem (PHP 5 4) (OrbitCatalog reps) t1125 c1125 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n24)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n204)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n180)

def c1126 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,2),true),((4,1),true),((4,2),true)}

def t1126 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1126 : Sem (PHP 5 4) (OrbitCatalog reps) t1126 c1126 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n25)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n205)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n181)

def c1127 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1127 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1127 : Sem (PHP 5 4) (OrbitCatalog reps) t1127 c1127 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n26)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n206)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n182)

def c1128 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1128 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1128 : Sem (PHP 5 4) (OrbitCatalog reps) t1128 c1128 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n27)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n207)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n183)

def c1129 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1129 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1129 : Sem (PHP 5 4) (OrbitCatalog reps) t1129 c1129 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n28)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n208)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n184)

def c1130 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1130 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1130 : Sem (PHP 5 4) (OrbitCatalog reps) t1130 c1130 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n29)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n209)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n185)

def c1131 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1131 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1131 : Sem (PHP 5 4) (OrbitCatalog reps) t1131 c1131 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n30)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n210)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n186)

def c1132 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1132 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1132 : Sem (PHP 5 4) (OrbitCatalog reps) t1132 c1132 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n31)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n211)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n187)

def c1133 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1133 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1133 : Sem (PHP 5 4) (OrbitCatalog reps) t1133 c1133 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n32)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n212)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n188)

def c1134 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1134 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1134 : Sem (PHP 5 4) (OrbitCatalog reps) t1134 c1134 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n33)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n213)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n189)

def c1135 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1135 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1135 : Sem (PHP 5 4) (OrbitCatalog reps) t1135 c1135 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n34)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n214)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n190)

def c1136 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1136 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1136 : Sem (PHP 5 4) (OrbitCatalog reps) t1136 c1136 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n35)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n215)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n191)

def c1137 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1137 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1137 : Sem (PHP 5 4) (OrbitCatalog reps) t1137 c1137 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n36)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n216)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n192)

def c1138 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1138 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1138 : Sem (PHP 5 4) (OrbitCatalog reps) t1138 c1138 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n37)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n217)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n193)

def c1139 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true)}

def t1139 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1139 : Sem (PHP 5 4) (OrbitCatalog reps) t1139 c1139 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n38)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n218)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n194)

def c1140 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,1),false),((4,2),true)}

def t1140 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1140 : Sem (PHP 5 4) (OrbitCatalog reps) t1140 c1140 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n40)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n219)
  · exact (sem_grid_rename reps p5_01243 p4_2103 (by decide +kernel) (by decide +kernel) n119)

def c1141 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,1),false),((4,2),true)}

def t1141 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1141 : Sem (PHP 5 4) (OrbitCatalog reps) t1141 c1141 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n41)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n220)
  · exact (sem_grid_rename reps p5_01243 p4_2103 (by decide +kernel) (by decide +kernel) n120)

def c1142 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,1),false),((4,2),true)}

def t1142 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1142 : Sem (PHP 5 4) (OrbitCatalog reps) t1142 c1142 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n42)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n221)
  · exact (sem_grid_rename reps p5_01243 p4_2103 (by decide +kernel) (by decide +kernel) n121)

def c1143 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((4,1),false),((4,2),true)}

def t1143 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1143 : Sem (PHP 5 4) (OrbitCatalog reps) t1143 c1143 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n43)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n222)
  · exact (sem_grid_rename reps p5_01243 p4_2103 (by decide +kernel) (by decide +kernel) n122)

def c1144 : Clause (Fin 5 × Fin 4) := {((4,1),false),((4,2),true)}

def t1144 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1144 : Sem (PHP 5 4) (OrbitCatalog reps) t1144 c1144 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n39)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n223)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n197)

def c1145 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,1),false),((4,2),true)}

def t1145 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1145 : Sem (PHP 5 4) (OrbitCatalog reps) t1145 c1145 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n40)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n224)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n198)

def c1146 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,1),false),((4,2),true)}

def t1146 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1146 : Sem (PHP 5 4) (OrbitCatalog reps) t1146 c1146 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n41)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n225)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n199)

def c1147 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,1),false),((4,2),true)}

def t1147 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1147 : Sem (PHP 5 4) (OrbitCatalog reps) t1147 c1147 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n42)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n226)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n200)

def c1148 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((4,1),false),((4,2),true)}

def t1148 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1148 : Sem (PHP 5 4) (OrbitCatalog reps) t1148 c1148 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n43)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n227)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n201)

def c1149 : Clause (Fin 5 × Fin 4) := {((3,1),false),((4,2),false)}

def t1149 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1149 : Sem (PHP 5 4) (OrbitCatalog reps) t1149 c1149 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n44)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n228)
  · exact (sem_grid_rename reps p5_01423 p4_2013 (by decide +kernel) (by decide +kernel) n70)

def c1150 : Clause (Fin 5 × Fin 4) := {((3,1),false),((4,2),false)}

def t1150 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n1150 : Sem (PHP 5 4) (OrbitCatalog reps) t1150 c1150 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n44)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n229)
  · exact (sem_grid_rename reps p5_01243 p4_2013 (by decide +kernel) (by decide +kernel) n160)

def c1151 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,2),false)}

def t1151 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1151 : Sem (PHP 5 4) (OrbitCatalog reps) t1151 c1151 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n45)
  · exact (sem_grid_rename reps p5_01243 p4_0213 (by decide +kernel) (by decide +kernel) n229)
  · exact (sem_grid_rename reps p5_01243 p4_0213 (by decide +kernel) (by decide +kernel) n71)

def c1152 : Clause (Fin 5 × Fin 4) := {((4,1),false),((4,2),false)}

def t1152 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1152 : Sem (PHP 5 4) (OrbitCatalog reps) t1152 c1152 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n45)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n230)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n223)

def c1153 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),true),((4,3),true)}

def t1153 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1153 : Sem (PHP 5 4) (OrbitCatalog reps) t1153 c1153 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n46)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n233)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n231)

def c1154 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,1),true),((3,2),true),((4,3),true)}

def t1154 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1154 : Sem (PHP 5 4) (OrbitCatalog reps) t1154 c1154 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0123 (by decide +kernel) (by decide +kernel) n231)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n234)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n232)

def c1155 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),true),((4,3),true)}

def t1155 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1155 : Sem (PHP 5 4) (OrbitCatalog reps) t1155 c1155 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n47)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n235)
  · exact (sem_grid_rename reps p5_20134 p4_1023 (by decide +kernel) (by decide +kernel) n232)

def c1156 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),true),((4,3),true)}

def t1156 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1156 : Sem (PHP 5 4) (OrbitCatalog reps) t1156 c1156 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n46)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n243)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n236)

def c1157 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),true),((4,3),true)}

def t1157 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1157 : Sem (PHP 5 4) (OrbitCatalog reps) t1157 c1157 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n47)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n244)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n237)

def c1158 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,2),true),((4,3),true)}

def t1158 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1158 : Sem (PHP 5 4) (OrbitCatalog reps) t1158 c1158 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_1023 (by decide +kernel) (by decide +kernel) n232)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n245)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n239)

def c1159 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,2),true),((4,3),true)}

def t1159 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1159 : Sem (PHP 5 4) (OrbitCatalog reps) t1159 c1159 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n48)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n246)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n238)

def c1160 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),true),((4,3),true)}

def t1160 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1160 : Sem (PHP 5 4) (OrbitCatalog reps) t1160 c1160 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n49)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n247)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n233)

def c1161 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,1),false),((3,2),true),((4,3),true)}

def t1161 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1161 : Sem (PHP 5 4) (OrbitCatalog reps) t1161 c1161 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_1023 (by decide +kernel) (by decide +kernel) n233)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n248)
  · exact (sem_grid_rename reps p5_12034 p4_1023 (by decide +kernel) (by decide +kernel) n235)

def c1162 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),true),((4,3),true)}

def t1162 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1162 : Sem (PHP 5 4) (OrbitCatalog reps) t1162 c1162 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n49)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n249)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n243)

def c1163 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),false),((3,2),true),((4,3),true)}

def t1163 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1163 : Sem (PHP 5 4) (OrbitCatalog reps) t1163 c1163 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c1163 ((1,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c1164 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),false),((3,2),true),((4,3),true)}

def t1164 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1164 : Sem (PHP 5 4) (OrbitCatalog reps) t1164 c1164 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c1164 ((1,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c1165 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,2),true),((4,3),true)}

def t1165 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1165 : Sem (PHP 5 4) (OrbitCatalog reps) t1165 c1165 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3102 (by decide +kernel) (by decide +kernel) n47)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n253)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n250)

def c1166 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,2),true),((4,3),true)}

def t1166 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1166 : Sem (PHP 5 4) (OrbitCatalog reps) t1166 c1166 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n50)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n254)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n251)

def c1167 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,2),true),((4,3),true)}

def t1167 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1167 : Sem (PHP 5 4) (OrbitCatalog reps) t1167 c1167 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n51)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n255)
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n235)

def c1168 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true),((3,2),true),((4,3),true)}

def t1168 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1168 : Sem (PHP 5 4) (OrbitCatalog reps) t1168 c1168 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n51)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n256)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n253)

def c1169 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,2),true),((3,2),true),((4,3),true)}

def t1169 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1169 : Sem (PHP 5 4) (OrbitCatalog reps) t1169 c1169 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c1169 ((0,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c1170 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,2),true),((4,3),true)}

def t1170 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1170 : Sem (PHP 5 4) (OrbitCatalog reps) t1170 c1170 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3102 (by decide +kernel) (by decide +kernel) n48)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n258)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n257)

def c1171 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true),((3,2),true),((4,3),true)}

def t1171 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1171 : Sem (PHP 5 4) (OrbitCatalog reps) t1171 c1171 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n52)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n259)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n258)

def c1172 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,2),true),((4,3),true)}

def t1172 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1172 : Sem (PHP 5 4) (OrbitCatalog reps) t1172 c1172 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n53)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n270)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n236)

def c1173 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,0),true),((3,2),true),((4,3),true)}

def t1173 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1173 : Sem (PHP 5 4) (OrbitCatalog reps) t1173 c1173 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0312 (by decide +kernel) (by decide +kernel) n54)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n271)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n237)

def c1174 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,0),true),((3,2),true),((4,3),true)}

def t1174 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1174 : Sem (PHP 5 4) (OrbitCatalog reps) t1174 c1174 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0312 (by decide +kernel) (by decide +kernel) n55)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n272)
  · exact (sem_grid_rename reps p5_01324 p4_0213 (by decide +kernel) (by decide +kernel) n238)

def c1175 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t1175 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1175 : Sem (PHP 5 4) (OrbitCatalog reps) t1175 c1175 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n236)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n273)
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n250)

def c1176 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,0),true),((3,2),true),((4,3),true)}

def t1176 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1176 : Sem (PHP 5 4) (OrbitCatalog reps) t1176 c1176 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13024 p4_0213 (by decide +kernel) (by decide +kernel) n237)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n274)
  · exact (sem_grid_rename reps p5_02314 p4_0213 (by decide +kernel) (by decide +kernel) n251)

def c1177 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,2),true),((4,3),true)}

def t1177 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1177 : Sem (PHP 5 4) (OrbitCatalog reps) t1177 c1177 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n54)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n275)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n260)

def c1178 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,2),true),((4,3),true)}

def t1178 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1178 : Sem (PHP 5 4) (OrbitCatalog reps) t1178 c1178 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n55)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n276)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n261)

def c1179 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,2),true),((4,3),true)}

def t1179 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1179 : Sem (PHP 5 4) (OrbitCatalog reps) t1179 c1179 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n56)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n277)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n262)

def c1180 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((3,0),true),((3,2),true),((4,3),true)}

def t1180 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1180 : Sem (PHP 5 4) (OrbitCatalog reps) t1180 c1180 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n237)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n278)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n263)

def c1181 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((3,0),true),((3,2),true),((4,3),true)}

def t1181 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1181 : Sem (PHP 5 4) (OrbitCatalog reps) t1181 c1181 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n238)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n279)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n264)

def c1182 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1182 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1182 : Sem (PHP 5 4) (OrbitCatalog reps) t1182 c1182 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0312 (by decide +kernel) (by decide +kernel) n57)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n282)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n239)

def c1183 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,0),true),((3,2),true),((4,3),true)}

def t1183 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1183 : Sem (PHP 5 4) (OrbitCatalog reps) t1183 c1183 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n57)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n283)
  · exact (sem_grid_rename reps p5_03124 p4_0213 (by decide +kernel) (by decide +kernel) n263)

#print axioms n1183

end RUPResearch.KernelCoverage

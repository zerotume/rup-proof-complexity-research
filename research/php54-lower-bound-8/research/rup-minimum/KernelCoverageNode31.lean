import KernelCoverageNode30

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c3872 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3872 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3872 : Sem (PHP 5 4) (OrbitCatalog reps) t3872 c3872 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0321 (by decide +kernel) (by decide +kernel) n3284)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3540)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3530)

def c3873 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3873 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3873 : Sem (PHP 5 4) (OrbitCatalog reps) t3873 c3873 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0321 (by decide +kernel) (by decide +kernel) n3285)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3541)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3531)

def c3874 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3874 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3874 : Sem (PHP 5 4) (OrbitCatalog reps) t3874 c3874 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_0321 (by decide +kernel) (by decide +kernel) n3295)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3542)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3532)

def c3875 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3875 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3875 : Sem (PHP 5 4) (OrbitCatalog reps) t3875 c3875 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3300)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3543)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3533)

def c3876 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3876 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3876 : Sem (PHP 5 4) (OrbitCatalog reps) t3876 c3876 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3877 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3877 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3877 : Sem (PHP 5 4) (OrbitCatalog reps) t3877 c3877 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3878 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3878 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3878 : Sem (PHP 5 4) (OrbitCatalog reps) t3878 c3878 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3879 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3879 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3879 : Sem (PHP 5 4) (OrbitCatalog reps) t3879 c3879 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3880 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3880 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3880 : Sem (PHP 5 4) (OrbitCatalog reps) t3880 c3880 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3881 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3881 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3881 : Sem (PHP 5 4) (OrbitCatalog reps) t3881 c3881 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3882 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3882 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3882 : Sem (PHP 5 4) (OrbitCatalog reps) t3882 c3882 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3883 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3883 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3883 : Sem (PHP 5 4) (OrbitCatalog reps) t3883 c3883 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3884 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3884 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3884 : Sem (PHP 5 4) (OrbitCatalog reps) t3884 c3884 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0321 (by decide +kernel) (by decide +kernel) n3286)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3545)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3544)

def c3885 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3885 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3885 : Sem (PHP 5 4) (OrbitCatalog reps) t3885 c3885 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_1203, by decide +kernel⟩
  · decide +kernel

def c3886 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3886 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3886 : Sem (PHP 5 4) (OrbitCatalog reps) t3886 c3886 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0321 (by decide +kernel) (by decide +kernel) n3262)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3547)
  · exact (sem_grid_rename reps p5_30124 p4_1032 (by decide +kernel) (by decide +kernel) n3456)

def c3887 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3887 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3887 : Sem (PHP 5 4) (OrbitCatalog reps) t3887 c3887 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0321 (by decide +kernel) (by decide +kernel) n3287)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3548)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3546)

def c3888 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3888 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3888 : Sem (PHP 5 4) (OrbitCatalog reps) t3888 c3888 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3889 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3889 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3889 : Sem (PHP 5 4) (OrbitCatalog reps) t3889 c3889 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3890 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),false),((3,3),true)}

def t3890 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3890 : Sem (PHP 5 4) (OrbitCatalog reps) t3890 c3890 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0321 (by decide +kernel) (by decide +kernel) n3263)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3549)
  · exact (sem_grid_rename reps p5_01324 p4_1032 (by decide +kernel) (by decide +kernel) n3477)

def c3891 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),false),((3,3),true)}

def t3891 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3891 : Sem (PHP 5 4) (OrbitCatalog reps) t3891 c3891 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0321 (by decide +kernel) (by decide +kernel) n3271)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3550)
  · exact (sem_grid_rename reps p5_01324 p4_1302 (by decide +kernel) (by decide +kernel) n3478)

def c3892 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,0),false),((3,3),true)}

def t3892 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3892 : Sem (PHP 5 4) (OrbitCatalog reps) t3892 c3892 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31204 p4_0321 (by decide +kernel) (by decide +kernel) n3361)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3551)
  · exact (sem_grid_rename reps p5_02314 p4_1032 (by decide +kernel) (by decide +kernel) n3520)

def c3893 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),false),((3,3),true)}

def t3893 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3893 : Sem (PHP 5 4) (OrbitCatalog reps) t3893 c3893 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0321 (by decide +kernel) (by decide +kernel) n3276)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3552)
  · exact (sem_grid_rename reps p5_01324 p4_1302 (by decide +kernel) (by decide +kernel) n3479)

def c3894 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,0),false),((3,3),true)}

def t3894 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3894 : Sem (PHP 5 4) (OrbitCatalog reps) t3894 c3894 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3308)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3553)
  · exact (sem_grid_rename reps p5_03124 p4_0312 (by decide +kernel) (by decide +kernel) n3376)

def c3895 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),false),((3,0),false),((3,3),true)}

def t3895 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3895 : Sem (PHP 5 4) (OrbitCatalog reps) t3895 c3895 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c3895 ((1,2),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c3896 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),false),((3,0),false),((3,3),true)}

def t3896 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3896 : Sem (PHP 5 4) (OrbitCatalog reps) t3896 c3896 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3549)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3554)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3550)

def c3897 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),true),((2,2),false),((3,0),false),((3,3),true)}

def t3897 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3897 : Sem (PHP 5 4) (OrbitCatalog reps) t3897 c3897 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c3897 ((1,2),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c3898 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,0),false),((3,3),true)}

def t3898 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3898 : Sem (PHP 5 4) (OrbitCatalog reps) t3898 c3898 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3308)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3555)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3549)

def c3899 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),false),((3,0),false),((3,3),true)}

def t3899 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3899 : Sem (PHP 5 4) (OrbitCatalog reps) t3899 c3899 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c3899 ((1,2),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c3900 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),false),((3,0),false),((3,3),true)}

def t3900 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3900 : Sem (PHP 5 4) (OrbitCatalog reps) t3900 c3900 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14023, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3901 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),false),((3,0),false),((3,3),true)}

def t3901 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3901 : Sem (PHP 5 4) (OrbitCatalog reps) t3901 c3901 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c3901 ((0,2),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c3902 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,2),false),((3,0),false),((3,3),true)}

def t3902 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3902 : Sem (PHP 5 4) (OrbitCatalog reps) t3902 c3902 := by
  apply sem_subhit (M := {((1,2),false),((2,2),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3903 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),false),((2,2),false),((3,0),false),((3,3),true)}

def t3903 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3903 : Sem (PHP 5 4) (OrbitCatalog reps) t3903 c3903 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04123, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3904 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,0),false),((3,3),true)}

def t3904 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3904 : Sem (PHP 5 4) (OrbitCatalog reps) t3904 c3904 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0321 (by decide +kernel) (by decide +kernel) n3264)
  · exact (sem_grid_rename reps p5_03124 p4_1032 (by decide +kernel) (by decide +kernel) n3550)
  · exact (sem_grid_rename reps p5_03124 p4_1032 (by decide +kernel) (by decide +kernel) n3480)

def c3905 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,0),false),((3,3),true)}

def t3905 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3905 : Sem (PHP 5 4) (OrbitCatalog reps) t3905 c3905 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_0321 (by decide +kernel) (by decide +kernel) n3272)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3556)
  · exact (sem_grid_rename reps p5_03124 p4_1302 (by decide +kernel) (by decide +kernel) n3481)

def c3906 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true),((3,0),false),((3,3),true)}

def t3906 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3906 : Sem (PHP 5 4) (OrbitCatalog reps) t3906 c3906 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_1023, by decide +kernel⟩
  · decide +kernel

def c3907 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,3),true),((3,0),false),((3,3),true)}

def t3907 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3907 : Sem (PHP 5 4) (OrbitCatalog reps) t3907 c3907 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_1023, by decide +kernel⟩
  · decide +kernel

def c3908 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,3),true),((3,0),false),((3,3),true)}

def t3908 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3908 : Sem (PHP 5 4) (OrbitCatalog reps) t3908 c3908 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0321 (by decide +kernel) (by decide +kernel) n3265)
  · exact (sem_grid_rename reps p5_30124 p4_1032 (by decide +kernel) (by decide +kernel) n3552)
  · exact (sem_grid_rename reps p5_30124 p4_1032 (by decide +kernel) (by decide +kernel) n3483)

def c3909 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,3),true),((3,0),false),((3,3),true)}

def t3909 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3909 : Sem (PHP 5 4) (OrbitCatalog reps) t3909 c3909 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_24103, p4_1023, by decide +kernel⟩
  · decide +kernel

def c3910 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),false),((3,3),true)}

def t3910 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3910 : Sem (PHP 5 4) (OrbitCatalog reps) t3910 c3910 := by
  apply sem_subhit (M := {((1,1),false),((2,2),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3911 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),false),((3,3),true)}

def t3911 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3911 : Sem (PHP 5 4) (OrbitCatalog reps) t3911 c3911 := by
  apply sem_subhit (M := {((2,1),false),((2,2),false),((3,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3912 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3912 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3912 : Sem (PHP 5 4) (OrbitCatalog reps) t3912 c3912 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n3446)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3558)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3557)

def c3913 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,2),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3913 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3913 : Sem (PHP 5 4) (OrbitCatalog reps) t3913 c3913 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_0231, by decide +kernel⟩
  · decide +kernel

def c3914 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3914 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3914 : Sem (PHP 5 4) (OrbitCatalog reps) t3914 c3914 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n3311)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3564)
  · exact (sem_grid_rename reps p5_03124 p4_0132 (by decide +kernel) (by decide +kernel) n3379)

def c3915 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3915 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3915 : Sem (PHP 5 4) (OrbitCatalog reps) t3915 c3915 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n3312)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3565)
  · exact (sem_grid_rename reps p5_03124 p4_0132 (by decide +kernel) (by decide +kernel) n3448)

def c3916 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),false),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3916 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3916 : Sem (PHP 5 4) (OrbitCatalog reps) t3916 c3916 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3917 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3917 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3917 : Sem (PHP 5 4) (OrbitCatalog reps) t3917 c3917 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3311)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3566)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3559)

def c3918 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3918 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3918 : Sem (PHP 5 4) (OrbitCatalog reps) t3918 c3918 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3312)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3567)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3560)

def c3919 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3919 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3919 : Sem (PHP 5 4) (OrbitCatalog reps) t3919 c3919 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3313)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3568)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3561)

def c3920 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3920 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3920 : Sem (PHP 5 4) (OrbitCatalog reps) t3920 c3920 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0132 (by decide +kernel) (by decide +kernel) n3379)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3569)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3562)

def c3921 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3921 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3921 : Sem (PHP 5 4) (OrbitCatalog reps) t3921 c3921 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0132 (by decide +kernel) (by decide +kernel) n3448)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3570)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3563)

def c3922 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3922 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3922 : Sem (PHP 5 4) (OrbitCatalog reps) t3922 c3922 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3923 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3923 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3923 : Sem (PHP 5 4) (OrbitCatalog reps) t3923 c3923 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3924 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),false),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3924 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3924 : Sem (PHP 5 4) (OrbitCatalog reps) t3924 c3924 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3925 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3925 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3925 : Sem (PHP 5 4) (OrbitCatalog reps) t3925 c3925 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3926 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3926 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3926 : Sem (PHP 5 4) (OrbitCatalog reps) t3926 c3926 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,0),false),((3,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24301, p4_3021, by decide +kernel⟩
  · decide +kernel

def c3927 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3927 : List (Fin 5 × Fin 4) := [(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3927 : Sem (PHP 5 4) (OrbitCatalog reps) t3927 c3927 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_1230 (by decide +kernel) (by decide +kernel) n3312)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3572)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3571)

def c3928 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3928 : List (Fin 5 × Fin 4) := [(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3928 : Sem (PHP 5 4) (OrbitCatalog reps) t3928 c3928 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3929 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3929 : List (Fin 5 × Fin 4) := [(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3929 : Sem (PHP 5 4) (OrbitCatalog reps) t3929 c3929 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0231 (by decide +kernel) (by decide +kernel) n3313)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3574)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3573)

def c3930 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true)}

def t3930 : List (Fin 5 × Fin 4) := [(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3930 : Sem (PHP 5 4) (OrbitCatalog reps) t3930 c3930 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3931 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,3),true),((3,1),true),((3,3),true)}

def t3931 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3931 : Sem (PHP 5 4) (OrbitCatalog reps) t3931 c3931 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3932 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),false),((2,3),true),((3,1),true),((3,3),true)}

def t3932 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3932 : Sem (PHP 5 4) (OrbitCatalog reps) t3932 c3932 := by
  apply sem_subhit (M := {((1,1),false),((2,0),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04312, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3933 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((3,3),true)}

def t3933 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3933 : Sem (PHP 5 4) (OrbitCatalog reps) t3933 c3933 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3314)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3576)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3380)

def c3934 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,0),true),((3,1),true),((3,3),true)}

def t3934 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3934 : Sem (PHP 5 4) (OrbitCatalog reps) t3934 c3934 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n3315)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3577)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3381)

def c3935 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,0),true),((3,1),true),((3,3),true)}

def t3935 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3935 : Sem (PHP 5 4) (OrbitCatalog reps) t3935 c3935 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0132 (by decide +kernel) (by decide +kernel) n3316)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3578)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3382)

def c3936 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t3936 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3936 : Sem (PHP 5 4) (OrbitCatalog reps) t3936 c3936 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0132 (by decide +kernel) (by decide +kernel) n3318)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3579)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3383)

def c3937 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t3937 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3937 : Sem (PHP 5 4) (OrbitCatalog reps) t3937 c3937 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n3320)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3580)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3384)

def c3938 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,1),true),((3,3),true)}

def t3938 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3938 : Sem (PHP 5 4) (OrbitCatalog reps) t3938 c3938 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3315)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3581)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3457)

def c3939 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,3),true)}

def t3939 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3939 : Sem (PHP 5 4) (OrbitCatalog reps) t3939 c3939 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3316)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3582)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3458)

def c3940 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,1),true),((3,3),true)}

def t3940 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3940 : Sem (PHP 5 4) (OrbitCatalog reps) t3940 c3940 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3317)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3583)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3459)

def c3941 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((3,0),true),((3,1),true),((3,3),true)}

def t3941 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3941 : Sem (PHP 5 4) (OrbitCatalog reps) t3941 c3941 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n3318)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3584)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3460)

def c3942 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((3,0),true),((3,1),true),((3,3),true)}

def t3942 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3942 : Sem (PHP 5 4) (OrbitCatalog reps) t3942 c3942 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n3319)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3585)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3461)

def c3943 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((3,0),true),((3,1),true),((3,3),true)}

def t3943 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3943 : Sem (PHP 5 4) (OrbitCatalog reps) t3943 c3943 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1032 (by decide +kernel) (by decide +kernel) n3319)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3586)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3462)

def c3944 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,0),true),((3,1),true),((3,3),true)}

def t3944 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3944 : Sem (PHP 5 4) (OrbitCatalog reps) t3944 c3944 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c3944 ((3,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c3945 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((3,0),true),((3,1),true),((3,3),true)}

def t3945 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3945 : Sem (PHP 5 4) (OrbitCatalog reps) t3945 c3945 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3946 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((3,0),true),((3,1),true),((3,3),true)}

def t3946 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3946 : Sem (PHP 5 4) (OrbitCatalog reps) t3946 c3946 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3947 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t3947 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3947 : Sem (PHP 5 4) (OrbitCatalog reps) t3947 c3947 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3320)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3587)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3575)

def c3948 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t3948 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3948 : Sem (PHP 5 4) (OrbitCatalog reps) t3948 c3948 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04123, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3949 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t3949 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3949 : Sem (PHP 5 4) (OrbitCatalog reps) t3949 c3949 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((3,0),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14023, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3950 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t3950 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3950 : Sem (PHP 5 4) (OrbitCatalog reps) t3950 c3950 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c3950 ((3,0),true) [({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c3951 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t3951 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3951 : Sem (PHP 5 4) (OrbitCatalog reps) t3951 c3951 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3952 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true),((3,0),true),((3,1),true),((3,3),true)}

def t3952 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3952 : Sem (PHP 5 4) (OrbitCatalog reps) t3952 c3952 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3953 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t3953 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3953 : Sem (PHP 5 4) (OrbitCatalog reps) t3953 c3953 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n3327)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3588)
  · exact (sem_grid_rename reps p5_03124 p4_0132 (by decide +kernel) (by decide +kernel) n3467)

def c3954 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t3954 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3954 : Sem (PHP 5 4) (OrbitCatalog reps) t3954 c3954 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3955 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t3955 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3955 : Sem (PHP 5 4) (OrbitCatalog reps) t3955 c3955 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c3955 ((2,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false)),({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c3956 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t3956 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3956 : Sem (PHP 5 4) (OrbitCatalog reps) t3956 c3956 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((3,0),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24013, p4_2310, by decide +kernel⟩
  · decide +kernel

def c3957 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t3957 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3957 : Sem (PHP 5 4) (OrbitCatalog reps) t3957 c3957 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3958 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t3958 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3958 : Sem (PHP 5 4) (OrbitCatalog reps) t3958 c3958 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3959 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,3),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t3959 : List (Fin 5 × Fin 4) := [(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3959 : Sem (PHP 5 4) (OrbitCatalog reps) t3959 c3959 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c3959 ((1,3),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((0,2),false),((3,2),false)},((0,2),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c3960 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,3),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t3960 : List (Fin 5 × Fin 4) := [(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3960 : Sem (PHP 5 4) (OrbitCatalog reps) t3960 c3960 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3961 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t3961 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3961 : Sem (PHP 5 4) (OrbitCatalog reps) t3961 c3961 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c3961 ((1,1),true) [({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,2),true)),({((0,2),false),((3,2),false)},((0,2),false)),({((2,2),false),((3,2),false)},((2,2),false)),({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,1),true)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c3962 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,3),true),((3,0),true),((3,1),true),((3,3),true)}

def t3962 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3962 : Sem (PHP 5 4) (OrbitCatalog reps) t3962 c3962 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c3963 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((3,3),true)}

def t3963 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3963 : Sem (PHP 5 4) (OrbitCatalog reps) t3963 c3963 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3328)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3589)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3388)

def c3964 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,0),false),((3,1),true),((3,3),true)}

def t3964 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3964 : Sem (PHP 5 4) (OrbitCatalog reps) t3964 c3964 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n3329)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3590)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3389)

def c3965 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,0),false),((3,1),true),((3,3),true)}

def t3965 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3965 : Sem (PHP 5 4) (OrbitCatalog reps) t3965 c3965 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0132 (by decide +kernel) (by decide +kernel) n3330)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3591)
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n3390)

def c3966 : Clause (Fin 5 × Fin 4) := {((1,2),true),((3,0),false),((3,1),true),((3,3),true)}

def t3966 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3966 : Sem (PHP 5 4) (OrbitCatalog reps) t3966 c3966 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0132 (by decide +kernel) (by decide +kernel) n3388)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3592)
  · exact (sem_grid_rename reps p5_02314 p4_0132 (by decide +kernel) (by decide +kernel) n3409)

def c3967 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((3,0),false),((3,1),true),((3,3),true)}

def t3967 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3967 : Sem (PHP 5 4) (OrbitCatalog reps) t3967 c3967 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13024 p4_0132 (by decide +kernel) (by decide +kernel) n3389)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3593)
  · exact (sem_grid_rename reps p5_02314 p4_0132 (by decide +kernel) (by decide +kernel) n3410)

def c3968 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((3,0),false),((3,1),true),((3,3),true)}

def t3968 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3968 : Sem (PHP 5 4) (OrbitCatalog reps) t3968 c3968 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_0132 (by decide +kernel) (by decide +kernel) n3409)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3594)
  · exact (sem_grid_rename reps p5_12304 p4_0132 (by decide +kernel) (by decide +kernel) n3416)

def c3969 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),false),((3,1),true),((3,3),true)}

def t3969 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3969 : Sem (PHP 5 4) (OrbitCatalog reps) t3969 c3969 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3329)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3595)
  · exact (sem_grid_rename reps p5_01324 p4_1032 (by decide +kernel) (by decide +kernel) n3494)

def c3970 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),false),((3,1),true),((3,3),true)}

def t3970 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3970 : Sem (PHP 5 4) (OrbitCatalog reps) t3970 c3970 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3330)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3596)
  · exact (sem_grid_rename reps p5_01324 p4_1032 (by decide +kernel) (by decide +kernel) n3495)

def c3971 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),false),((3,1),true),((3,3),true)}

def t3971 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3971 : Sem (PHP 5 4) (OrbitCatalog reps) t3971 c3971 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3331)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3597)
  · exact (sem_grid_rename reps p5_01324 p4_1032 (by decide +kernel) (by decide +kernel) n3496)

def c3972 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),true),((3,0),false),((3,1),true),((3,3),true)}

def t3972 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3972 : Sem (PHP 5 4) (OrbitCatalog reps) t3972 c3972 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0132 (by decide +kernel) (by decide +kernel) n3389)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3598)
  · exact (sem_grid_rename reps p5_02314 p4_1032 (by decide +kernel) (by decide +kernel) n3522)

def c3973 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((3,0),false),((3,1),true),((3,3),true)}

def t3973 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3973 : Sem (PHP 5 4) (OrbitCatalog reps) t3973 c3973 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0132 (by decide +kernel) (by decide +kernel) n3390)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3599)
  · exact (sem_grid_rename reps p5_02314 p4_1032 (by decide +kernel) (by decide +kernel) n3523)

def c3974 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),true),((3,0),false),((3,1),true),((3,3),true)}

def t3974 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3974 : Sem (PHP 5 4) (OrbitCatalog reps) t3974 c3974 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_0132 (by decide +kernel) (by decide +kernel) n3410)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3600)
  · exact (sem_grid_rename reps p5_12304 p4_1032 (by decide +kernel) (by decide +kernel) n3528)

def c3975 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),false),((3,1),true),((3,3),true)}

def t3975 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3975 : Sem (PHP 5 4) (OrbitCatalog reps) t3975 c3975 := by
  apply sem_redundant (l := ((3,1),true)) (by decide +kernel)
  exact php_redundant_trace c3975 ((3,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((2,1),false),((3,1),false)},((3,1),false))] (by decide +kernel) (by decide +kernel)

def c3976 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((3,0),false),((3,1),true),((3,3),true)}

def t3976 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3976 : Sem (PHP 5 4) (OrbitCatalog reps) t3976 c3976 := by
  apply sem_subhit (M := {((1,2),true),((2,1),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04123, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3977 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((3,0),false),((3,1),true),((3,3),true)}

def t3977 : List (Fin 5 × Fin 4) := [(2,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3977 : Sem (PHP 5 4) (OrbitCatalog reps) t3977 c3977 := by
  apply sem_subhit (M := {((0,2),true),((2,1),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_14023, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3978 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3978 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3978 : Sem (PHP 5 4) (OrbitCatalog reps) t3978 c3978 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n3332)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3601)
  · exact (sem_grid_rename reps p5_03124 p4_0132 (by decide +kernel) (by decide +kernel) n3391)

def c3979 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3979 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3979 : Sem (PHP 5 4) (OrbitCatalog reps) t3979 c3979 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3332)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3602)
  · exact (sem_grid_rename reps p5_03124 p4_1032 (by decide +kernel) (by decide +kernel) n3497)

def c3980 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3980 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3980 : Sem (PHP 5 4) (OrbitCatalog reps) t3980 c3980 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3333)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3603)
  · exact (sem_grid_rename reps p5_03124 p4_1032 (by decide +kernel) (by decide +kernel) n3498)

def c3981 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3981 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3981 : Sem (PHP 5 4) (OrbitCatalog reps) t3981 c3981 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0132 (by decide +kernel) (by decide +kernel) n3391)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3604)
  · exact (sem_grid_rename reps p5_23014 p4_1032 (by decide +kernel) (by decide +kernel) n3524)

def c3982 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3982 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3982 : Sem (PHP 5 4) (OrbitCatalog reps) t3982 c3982 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3983 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3983 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3983 : Sem (PHP 5 4) (OrbitCatalog reps) t3983 c3983 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3984 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3984 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3984 : Sem (PHP 5 4) (OrbitCatalog reps) t3984 c3984 := by
  apply sem_subhit (M := {((0,2),true),((1,1),false),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_24013, p4_3012, by decide +kernel⟩
  · decide +kernel

def c3985 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3985 : List (Fin 5 × Fin 4) := [(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3985 : Sem (PHP 5 4) (OrbitCatalog reps) t3985 c3985 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0231 (by decide +kernel) (by decide +kernel) n3333)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3605)
  · exact (sem_grid_rename reps p5_30124 p4_1032 (by decide +kernel) (by decide +kernel) n3500)

def c3986 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,3),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3986 : List (Fin 5 × Fin 4) := [(0,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3986 : Sem (PHP 5 4) (OrbitCatalog reps) t3986 c3986 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_24103, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3987 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3987 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3987 : Sem (PHP 5 4) (OrbitCatalog reps) t3987 c3987 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n3334)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3606)
  · exact (sem_grid_rename reps p5_03124 p4_0132 (by decide +kernel) (by decide +kernel) n3392)

def c3988 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3988 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3988 : Sem (PHP 5 4) (OrbitCatalog reps) t3988 c3988 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,3),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04123, p4_2031, by decide +kernel⟩
  · decide +kernel

def c3989 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,1),true),((2,3),true),((3,0),false),((3,1),true),((3,3),true)}

def t3989 : List (Fin 5 × Fin 4) := [(1,2),(4,0),(4,1),(4,2),(4,3)]

theorem n3989 : Sem (PHP 5 4) (OrbitCatalog reps) t3989 c3989 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04213, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3990 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,1),true),((3,3),true)}

def t3990 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3990 : Sem (PHP 5 4) (OrbitCatalog reps) t3990 c3990 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3288)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3589)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3576)

def c3991 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),false),((3,1),true),((3,3),true)}

def t3991 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3991 : Sem (PHP 5 4) (OrbitCatalog reps) t3991 c3991 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_0231, by decide +kernel⟩
  · decide +kernel

def c3992 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),false),((3,1),true),((3,3),true)}

def t3992 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3992 : Sem (PHP 5 4) (OrbitCatalog reps) t3992 c3992 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_0231, by decide +kernel⟩
  · decide +kernel

def c3993 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),false),((3,1),true),((3,3),true)}

def t3993 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3993 : Sem (PHP 5 4) (OrbitCatalog reps) t3993 c3993 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3291)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3595)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3581)

def c3994 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),false),((3,1),true),((3,3),true)}

def t3994 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3994 : Sem (PHP 5 4) (OrbitCatalog reps) t3994 c3994 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_0231, by decide +kernel⟩
  · decide +kernel

def c3995 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),false),((3,1),true),((3,3),true)}

def t3995 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3995 : Sem (PHP 5 4) (OrbitCatalog reps) t3995 c3995 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_0231, by decide +kernel⟩
  · decide +kernel

def c3996 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),false),((2,3),true),((3,1),true),((3,3),true)}

def t3996 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3996 : Sem (PHP 5 4) (OrbitCatalog reps) t3996 c3996 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_0231, by decide +kernel⟩
  · decide +kernel

def c3997 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),false),((2,3),true),((3,1),true),((3,3),true)}

def t3997 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3997 : Sem (PHP 5 4) (OrbitCatalog reps) t3997 c3997 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_0213, by decide +kernel⟩
  · decide +kernel

def c3998 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),false),((2,3),true),((3,1),true),((3,3),true)}

def t3998 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3998 : Sem (PHP 5 4) (OrbitCatalog reps) t3998 c3998 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_0213, by decide +kernel⟩
  · decide +kernel

def c3999 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),false),((2,3),true),((3,1),true),((3,3),true)}

def t3999 : List (Fin 5 × Fin 4) := [(3,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3999 : Sem (PHP 5 4) (OrbitCatalog reps) t3999 c3999 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_0231, by decide +kernel⟩
  · decide +kernel

#print axioms n3999

end RUPResearch.KernelCoverage

import KernelCoverageNode29

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c3744 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true)}

def t3744 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3744 : Sem (PHP 5 4) (OrbitCatalog reps) t3744 c3744 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3265)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3401)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3390)

def c3745 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),false),((3,3),true)}

def t3745 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3745 : Sem (PHP 5 4) (OrbitCatalog reps) t3745 c3745 := by
  apply sem_subhit (M := {((1,1),false),((2,2),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3746 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,2),false),((3,3),true)}

def t3746 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3746 : Sem (PHP 5 4) (OrbitCatalog reps) t3746 c3746 := by
  apply sem_subhit (M := {((1,1),false),((2,2),false),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_04321, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3747 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),false),((3,3),true)}

def t3747 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3747 : Sem (PHP 5 4) (OrbitCatalog reps) t3747 c3747 := by
  apply sem_subhit (M := {((2,1),false),((2,2),false),((3,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01432, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3748 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,3),true),((3,3),true)}

def t3748 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3748 : Sem (PHP 5 4) (OrbitCatalog reps) t3748 c3748 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3268)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3403)
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3360)

def c3749 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,3),true),((3,3),true)}

def t3749 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3749 : Sem (PHP 5 4) (OrbitCatalog reps) t3749 c3749 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3269)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3404)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3402)

def c3750 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,2),true),((2,3),true),((3,3),true)}

def t3750 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3750 : Sem (PHP 5 4) (OrbitCatalog reps) t3750 c3750 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3271)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3405)
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3361)

def c3751 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,3),true),((3,3),true)}

def t3751 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3751 : Sem (PHP 5 4) (OrbitCatalog reps) t3751 c3751 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3021 (by decide +kernel) (by decide +kernel) n3255)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3405)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3403)

def c3752 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,3),true),((3,3),true)}

def t3752 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3752 : Sem (PHP 5 4) (OrbitCatalog reps) t3752 c3752 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3268)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3409)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3406)

def c3753 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true)}

def t3753 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3753 : Sem (PHP 5 4) (OrbitCatalog reps) t3753 c3753 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3269)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3410)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3407)

def c3754 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true)}

def t3754 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3754 : Sem (PHP 5 4) (OrbitCatalog reps) t3754 c3754 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3270)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3411)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3408)

def c3755 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true)}

def t3755 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3755 : Sem (PHP 5 4) (OrbitCatalog reps) t3755 c3755 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3272)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3412)
  · exact (sem_grid_rename reps p5_10234 p4_2103 (by decide +kernel) (by decide +kernel) n3404)

def c3756 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,3),true),((3,3),true)}

def t3756 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3756 : Sem (PHP 5 4) (OrbitCatalog reps) t3756 c3756 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3271)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3413)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3409)

def c3757 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true)}

def t3757 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3757 : Sem (PHP 5 4) (OrbitCatalog reps) t3757 c3757 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3272)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3414)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n3410)

def c3758 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),false),((2,3),true),((3,3),true)}

def t3758 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3758 : Sem (PHP 5 4) (OrbitCatalog reps) t3758 c3758 := by
  apply sem_subhit (M := {((0,1),false),((1,2),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3759 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),false),((2,3),true),((3,3),true)}

def t3759 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3759 : Sem (PHP 5 4) (OrbitCatalog reps) t3759 c3759 := by
  apply sem_subhit (M := {((1,1),false),((1,2),false),((2,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3760 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,3),true)}

def t3760 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3760 : Sem (PHP 5 4) (OrbitCatalog reps) t3760 c3760 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3275)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3416)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3415)

def c3761 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,3),true),((2,3),true),((3,3),true)}

def t3761 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3761 : Sem (PHP 5 4) (OrbitCatalog reps) t3761 c3761 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n3276)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3417)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n3416)

def c3762 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false),((1,3),true),((2,3),true),((3,3),true)}

def t3762 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3762 : Sem (PHP 5 4) (OrbitCatalog reps) t3762 c3762 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((1,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_0123, by decide +kernel⟩
  · decide +kernel

def c3763 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3763 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3763 : Sem (PHP 5 4) (OrbitCatalog reps) t3763 c3763 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3278)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3422)
  · exact (sem_grid_rename reps p5_03124 p4_0312 (by decide +kernel) (by decide +kernel) n3363)

def c3764 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3764 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3764 : Sem (PHP 5 4) (OrbitCatalog reps) t3764 c3764 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0312 (by decide +kernel) (by decide +kernel) n3279)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3423)
  · exact (sem_grid_rename reps p5_03124 p4_0312 (by decide +kernel) (by decide +kernel) n3364)

def c3765 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3765 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3765 : Sem (PHP 5 4) (OrbitCatalog reps) t3765 c3765 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3363)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3424)
  · exact (sem_grid_rename reps p5_23014 p4_0312 (by decide +kernel) (by decide +kernel) n3402)

def c3766 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3766 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3766 : Sem (PHP 5 4) (OrbitCatalog reps) t3766 c3766 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0123 (by decide +kernel) (by decide +kernel) n3418)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3425)
  · exact (sem_grid_rename reps p5_10234 p4_0123 (by decide +kernel) (by decide +kernel) n3420)

def c3767 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3767 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3767 : Sem (PHP 5 4) (OrbitCatalog reps) t3767 c3767 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3279)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3426)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3418)

def c3768 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3768 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3768 : Sem (PHP 5 4) (OrbitCatalog reps) t3768 c3768 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3280)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3427)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3419)

def c3769 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3769 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3769 : Sem (PHP 5 4) (OrbitCatalog reps) t3769 c3769 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3364)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3428)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3420)

def c3770 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3770 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3770 : Sem (PHP 5 4) (OrbitCatalog reps) t3770 c3770 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0123 (by decide +kernel) (by decide +kernel) n3419)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3429)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3421)

def c3771 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3771 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3771 : Sem (PHP 5 4) (OrbitCatalog reps) t3771 c3771 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3281)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3430)
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3365)

def c3772 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3772 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3772 : Sem (PHP 5 4) (OrbitCatalog reps) t3772 c3772 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3282)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3431)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3420)

def c3773 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3773 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3773 : Sem (PHP 5 4) (OrbitCatalog reps) t3773 c3773 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3284)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3432)
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3366)

def c3774 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3774 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3774 : Sem (PHP 5 4) (OrbitCatalog reps) t3774 c3774 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3285)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3433)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3421)

def c3775 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3775 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3775 : Sem (PHP 5 4) (OrbitCatalog reps) t3775 c3775 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3434)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3437)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3435)

def c3776 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3776 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3776 : Sem (PHP 5 4) (OrbitCatalog reps) t3776 c3776 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_1032 (by decide +kernel) (by decide +kernel) n3435)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3439)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3438)

def c3777 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3777 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3777 : Sem (PHP 5 4) (OrbitCatalog reps) t3777 c3777 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_1032 (by decide +kernel) (by decide +kernel) n3435)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3443)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3440)

def c3778 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3778 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3778 : Sem (PHP 5 4) (OrbitCatalog reps) t3778 c3778 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_1032 (by decide +kernel) (by decide +kernel) n3436)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3444)
  · exact (sem_grid_rename reps p5_01324 p4_1032 (by decide +kernel) (by decide +kernel) n3441)

def c3779 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3779 : List (Fin 5 × Fin 4) := [(0,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3779 : Sem (PHP 5 4) (OrbitCatalog reps) t3779 c3779 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3445)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3447)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3446)

def c3780 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3780 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3780 : Sem (PHP 5 4) (OrbitCatalog reps) t3780 c3780 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3440)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3449)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3446)

def c3781 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3781 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3781 : Sem (PHP 5 4) (OrbitCatalog reps) t3781 c3781 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3450)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3454)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3452)

def c3782 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3782 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3782 : Sem (PHP 5 4) (OrbitCatalog reps) t3782 c3782 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3451)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3455)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3453)

def c3783 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3783 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3783 : Sem (PHP 5 4) (OrbitCatalog reps) t3783 c3783 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3450)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3475)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3470)

def c3784 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true)}

def t3784 : List (Fin 5 × Fin 4) := [(2,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3784 : Sem (PHP 5 4) (OrbitCatalog reps) t3784 c3784 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3452)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3476)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3472)

def c3785 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,0),true),((3,3),true)}

def t3785 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3785 : Sem (PHP 5 4) (OrbitCatalog reps) t3785 c3785 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0321 (by decide +kernel) (by decide +kernel) n3256)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3477)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3434)

def c3786 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3786 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3786 : Sem (PHP 5 4) (OrbitCatalog reps) t3786 c3786 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0321 (by decide +kernel) (by decide +kernel) n3257)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3478)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3435)

def c3787 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3787 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3787 : Sem (PHP 5 4) (OrbitCatalog reps) t3787 c3787 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0321 (by decide +kernel) (by decide +kernel) n3258)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3479)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3436)

def c3788 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3788 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3788 : Sem (PHP 5 4) (OrbitCatalog reps) t3788 c3788 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0321 (by decide +kernel) (by decide +kernel) n3268)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3480)
  · exact (sem_grid_rename reps p5_01324 p4_1302 (by decide +kernel) (by decide +kernel) n3435)

def c3789 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3789 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3789 : Sem (PHP 5 4) (OrbitCatalog reps) t3789 c3789 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0321 (by decide +kernel) (by decide +kernel) n3269)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3481)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3438)

def c3790 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3790 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3790 : Sem (PHP 5 4) (OrbitCatalog reps) t3790 c3790 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31204 p4_0321 (by decide +kernel) (by decide +kernel) n3360)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3482)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3445)

def c3791 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3791 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3791 : Sem (PHP 5 4) (OrbitCatalog reps) t3791 c3791 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0321 (by decide +kernel) (by decide +kernel) n3275)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3483)
  · exact (sem_grid_rename reps p5_01324 p4_1302 (by decide +kernel) (by decide +kernel) n3436)

def c3792 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3792 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3792 : Sem (PHP 5 4) (OrbitCatalog reps) t3792 c3792 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0312 (by decide +kernel) (by decide +kernel) n3281)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3484)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3440)

def c3793 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3793 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3793 : Sem (PHP 5 4) (OrbitCatalog reps) t3793 c3793 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0312 (by decide +kernel) (by decide +kernel) n3282)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3485)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3441)

def c3794 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3794 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3794 : Sem (PHP 5 4) (OrbitCatalog reps) t3794 c3794 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_31024 p4_0312 (by decide +kernel) (by decide +kernel) n3365)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3486)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3446)

def c3795 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3795 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3795 : Sem (PHP 5 4) (OrbitCatalog reps) t3795 c3795 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_21034 p4_0213 (by decide +kernel) (by decide +kernel) n3420)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3487)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3448)

def c3796 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3796 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3796 : Sem (PHP 5 4) (OrbitCatalog reps) t3796 c3796 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0312 (by decide +kernel) (by decide +kernel) n3283)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3488)
  · exact (sem_grid_rename reps p5_01324 p4_1302 (by decide +kernel) (by decide +kernel) n3441)

def c3797 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3797 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3797 : Sem (PHP 5 4) (OrbitCatalog reps) t3797 c3797 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0312 (by decide +kernel) (by decide +kernel) n3286)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3489)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3442)

def c3798 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3798 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3798 : Sem (PHP 5 4) (OrbitCatalog reps) t3798 c3798 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_1302 (by decide +kernel) (by decide +kernel) n3435)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3490)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3450)

def c3799 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3799 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3799 : Sem (PHP 5 4) (OrbitCatalog reps) t3799 c3799 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3438)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3491)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3451)

def c3800 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3800 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3800 : Sem (PHP 5 4) (OrbitCatalog reps) t3800 c3800 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13024 p4_1302 (by decide +kernel) (by decide +kernel) n3441)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3492)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3453)

def c3801 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,2),true),((3,0),true),((3,3),true)}

def t3801 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3801 : Sem (PHP 5 4) (OrbitCatalog reps) t3801 c3801 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n3452)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3493)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3456)

def c3802 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3802 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3802 : Sem (PHP 5 4) (OrbitCatalog reps) t3802 c3802 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3278)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3494)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3457)

def c3803 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3803 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3803 : Sem (PHP 5 4) (OrbitCatalog reps) t3803 c3803 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3279)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3495)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3458)

def c3804 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3804 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3804 : Sem (PHP 5 4) (OrbitCatalog reps) t3804 c3804 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3280)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3496)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3459)

def c3805 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3805 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3805 : Sem (PHP 5 4) (OrbitCatalog reps) t3805 c3805 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3281)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3497)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3460)

def c3806 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3806 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3806 : Sem (PHP 5 4) (OrbitCatalog reps) t3806 c3806 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3282)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3498)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3461)

def c3807 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3807 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3807 : Sem (PHP 5 4) (OrbitCatalog reps) t3807 c3807 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3365)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3499)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3467)

def c3808 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3808 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3808 : Sem (PHP 5 4) (OrbitCatalog reps) t3808 c3808 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3283)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3500)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3462)

def c3809 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3809 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3809 : Sem (PHP 5 4) (OrbitCatalog reps) t3809 c3809 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3284)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3501)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3463)

def c3810 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3810 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3810 : Sem (PHP 5 4) (OrbitCatalog reps) t3810 c3810 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3285)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3502)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3464)

def c3811 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3811 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3811 : Sem (PHP 5 4) (OrbitCatalog reps) t3811 c3811 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0312 (by decide +kernel) (by decide +kernel) n3366)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3503)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n3468)

def c3812 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3812 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3812 : Sem (PHP 5 4) (OrbitCatalog reps) t3812 c3812 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n3421)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3504)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3469)

def c3813 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3813 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3813 : Sem (PHP 5 4) (OrbitCatalog reps) t3813 c3813 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3286)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3505)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3465)

def c3814 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3814 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3814 : Sem (PHP 5 4) (OrbitCatalog reps) t3814 c3814 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3287)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3506)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3466)

def c3815 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3815 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3815 : Sem (PHP 5 4) (OrbitCatalog reps) t3815 c3815 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3440)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3507)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3470)

def c3816 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3816 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3816 : Sem (PHP 5 4) (OrbitCatalog reps) t3816 c3816 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3441)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3508)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3471)

def c3817 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3817 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3817 : Sem (PHP 5 4) (OrbitCatalog reps) t3817 c3817 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3442)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3509)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3473)

def c3818 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true)}

def t3818 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3818 : Sem (PHP 5 4) (OrbitCatalog reps) t3818 c3818 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0213 (by decide +kernel) (by decide +kernel) n3453)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3510)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3474)

def c3819 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,0),true),((3,3),true)}

def t3819 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3819 : Sem (PHP 5 4) (OrbitCatalog reps) t3819 c3819 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3288)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3511)
  · exact (sem_grid_rename reps p5_03124 p4_0312 (by decide +kernel) (by decide +kernel) n3367)

def c3820 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3820 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3820 : Sem (PHP 5 4) (OrbitCatalog reps) t3820 c3820 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c3820 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c3821 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3821 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3821 : Sem (PHP 5 4) (OrbitCatalog reps) t3821 c3821 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3291)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n3512)
  · exact (sem_grid_rename reps p5_03124 p4_0312 (by decide +kernel) (by decide +kernel) n3370)

def c3822 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,0),true),((3,3),true)}

def t3822 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3822 : Sem (PHP 5 4) (OrbitCatalog reps) t3822 c3822 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3288)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3513)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3477)

def c3823 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3823 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3823 : Sem (PHP 5 4) (OrbitCatalog reps) t3823 c3823 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3824 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3824 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3824 : Sem (PHP 5 4) (OrbitCatalog reps) t3824 c3824 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3825 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3825 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3825 : Sem (PHP 5 4) (OrbitCatalog reps) t3825 c3825 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c3825 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c3826 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3826 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3826 : Sem (PHP 5 4) (OrbitCatalog reps) t3826 c3826 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3827 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3827 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3827 : Sem (PHP 5 4) (OrbitCatalog reps) t3827 c3827 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3827 ((0,1),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,1),true)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c3828 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3828 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3828 : Sem (PHP 5 4) (OrbitCatalog reps) t3828 c3828 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c3828 ((0,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c3829 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3829 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3829 : Sem (PHP 5 4) (OrbitCatalog reps) t3829 c3829 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3830 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3830 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3830 : Sem (PHP 5 4) (OrbitCatalog reps) t3830 c3830 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3831 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3831 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3831 : Sem (PHP 5 4) (OrbitCatalog reps) t3831 c3831 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3832 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3832 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3832 : Sem (PHP 5 4) (OrbitCatalog reps) t3832 c3832 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3833 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3833 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3833 : Sem (PHP 5 4) (OrbitCatalog reps) t3833 c3833 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c3833 ((1,1),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,1),true)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((1,1),false),((3,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c3834 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3834 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3834 : Sem (PHP 5 4) (OrbitCatalog reps) t3834 c3834 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3835 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true)}

def t3835 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3835 : Sem (PHP 5 4) (OrbitCatalog reps) t3835 c3835 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3835 ((0,1),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,1),true)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c3836 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,2),false),((3,0),true),((3,3),true)}

def t3836 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3836 : Sem (PHP 5 4) (OrbitCatalog reps) t3836 c3836 := by
  apply sem_subhit (M := {((1,2),false),((2,2),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_12034, p4_2013, by decide +kernel⟩
  · decide +kernel

def c3837 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3837 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3837 : Sem (PHP 5 4) (OrbitCatalog reps) t3837 c3837 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3291)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3514)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3494)

def c3838 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3838 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3838 : Sem (PHP 5 4) (OrbitCatalog reps) t3838 c3838 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3839 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3839 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3839 : Sem (PHP 5 4) (OrbitCatalog reps) t3839 c3839 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3840 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3840 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3840 : Sem (PHP 5 4) (OrbitCatalog reps) t3840 c3840 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c3840 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c3841 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3841 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3841 : Sem (PHP 5 4) (OrbitCatalog reps) t3841 c3841 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3842 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3842 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3842 : Sem (PHP 5 4) (OrbitCatalog reps) t3842 c3842 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3842 ((0,1),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,1),true)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c3843 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3843 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3843 : Sem (PHP 5 4) (OrbitCatalog reps) t3843 c3843 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c3843 ((0,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c3844 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3844 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3844 : Sem (PHP 5 4) (OrbitCatalog reps) t3844 c3844 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3845 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3845 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3845 : Sem (PHP 5 4) (OrbitCatalog reps) t3845 c3845 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3846 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3846 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3846 : Sem (PHP 5 4) (OrbitCatalog reps) t3846 c3846 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3847 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3847 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3847 : Sem (PHP 5 4) (OrbitCatalog reps) t3847 c3847 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c3848 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3848 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3848 : Sem (PHP 5 4) (OrbitCatalog reps) t3848 c3848 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c3848 ((1,1),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,1),true)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false)),({((2,1),false),((3,1),false)},((2,1),false)),({((1,1),false),((3,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c3849 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3849 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3849 : Sem (PHP 5 4) (OrbitCatalog reps) t3849 c3849 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3850 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true)}

def t3850 : List (Fin 5 × Fin 4) := [(2,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3850 : Sem (PHP 5 4) (OrbitCatalog reps) t3850 c3850 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c3850 ((0,1),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,1),true)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c3851 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3851 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3851 : Sem (PHP 5 4) (OrbitCatalog reps) t3851 c3851 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0321 (by decide +kernel) (by decide +kernel) n3259)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3520)
  · exact (sem_grid_rename reps p5_03124 p4_1032 (by decide +kernel) (by decide +kernel) n3445)

def c3852 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3852 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3852 : Sem (PHP 5 4) (OrbitCatalog reps) t3852 c3852 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0312 (by decide +kernel) (by decide +kernel) n3294)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3521)
  · exact (sem_grid_rename reps p5_03124 p4_1302 (by decide +kernel) (by decide +kernel) n3446)

def c3853 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3853 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3853 : Sem (PHP 5 4) (OrbitCatalog reps) t3853 c3853 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0321 (by decide +kernel) (by decide +kernel) n3281)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3522)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3515)

def c3854 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3854 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3854 : Sem (PHP 5 4) (OrbitCatalog reps) t3854 c3854 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0321 (by decide +kernel) (by decide +kernel) n3282)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3523)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3516)

def c3855 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3855 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3855 : Sem (PHP 5 4) (OrbitCatalog reps) t3855 c3855 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3294)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3524)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3517)

def c3856 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3856 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3856 : Sem (PHP 5 4) (OrbitCatalog reps) t3856 c3856 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n3295)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3525)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n3518)

def c3857 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true)}

def t3857 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3857 : Sem (PHP 5 4) (OrbitCatalog reps) t3857 c3857 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_1302 (by decide +kernel) (by decide +kernel) n3446)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3526)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3519)

def c3858 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true)}

def t3858 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3858 : Sem (PHP 5 4) (OrbitCatalog reps) t3858 c3858 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3859 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true)}

def t3859 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3859 : Sem (PHP 5 4) (OrbitCatalog reps) t3859 c3859 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3860 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true)}

def t3860 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3860 : Sem (PHP 5 4) (OrbitCatalog reps) t3860 c3860 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_1203, by decide +kernel⟩
  · decide +kernel

def c3861 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true)}

def t3861 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3861 : Sem (PHP 5 4) (OrbitCatalog reps) t3861 c3861 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3862 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true)}

def t3862 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3862 : Sem (PHP 5 4) (OrbitCatalog reps) t3862 c3862 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_1203, by decide +kernel⟩
  · decide +kernel

def c3863 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true)}

def t3863 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3863 : Sem (PHP 5 4) (OrbitCatalog reps) t3863 c3863 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_1230, by decide +kernel⟩
  · decide +kernel

def c3864 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true)}

def t3864 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3864 : Sem (PHP 5 4) (OrbitCatalog reps) t3864 c3864 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_1203, by decide +kernel⟩
  · decide +kernel

def c3865 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true)}

def t3865 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3865 : Sem (PHP 5 4) (OrbitCatalog reps) t3865 c3865 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0321 (by decide +kernel) (by decide +kernel) n3283)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3528)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3527)

def c3866 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,3),true),((2,3),true),((3,0),true),((3,3),true)}

def t3866 : List (Fin 5 × Fin 4) := [(0,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3866 : Sem (PHP 5 4) (OrbitCatalog reps) t3866 c3866 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_1203, by decide +kernel⟩
  · decide +kernel

def c3867 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3867 : List (Fin 5 × Fin 4) := [(1,0),(4,0),(4,1),(4,2),(4,3)]

theorem n3867 : Sem (PHP 5 4) (OrbitCatalog reps) t3867 c3867 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3529)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3535)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3534)

def c3868 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3868 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3868 : Sem (PHP 5 4) (OrbitCatalog reps) t3868 c3868 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0321 (by decide +kernel) (by decide +kernel) n3260)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3536)
  · exact (sem_grid_rename reps p5_03124 p4_1032 (by decide +kernel) (by decide +kernel) n3450)

def c3869 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3869 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3869 : Sem (PHP 5 4) (OrbitCatalog reps) t3869 c3869 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0321 (by decide +kernel) (by decide +kernel) n3261)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3537)
  · exact (sem_grid_rename reps p5_03124 p4_1032 (by decide +kernel) (by decide +kernel) n3452)

def c3870 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3870 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3870 : Sem (PHP 5 4) (OrbitCatalog reps) t3870 c3870 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_0321 (by decide +kernel) (by decide +kernel) n3270)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3538)
  · exact (sem_grid_rename reps p5_03124 p4_1302 (by decide +kernel) (by decide +kernel) n3451)

def c3871 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true)}

def t3871 : List (Fin 5 × Fin 4) := [(1,1),(4,0),(4,1),(4,2),(4,3)]

theorem n3871 : Sem (PHP 5 4) (OrbitCatalog reps) t3871 c3871 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32014 p4_0321 (by decide +kernel) (by decide +kernel) n3295)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n3539)
  · exact (sem_grid_rename reps p5_03124 p4_1302 (by decide +kernel) (by decide +kernel) n3453)

#print axioms n3871

end RUPResearch.KernelCoverage

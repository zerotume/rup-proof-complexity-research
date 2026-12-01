import KernelCoverageNode38

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c4896 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true)}

def t4896 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4896 : Sem (PHP 5 4) (OrbitCatalog reps) t4896 c4896 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4896 ((1,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true)),({((0,0),false),((2,0),false)},((0,0),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4897 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true)}

def t4897 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4897 : Sem (PHP 5 4) (OrbitCatalog reps) t4897 c4897 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c4897 ((1,0),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true)),({((0,0),false),((2,0),false)},((0,0),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c4898 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true)}

def t4898 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4898 : Sem (PHP 5 4) (OrbitCatalog reps) t4898 c4898 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,1),true),((2,2),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4899 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true)}

def t4899 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4899 : Sem (PHP 5 4) (OrbitCatalog reps) t4899 c4899 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((1,3),true),((2,1),true),((2,2),true),((2,3),true)})
  · exact ⟨{((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03412, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4900 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4900 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4900 : Sem (PHP 5 4) (OrbitCatalog reps) t4900 c4900 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4629)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4728)
  · exact (sem_grid_rename reps p5_02134 p4_3201 (by decide +kernel) (by decide +kernel) n4707)

def c4901 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4901 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4901 : Sem (PHP 5 4) (OrbitCatalog reps) t4901 c4901 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c4901 ((0,0),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true)),({((1,0),false),((2,0),false)},((2,0),false)),({((1,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c4902 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4902 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4902 : Sem (PHP 5 4) (OrbitCatalog reps) t4902 c4902 := by
  apply sem_subhit (M := {((0,2),true),((1,2),true),((1,3),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4903 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((2,2),true),((2,3),true)}

def t4903 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4903 : Sem (PHP 5 4) (OrbitCatalog reps) t4903 c4903 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4729)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4732)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4730)

def c4904 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((2,3),true)}

def t4904 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4904 : Sem (PHP 5 4) (OrbitCatalog reps) t4904 c4904 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4625)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4729)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4723)

def c4905 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((2,2),true),((2,3),true)}

def t4905 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4905 : Sem (PHP 5 4) (OrbitCatalog reps) t4905 c4905 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4626)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4730)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4724)

def c4906 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((2,2),true),((2,3),true)}

def t4906 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4906 : Sem (PHP 5 4) (OrbitCatalog reps) t4906 c4906 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4627)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4731)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4725)

def c4907 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4907 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4907 : Sem (PHP 5 4) (OrbitCatalog reps) t4907 c4907 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4628)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4733)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4726)

def c4908 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4908 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4908 : Sem (PHP 5 4) (OrbitCatalog reps) t4908 c4908 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4629)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4734)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4727)

def c4909 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4909 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4909 : Sem (PHP 5 4) (OrbitCatalog reps) t4909 c4909 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c4909 ((0,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c4910 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4910 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4910 : Sem (PHP 5 4) (OrbitCatalog reps) t4910 c4910 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c4910 ((0,0),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true)),({((1,0),false),((2,0),false)},((2,0),false)),({((1,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c4911 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4911 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4911 : Sem (PHP 5 4) (OrbitCatalog reps) t4911 c4911 := by
  apply sem_subhit (M := {((0,2),true),((1,2),true),((1,3),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4912 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4912 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4912 : Sem (PHP 5 4) (OrbitCatalog reps) t4912 c4912 := by
  apply sem_subhit (M := {((0,2),true),((1,2),true),((1,3),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4913 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4913 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4913 : Sem (PHP 5 4) (OrbitCatalog reps) t4913 c4913 := by
  apply sem_subhit (M := {((0,2),true),((0,3),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4914 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4914 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4914 : Sem (PHP 5 4) (OrbitCatalog reps) t4914 c4914 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c4914 ((1,1),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c4915 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,3),true),((2,2),false),((2,3),true)}

def t4915 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4915 : Sem (PHP 5 4) (OrbitCatalog reps) t4915 c4915 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4632)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4735)
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n4711)

def c4916 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((1,3),true),((2,2),false),((2,3),true)}

def t4916 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4916 : Sem (PHP 5 4) (OrbitCatalog reps) t4916 c4916 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c4916 ((0,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c4917 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,1),false),((1,3),true),((2,2),false),((2,3),true)}

def t4917 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4917 : Sem (PHP 5 4) (OrbitCatalog reps) t4917 c4917 := by
  apply sem_subhit (M := {((0,3),true),((1,1),false),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34021, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4918 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),true),((2,0),true),((2,2),false),((2,3),true)}

def t4918 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4918 : Sem (PHP 5 4) (OrbitCatalog reps) t4918 c4918 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4918 ((2,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4919 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,3),true),((2,0),true),((2,2),false),((2,3),true)}

def t4919 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4919 : Sem (PHP 5 4) (OrbitCatalog reps) t4919 c4919 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34021, p4_3021, by decide +kernel⟩
  · decide +kernel

def c4920 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),false),((1,3),true),((2,0),true),((2,2),false),((2,3),true)}

def t4920 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4920 : Sem (PHP 5 4) (OrbitCatalog reps) t4920 c4920 := by
  apply sem_subhit (M := {((0,3),true),((1,0),false),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34021, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4921 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),false),((2,2),false),((2,3),true)}

def t4921 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4921 : Sem (PHP 5 4) (OrbitCatalog reps) t4921 c4921 := by
  apply sem_subhit (M := {((1,3),true),((2,0),false),((2,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03412, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4922 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),false),((2,1),true),((2,2),false),((2,3),true)}

def t4922 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4922 : Sem (PHP 5 4) (OrbitCatalog reps) t4922 c4922 := by
  apply sem_subhit (M := {((1,3),true),((2,0),false),((2,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03412, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4923 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),false),((2,3),true)}

def t4923 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4923 : Sem (PHP 5 4) (OrbitCatalog reps) t4923 c4923 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4634)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4736)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4729)

def c4924 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,1),false),((2,2),false),((2,3),true)}

def t4924 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4924 : Sem (PHP 5 4) (OrbitCatalog reps) t4924 c4924 := by
  apply sem_subhit (M := {((1,3),true),((2,1),false),((2,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03412, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4925 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,1),false),((2,2),false),((2,3),true)}

def t4925 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4925 : Sem (PHP 5 4) (OrbitCatalog reps) t4925 c4925 := by
  apply sem_subhit (M := {((0,3),true),((2,1),false),((2,2),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_13402, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4926 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),false),((2,3),false)}

def t4926 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4926 : Sem (PHP 5 4) (OrbitCatalog reps) t4926 c4926 := by
  apply sem_subhit (M := {((0,1),false),((1,2),false),((2,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4927 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),false),((2,3),false)}

def t4927 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4927 : Sem (PHP 5 4) (OrbitCatalog reps) t4927 c4927 := by
  apply sem_subhit (M := {((1,1),false),((1,2),false),((2,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4928 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),false),((2,3),false)}

def t4928 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4928 : Sem (PHP 5 4) (OrbitCatalog reps) t4928 c4928 := by
  apply sem_subhit (M := {((1,2),false),((2,0),false),((2,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_03412, p4_1032, by decide +kernel⟩
  · decide +kernel

def c4929 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),false),((1,3),true),((2,3),false)}

def t4929 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4929 : Sem (PHP 5 4) (OrbitCatalog reps) t4929 c4929 := by
  apply sem_subhit (M := {((1,1),false),((1,2),false),((2,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4930 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((1,2),false),((1,3),true),((2,3),false)}

def t4930 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4930 : Sem (PHP 5 4) (OrbitCatalog reps) t4930 c4930 := by
  apply sem_subhit (M := {((1,1),false),((1,2),false),((2,3),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4931 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),false),((2,3),false)}

def t4931 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4931 : Sem (PHP 5 4) (OrbitCatalog reps) t4931 c4931 := by
  apply sem_subhit (M := {((2,1),false),((2,2),false),((2,3),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_01342, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4932 : Clause (Fin 5 × Fin 4) := ∅

def t4932 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4932 : Sem (PHP 5 4) (OrbitCatalog reps) t4932 c4932 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4737)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4744)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4740)

def c4933 : Clause (Fin 5 × Fin 4) := {((2,2),true)}

def t4933 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4933 : Sem (PHP 5 4) (OrbitCatalog reps) t4933 c4933 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4738)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4749)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4746)

def c4934 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true)}

def t4934 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4934 : Sem (PHP 5 4) (OrbitCatalog reps) t4934 c4934 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4739)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4751)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4750)

def c4935 : Clause (Fin 5 × Fin 4) := {((2,2),true)}

def t4935 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4935 : Sem (PHP 5 4) (OrbitCatalog reps) t4935 c4935 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4740)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4772)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4763)

def c4936 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true)}

def t4936 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4936 : Sem (PHP 5 4) (OrbitCatalog reps) t4936 c4936 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4741)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4773)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4764)

def c4937 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true)}

def t4937 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4937 : Sem (PHP 5 4) (OrbitCatalog reps) t4937 c4937 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4742)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4774)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4765)

def c4938 : Clause (Fin 5 × Fin 4) := {((2,2),false)}

def t4938 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4938 : Sem (PHP 5 4) (OrbitCatalog reps) t4938 c4938 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4743)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4776)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4761)

def c4939 : Clause (Fin 5 × Fin 4) := {((2,2),false)}

def t4939 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4939 : Sem (PHP 5 4) (OrbitCatalog reps) t4939 c4939 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4744)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4778)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4772)

def c4940 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true)}

def t4940 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4940 : Sem (PHP 5 4) (OrbitCatalog reps) t4940 c4940 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4745)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4780)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4779)

def c4941 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true)}

def t4941 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4941 : Sem (PHP 5 4) (OrbitCatalog reps) t4941 c4941 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4746)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4789)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4785)

def c4942 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true)}

def t4942 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4942 : Sem (PHP 5 4) (OrbitCatalog reps) t4942 c4942 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4747)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4790)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4786)

def c4943 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true)}

def t4943 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4943 : Sem (PHP 5 4) (OrbitCatalog reps) t4943 c4943 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4748)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4791)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n4784)

def c4944 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true)}

def t4944 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4944 : Sem (PHP 5 4) (OrbitCatalog reps) t4944 c4944 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4749)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4792)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4789)

def c4945 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,3),true)}

def t4945 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4945 : Sem (PHP 5 4) (OrbitCatalog reps) t4945 c4945 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4945 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4946 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,3),true)}

def t4946 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4946 : Sem (PHP 5 4) (OrbitCatalog reps) t4946 c4946 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4750)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4794)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4793)

def c4947 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,3),true)}

def t4947 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4947 : Sem (PHP 5 4) (OrbitCatalog reps) t4947 c4947 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4751)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4795)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4794)

def c4948 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,3),true)}

def t4948 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4948 : Sem (PHP 5 4) (OrbitCatalog reps) t4948 c4948 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4752)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4814)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4801)

def c4949 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,3),true)}

def t4949 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4949 : Sem (PHP 5 4) (OrbitCatalog reps) t4949 c4949 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4753)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4815)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4802)

def c4950 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,3),true)}

def t4950 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4950 : Sem (PHP 5 4) (OrbitCatalog reps) t4950 c4950 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0312 (by decide +kernel) (by decide +kernel) n4781)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4816)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4803)

def c4951 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,3),true)}

def t4951 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4951 : Sem (PHP 5 4) (OrbitCatalog reps) t4951 c4951 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4796)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4817)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4804)

def c4952 : Clause (Fin 5 × Fin 4) := {((0,1),false),((2,0),true),((2,3),true)}

def t4952 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4952 : Sem (PHP 5 4) (OrbitCatalog reps) t4952 c4952 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4811)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4819)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4812)

def c4953 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((2,0),true),((2,3),true)}

def t4953 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4953 : Sem (PHP 5 4) (OrbitCatalog reps) t4953 c4953 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_1302 (by decide +kernel) (by decide +kernel) n4798)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4818)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4805)

def c4954 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,3),true)}

def t4954 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4954 : Sem (PHP 5 4) (OrbitCatalog reps) t4954 c4954 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4754)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4820)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4806)

def c4955 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,3),true)}

def t4955 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4955 : Sem (PHP 5 4) (OrbitCatalog reps) t4955 c4955 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4755)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4821)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4807)

def c4956 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,0),true),((2,3),true)}

def t4956 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4956 : Sem (PHP 5 4) (OrbitCatalog reps) t4956 c4956 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0312 (by decide +kernel) (by decide +kernel) n4782)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4822)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4808)

def c4957 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,3),true)}

def t4957 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4957 : Sem (PHP 5 4) (OrbitCatalog reps) t4957 c4957 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4797)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4823)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4809)

def c4958 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((2,0),true),((2,3),true)}

def t4958 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4958 : Sem (PHP 5 4) (OrbitCatalog reps) t4958 c4958 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4959 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((2,0),true),((2,3),true)}

def t4959 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4959 : Sem (PHP 5 4) (OrbitCatalog reps) t4959 c4959 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_1302 (by decide +kernel) (by decide +kernel) n4799)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4824)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4810)

def c4960 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),true),((2,3),true)}

def t4960 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4960 : Sem (PHP 5 4) (OrbitCatalog reps) t4960 c4960 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4960 ((2,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4961 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((2,0),true),((2,3),true)}

def t4961 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4961 : Sem (PHP 5 4) (OrbitCatalog reps) t4961 c4961 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4961 ((2,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4962 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),false),((2,0),true),((2,3),true)}

def t4962 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4962 : Sem (PHP 5 4) (OrbitCatalog reps) t4962 c4962 := by
  apply sem_subhit (M := {((0,1),false),((1,0),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34201, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4963 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((2,0),true),((2,3),true)}

def t4963 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4963 : Sem (PHP 5 4) (OrbitCatalog reps) t4963 c4963 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4963 ((2,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4964 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t4964 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4964 : Sem (PHP 5 4) (OrbitCatalog reps) t4964 c4964 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4756)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4826)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4825)

def c4965 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,3),true),((2,0),true),((2,3),true)}

def t4965 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4965 : Sem (PHP 5 4) (OrbitCatalog reps) t4965 c4965 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4965 ((2,0),true) [({((0,0),false),((1,0),false)},((1,0),false)),({((0,0),false),((4,0),false)},((4,0),false)),({((0,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4966 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t4966 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4966 : Sem (PHP 5 4) (OrbitCatalog reps) t4966 c4966 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4757)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4829)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4827)

def c4967 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t4967 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4967 : Sem (PHP 5 4) (OrbitCatalog reps) t4967 c4967 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4758)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4830)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4828)

def c4968 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t4968 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4968 : Sem (PHP 5 4) (OrbitCatalog reps) t4968 c4968 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c4968 ((1,0),true) [({((0,0),false),((1,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c4969 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,3),true)}

def t4969 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4969 : Sem (PHP 5 4) (OrbitCatalog reps) t4969 c4969 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4759)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4837)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4831)

def c4970 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),false),((2,3),true)}

def t4970 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4970 : Sem (PHP 5 4) (OrbitCatalog reps) t4970 c4970 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0312 (by decide +kernel) (by decide +kernel) n4783)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4838)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4832)

def c4971 : Clause (Fin 5 × Fin 4) := {((0,1),false),((2,0),false),((2,3),true)}

def t4971 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4971 : Sem (PHP 5 4) (OrbitCatalog reps) t4971 c4971 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4833)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4839)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4834)

def c4972 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((2,0),false),((2,3),true)}

def t4972 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4972 : Sem (PHP 5 4) (OrbitCatalog reps) t4972 c4972 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4835)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4840)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4836)

def c4973 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),false),((2,3),true)}

def t4973 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4973 : Sem (PHP 5 4) (OrbitCatalog reps) t4973 c4973 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4760)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4842)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4841)

def c4974 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true)}

def t4974 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4974 : Sem (PHP 5 4) (OrbitCatalog reps) t4974 c4974 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_3210 (by decide +kernel) (by decide +kernel) n4804)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4846)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4845)

def c4975 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,3),true),((2,1),true),((2,3),true)}

def t4975 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4975 : Sem (PHP 5 4) (OrbitCatalog reps) t4975 c4975 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4976 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),true),((2,1),true),((2,3),true)}

def t4976 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4976 : Sem (PHP 5 4) (OrbitCatalog reps) t4976 c4976 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2310 (by decide +kernel) (by decide +kernel) n4813)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4848)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4847)

def c4977 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((1,3),true),((2,1),true),((2,3),true)}

def t4977 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4977 : Sem (PHP 5 4) (OrbitCatalog reps) t4977 c4977 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c4977 ((0,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c4978 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),false),((1,3),true),((2,1),true),((2,3),true)}

def t4978 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4978 : Sem (PHP 5 4) (OrbitCatalog reps) t4978 c4978 := by
  apply sem_subhit (M := {((0,0),false),((1,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4979 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,3),true)}

def t4979 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4979 : Sem (PHP 5 4) (OrbitCatalog reps) t4979 c4979 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4849)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4855)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4852)

def c4980 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),true),((2,1),true),((2,3),true)}

def t4980 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4980 : Sem (PHP 5 4) (OrbitCatalog reps) t4980 c4980 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4850)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4856)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4854)

def c4981 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,1),true),((2,3),true)}

def t4981 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4981 : Sem (PHP 5 4) (OrbitCatalog reps) t4981 c4981 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4852)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4859)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4857)

def c4982 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,1),true),((2,3),true)}

def t4982 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4982 : Sem (PHP 5 4) (OrbitCatalog reps) t4982 c4982 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4853)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4860)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4858)

def c4983 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),true),((2,1),true),((2,3),true)}

def t4983 : List (Fin 5 × Fin 4) := [(1,0),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4983 : Sem (PHP 5 4) (OrbitCatalog reps) t4983 c4983 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c4983 ((2,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c4984 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)}

def t4984 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4984 : Sem (PHP 5 4) (OrbitCatalog reps) t4984 c4984 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_3021 (by decide +kernel) (by decide +kernel) n4854)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4862)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4861)

def c4985 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,3),true),((2,0),true),((2,1),true),((2,3),true)}

def t4985 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4985 : Sem (PHP 5 4) (OrbitCatalog reps) t4985 c4985 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4986 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)}

def t4986 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4986 : Sem (PHP 5 4) (OrbitCatalog reps) t4986 c4986 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0321 (by decide +kernel) (by decide +kernel) n4851)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4864)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4863)

def c4987 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)}

def t4987 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4987 : Sem (PHP 5 4) (OrbitCatalog reps) t4987 c4987 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4988 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)}

def t4988 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4988 : Sem (PHP 5 4) (OrbitCatalog reps) t4988 c4988 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4989 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,3),true)}

def t4989 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4989 : Sem (PHP 5 4) (OrbitCatalog reps) t4989 c4989 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4865)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4871)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4868)

def c4990 : Clause (Fin 5 × Fin 4) := {((0,2),true),((2,0),false),((2,1),true),((2,3),true)}

def t4990 : List (Fin 5 × Fin 4) := [(1,1),(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4990 : Sem (PHP 5 4) (OrbitCatalog reps) t4990 c4990 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4867)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4872)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4870)

def c4991 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),false),((2,1),true),((2,3),true)}

def t4991 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4991 : Sem (PHP 5 4) (OrbitCatalog reps) t4991 c4991 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0321 (by decide +kernel) (by decide +kernel) n4866)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4874)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4873)

def c4992 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,3),true),((2,0),false),((2,1),true),((2,3),true)}

def t4992 : List (Fin 5 × Fin 4) := [(0,1),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4992 : Sem (PHP 5 4) (OrbitCatalog reps) t4992 c4992 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4875)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4877)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4876)

def c4993 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),true),((2,1),false),((2,3),true)}

def t4993 : List (Fin 5 × Fin 4) := [(0,0),(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4993 : Sem (PHP 5 4) (OrbitCatalog reps) t4993 c4993 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4883)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4885)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4884)

def c4994 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true)}

def t4994 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4994 : Sem (PHP 5 4) (OrbitCatalog reps) t4994 c4994 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4761)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4887)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4878)

def c4995 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,3),true)}

def t4995 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4995 : Sem (PHP 5 4) (OrbitCatalog reps) t4995 c4995 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4762)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4888)
  · exact (sem_grid_rename reps p5_10234 p4_3021 (by decide +kernel) (by decide +kernel) n4879)

def c4996 : Clause (Fin 5 × Fin 4) := {((2,2),true),((2,3),true)}

def t4996 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4996 : Sem (PHP 5 4) (OrbitCatalog reps) t4996 c4996 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4763)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4904)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4889)

def c4997 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((2,3),true)}

def t4997 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4997 : Sem (PHP 5 4) (OrbitCatalog reps) t4997 c4997 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4764)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4905)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4890)

def c4998 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((2,3),true)}

def t4998 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4998 : Sem (PHP 5 4) (OrbitCatalog reps) t4998 c4998 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4765)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4906)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4891)

def c4999 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,2),true),((2,3),true)}

def t4999 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4999 : Sem (PHP 5 4) (OrbitCatalog reps) t4999 c4999 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4766)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4907)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4892)

def c5000 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true),((2,2),true),((2,3),true)}

def t5000 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5000 : Sem (PHP 5 4) (OrbitCatalog reps) t5000 c5000 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4767)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4908)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4893)

def c5001 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true)}

def t5001 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5001 : Sem (PHP 5 4) (OrbitCatalog reps) t5001 c5001 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4787)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4909)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n4896)

def c5002 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true)}

def t5002 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5002 : Sem (PHP 5 4) (OrbitCatalog reps) t5002 c5002 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4800)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4910)
  · exact (sem_grid_rename reps p5_10234 p4_3012 (by decide +kernel) (by decide +kernel) n4897)

def c5003 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true)}

def t5003 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5003 : Sem (PHP 5 4) (OrbitCatalog reps) t5003 c5003 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4768)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4911)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4894)

def c5004 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true)}

def t5004 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5004 : Sem (PHP 5 4) (OrbitCatalog reps) t5004 c5004 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3102 (by decide +kernel) (by decide +kernel) n4809)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4912)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4898)

def c5005 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true)}

def t5005 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5005 : Sem (PHP 5 4) (OrbitCatalog reps) t5005 c5005 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4769)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4913)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4895)

def c5006 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true)}

def t5006 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5006 : Sem (PHP 5 4) (OrbitCatalog reps) t5006 c5006 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_3201 (by decide +kernel) (by decide +kernel) n4857)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4914)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4899)

def c5007 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true)}

def t5007 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5007 : Sem (PHP 5 4) (OrbitCatalog reps) t5007 c5007 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34021, p4_1032, by decide +kernel⟩
  · decide +kernel

def c5008 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,2),false),((2,3),true)}

def t5008 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5008 : Sem (PHP 5 4) (OrbitCatalog reps) t5008 c5008 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4770)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4915)
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n4880)

def c5009 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,2),false),((2,3),true)}

def t5009 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5009 : Sem (PHP 5 4) (OrbitCatalog reps) t5009 c5009 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4788)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4916)
  · exact (sem_grid_rename reps p5_12034 p4_3021 (by decide +kernel) (by decide +kernel) n4882)

def c5010 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,3),true),((2,2),false),((2,3),true)}

def t5010 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5010 : Sem (PHP 5 4) (OrbitCatalog reps) t5010 c5010 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34120, p4_1023, by decide +kernel⟩
  · decide +kernel

def c5011 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,3),true),((2,2),false),((2,3),true)}

def t5011 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5011 : Sem (PHP 5 4) (OrbitCatalog reps) t5011 c5011 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34120, p4_1023, by decide +kernel⟩
  · decide +kernel

def c5012 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,2),false),((2,3),true)}

def t5012 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5012 : Sem (PHP 5 4) (OrbitCatalog reps) t5012 c5012 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4771)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4917)
  · exact (sem_grid_rename reps p5_02134 p4_3021 (by decide +kernel) (by decide +kernel) n4881)

def c5013 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,3),true),((1,3),true),((2,2),false),((2,3),true)}

def t5013 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5013 : Sem (PHP 5 4) (OrbitCatalog reps) t5013 c5013 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34120, p4_1023, by decide +kernel⟩
  · decide +kernel

def c5014 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,2),false),((2,3),true)}

def t5014 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5014 : Sem (PHP 5 4) (OrbitCatalog reps) t5014 c5014 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n4868)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4918)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4900)

def c5015 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,0),true),((2,2),false),((2,3),true)}

def t5015 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5015 : Sem (PHP 5 4) (OrbitCatalog reps) t5015 c5015 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n4870)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4919)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4901)

def c5016 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),true),((2,2),false),((2,3),true)}

def t5016 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5016 : Sem (PHP 5 4) (OrbitCatalog reps) t5016 c5016 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3201 (by decide +kernel) (by decide +kernel) n4869)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4920)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4902)

def c5017 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,3),true),((2,0),true),((2,2),false),((2,3),true)}

def t5017 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5017 : Sem (PHP 5 4) (OrbitCatalog reps) t5017 c5017 := by
  apply sem_subhit (M := {((0,0),true),((0,3),true),((1,3),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_1203, by decide +kernel⟩
  · decide +kernel

def c5018 : Clause (Fin 5 × Fin 4) := {((2,2),false),((2,3),true)}

def t5018 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5018 : Sem (PHP 5 4) (OrbitCatalog reps) t5018 c5018 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4772)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4923)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4904)

def c5019 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,2),false),((2,3),true)}

def t5019 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5019 : Sem (PHP 5 4) (OrbitCatalog reps) t5019 c5019 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4773)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4924)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4905)

def c5020 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,2),false),((2,3),true)}

def t5020 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5020 : Sem (PHP 5 4) (OrbitCatalog reps) t5020 c5020 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c5020 ((0,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c5021 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,2),false),((2,3),true)}

def t5021 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5021 : Sem (PHP 5 4) (OrbitCatalog reps) t5021 c5021 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4774)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4925)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4906)

def c5022 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true),((2,2),false),((2,3),true)}

def t5022 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5022 : Sem (PHP 5 4) (OrbitCatalog reps) t5022 c5022 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c5022 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c5023 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((1,3),true),((2,2),false),((2,3),true)}

def t5023 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n5023 : Sem (PHP 5 4) (OrbitCatalog reps) t5023 c5023 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c5023 ((1,2),true) [({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

#print axioms n5023

end RUPResearch.KernelCoverage

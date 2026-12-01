import KernelCoverageNode36

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c4640 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,3),true)}

def t4640 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4640 : Sem (PHP 5 4) (OrbitCatalog reps) t4640 c4640 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4393)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4519)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4430)

def c4641 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,2),true),((2,3),true)}

def t4641 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4641 : Sem (PHP 5 4) (OrbitCatalog reps) t4641 c4641 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4474)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4558)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4484)

def c4642 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((1,2),true),((2,3),true)}

def t4642 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4642 : Sem (PHP 5 4) (OrbitCatalog reps) t4642 c4642 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,2),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4643 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,3),true)}

def t4643 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4643 : Sem (PHP 5 4) (OrbitCatalog reps) t4643 c4643 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_3012 (by decide +kernel) (by decide +kernel) n4408)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4534)
  · exact (sem_grid_rename reps p5_12034 p4_3012 (by decide +kernel) (by decide +kernel) n4445)

def c4644 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,3),true)}

def t4644 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4644 : Sem (PHP 5 4) (OrbitCatalog reps) t4644 c4644 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4644 ((2,3),true) [({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4645 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,3),true)}

def t4645 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4645 : Sem (PHP 5 4) (OrbitCatalog reps) t4645 c4645 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4645 ((2,3),true) [({((0,1),false),((3,1),false)},((3,1),false)),({((0,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((1,1),false)},((1,1),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4646 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),false),((1,2),true),((2,3),true)}

def t4646 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4646 : Sem (PHP 5 4) (OrbitCatalog reps) t4646 c4646 := by
  apply sem_subhit (M := {((0,1),false),((1,0),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34201, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4647 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,3),true)}

def t4647 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4647 : Sem (PHP 5 4) (OrbitCatalog reps) t4647 c4647 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4647 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4648 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true)}

def t4648 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4648 : Sem (PHP 5 4) (OrbitCatalog reps) t4648 c4648 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4648 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4649 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true)}

def t4649 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4649 : Sem (PHP 5 4) (OrbitCatalog reps) t4649 c4649 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4649 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4650 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((1,2),true),((2,3),true)}

def t4650 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4650 : Sem (PHP 5 4) (OrbitCatalog reps) t4650 c4650 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4493)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4566)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4501)

def c4651 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((1,2),true),((2,3),true)}

def t4651 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4651 : Sem (PHP 5 4) (OrbitCatalog reps) t4651 c4651 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4494)
  · exact (sem_grid_rename reps p5_02134 p4_3012 (by decide +kernel) (by decide +kernel) n4567)
  · exact (sem_grid_rename reps p5_03124 p4_3012 (by decide +kernel) (by decide +kernel) n4502)

def c4652 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((1,2),true),((2,3),true)}

def t4652 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4652 : Sem (PHP 5 4) (OrbitCatalog reps) t4652 c4652 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4652 ((2,3),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4653 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,2),true),((1,1),false),((1,2),true),((2,3),true)}

def t4653 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4653 : Sem (PHP 5 4) (OrbitCatalog reps) t4653 c4653 := by
  apply sem_subhit (M := {((0,0),false),((1,1),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4654 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((1,2),true),((2,3),true)}

def t4654 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4654 : Sem (PHP 5 4) (OrbitCatalog reps) t4654 c4654 := by
  apply sem_subhit (M := {((1,0),false),((1,1),false),((2,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4655 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,1),false),((1,2),true),((2,3),true)}

def t4655 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4655 : Sem (PHP 5 4) (OrbitCatalog reps) t4655 c4655 := by
  apply sem_subhit (M := {((0,2),true),((1,0),false),((1,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23401, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4656 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,3),true)}

def t4656 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4656 : Sem (PHP 5 4) (OrbitCatalog reps) t4656 c4656 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4656 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4657 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((0,2),true),((1,3),true),((2,3),true)}

def t4657 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4657 : Sem (PHP 5 4) (OrbitCatalog reps) t4657 c4657 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4495)
  · exact (sem_grid_rename reps p5_20134 p4_3012 (by decide +kernel) (by decide +kernel) n4568)
  · exact (sem_grid_rename reps p5_30124 p4_3012 (by decide +kernel) (by decide +kernel) n4503)

def c4658 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),false),((0,2),true),((1,3),true),((2,3),true)}

def t4658 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4658 : Sem (PHP 5 4) (OrbitCatalog reps) t4658 c4658 := by
  apply sem_subhit (M := {((0,0),false),((0,1),false),((1,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4659 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true)}

def t4659 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4659 : Sem (PHP 5 4) (OrbitCatalog reps) t4659 c4659 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3012 (by decide +kernel) (by decide +kernel) n4418)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4544)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4455)

def c4660 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,3),true)}

def t4660 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4660 : Sem (PHP 5 4) (OrbitCatalog reps) t4660 c4660 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4661 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,3),true)}

def t4661 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4661 : Sem (PHP 5 4) (OrbitCatalog reps) t4661 c4661 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4662 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4662 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4662 : Sem (PHP 5 4) (OrbitCatalog reps) t4662 c4662 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4394)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4520)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4431)

def c4663 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4663 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4663 : Sem (PHP 5 4) (OrbitCatalog reps) t4663 c4663 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_3120 (by decide +kernel) (by decide +kernel) n4399)
  · exact (sem_grid_rename reps p5_10234 p4_3120 (by decide +kernel) (by decide +kernel) n4525)
  · exact (sem_grid_rename reps p5_10234 p4_3120 (by decide +kernel) (by decide +kernel) n4436)

def c4664 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4664 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4664 : Sem (PHP 5 4) (OrbitCatalog reps) t4664 c4664 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4664 ((2,0),true) [({((0,0),false),((1,0),false)},((1,0),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((0,0),false),((4,0),false)},((4,0),false)),({((0,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4665 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4665 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4665 : Sem (PHP 5 4) (OrbitCatalog reps) t4665 c4665 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20314 p4_3021 (by decide +kernel) (by decide +kernel) n4409)
  · exact (sem_grid_rename reps p5_10234 p4_3021 (by decide +kernel) (by decide +kernel) n4535)
  · exact (sem_grid_rename reps p5_10234 p4_3021 (by decide +kernel) (by decide +kernel) n4446)

def c4666 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4666 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4666 : Sem (PHP 5 4) (OrbitCatalog reps) t4666 c4666 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4666 ((2,0),true) [({((0,0),false),((1,0),false)},((1,0),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((0,0),false),((4,0),false)},((4,0),false)),({((0,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4667 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4667 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4667 : Sem (PHP 5 4) (OrbitCatalog reps) t4667 c4667 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4395)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4521)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4432)

def c4668 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4668 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4668 : Sem (PHP 5 4) (OrbitCatalog reps) t4668 c4668 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4668 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4669 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4669 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4669 : Sem (PHP 5 4) (OrbitCatalog reps) t4669 c4669 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4669 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4670 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4670 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4670 : Sem (PHP 5 4) (OrbitCatalog reps) t4670 c4670 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c4670 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c4671 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4671 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4671 : Sem (PHP 5 4) (OrbitCatalog reps) t4671 c4671 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

def c4672 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4672 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4672 : Sem (PHP 5 4) (OrbitCatalog reps) t4672 c4672 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4672 ((2,0),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((4,3),false)},((4,3),false)),({((0,3),false),((1,3),false)},((0,3),false)),({((1,3),false),((3,3),false)},((3,3),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,0),true)),({((0,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4673 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4673 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4673 : Sem (PHP 5 4) (OrbitCatalog reps) t4673 c4673 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4673 ((2,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4674 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,0),true),((2,3),true)}

def t4674 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4674 : Sem (PHP 5 4) (OrbitCatalog reps) t4674 c4674 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4674 ((1,2),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,2),true)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c4675 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true)}

def t4675 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4675 : Sem (PHP 5 4) (OrbitCatalog reps) t4675 c4675 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4676 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true)}

def t4676 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4676 : Sem (PHP 5 4) (OrbitCatalog reps) t4676 c4676 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4676 ((0,2),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,2),true)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4677 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true)}

def t4677 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4677 : Sem (PHP 5 4) (OrbitCatalog reps) t4677 c4677 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4678 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true)}

def t4678 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4678 : Sem (PHP 5 4) (OrbitCatalog reps) t4678 c4678 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c4678 ((0,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c4679 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true)}

def t4679 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4679 : Sem (PHP 5 4) (OrbitCatalog reps) t4679 c4679 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4679 ((1,2),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,2),true)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c4680 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true)}

def t4680 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4680 : Sem (PHP 5 4) (OrbitCatalog reps) t4680 c4680 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4681 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true)}

def t4681 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4681 : Sem (PHP 5 4) (OrbitCatalog reps) t4681 c4681 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4681 ((0,2),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((4,1),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,2),true)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4682 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true)}

def t4682 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4682 : Sem (PHP 5 4) (OrbitCatalog reps) t4682 c4682 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4683 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true)}

def t4683 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4683 : Sem (PHP 5 4) (OrbitCatalog reps) t4683 c4683 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c4683 ((0,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((1,1),false),((2,1),false)},((2,1),false)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c4684 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),false),((2,0),true),((2,3),true)}

def t4684 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4684 : Sem (PHP 5 4) (OrbitCatalog reps) t4684 c4684 := by
  apply sem_subhit (M := {((0,1),false),((1,2),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4685 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),false),((2,0),true),((2,3),true)}

def t4685 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4685 : Sem (PHP 5 4) (OrbitCatalog reps) t4685 c4685 := by
  apply sem_subhit (M := {((0,1),false),((1,2),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4686 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),false),((2,0),true),((2,3),true)}

def t4686 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4686 : Sem (PHP 5 4) (OrbitCatalog reps) t4686 c4686 := by
  apply sem_subhit (M := {((1,1),false),((1,2),false),((2,0),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4687 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((1,2),false),((2,0),true),((2,3),true)}

def t4687 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4687 : Sem (PHP 5 4) (OrbitCatalog reps) t4687 c4687 := by
  apply sem_subhit (M := {((1,1),false),((1,2),false),((2,0),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4688 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true)}

def t4688 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4688 : Sem (PHP 5 4) (OrbitCatalog reps) t4688 c4688 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4688 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4689 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),true),((1,3),true),((2,0),true),((2,3),true)}

def t4689 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4689 : Sem (PHP 5 4) (OrbitCatalog reps) t4689 c4689 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2103, by decide +kernel⟩
  · decide +kernel

def c4690 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t4690 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4690 : Sem (PHP 5 4) (OrbitCatalog reps) t4690 c4690 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4690 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4691 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t4691 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4691 : Sem (PHP 5 4) (OrbitCatalog reps) t4691 c4691 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4692 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t4692 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4692 : Sem (PHP 5 4) (OrbitCatalog reps) t4692 c4692 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4693 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,0),false),((2,3),true)}

def t4693 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4693 : Sem (PHP 5 4) (OrbitCatalog reps) t4693 c4693 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4475)
  · exact (sem_grid_rename reps p5_01234 p4_3120 (by decide +kernel) (by decide +kernel) n4559)
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n4485)

def c4694 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,0),false),((2,3),true)}

def t4694 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4694 : Sem (PHP 5 4) (OrbitCatalog reps) t4694 c4694 := by
  apply sem_subhit (M := {((0,2),true),((1,1),false),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4695 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),false),((2,0),false),((2,3),true)}

def t4695 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4695 : Sem (PHP 5 4) (OrbitCatalog reps) t4695 c4695 := by
  apply sem_subhit (M := {((0,1),false),((1,2),false),((2,0),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_34102, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4696 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,2),false),((2,0),false),((2,3),true)}

def t4696 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4696 : Sem (PHP 5 4) (OrbitCatalog reps) t4696 c4696 := by
  apply sem_subhit (M := {((0,1),false),((1,2),false),((2,0),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_34102, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4697 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),false),((2,0),false),((2,3),true)}

def t4697 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4697 : Sem (PHP 5 4) (OrbitCatalog reps) t4697 c4697 := by
  apply sem_subhit (M := {((1,1),false),((1,2),false),((2,0),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_3120, by decide +kernel⟩
  · decide +kernel

def c4698 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true)}

def t4698 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4698 : Sem (PHP 5 4) (OrbitCatalog reps) t4698 c4698 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4698 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4699 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),false),((1,0),true),((1,3),true),((2,1),true),((2,3),true)}

def t4699 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4699 : Sem (PHP 5 4) (OrbitCatalog reps) t4699 c4699 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4700 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,3),true)}

def t4700 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4700 : Sem (PHP 5 4) (OrbitCatalog reps) t4700 c4700 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c4700 ((1,2),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,2),true)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c4701 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),true),((2,1),true),((2,3),true)}

def t4701 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4701 : Sem (PHP 5 4) (OrbitCatalog reps) t4701 c4701 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,1),true),((2,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_03412, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4702 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),false),((2,0),true),((2,1),true),((2,3),true)}

def t4702 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4702 : Sem (PHP 5 4) (OrbitCatalog reps) t4702 c4702 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3210, by decide +kernel⟩
  · decide +kernel

def c4703 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),false),((2,0),true),((2,1),true),((2,3),true)}

def t4703 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4703 : Sem (PHP 5 4) (OrbitCatalog reps) t4703 c4703 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,2),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

def c4704 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),false),((2,0),true),((2,1),true),((2,3),true)}

def t4704 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4704 : Sem (PHP 5 4) (OrbitCatalog reps) t4704 c4704 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,1),true),((2,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_03412, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4705 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),false),((2,0),true),((2,1),true),((2,3),true)}

def t4705 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4705 : Sem (PHP 5 4) (OrbitCatalog reps) t4705 c4705 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3210, by decide +kernel⟩
  · decide +kernel

def c4706 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),false),((2,0),true),((2,1),true),((2,3),true)}

def t4706 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4706 : Sem (PHP 5 4) (OrbitCatalog reps) t4706 c4706 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((2,0),true),((2,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3201, by decide +kernel⟩
  · decide +kernel

def c4707 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,1),true),((2,3),true)}

def t4707 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4707 : Sem (PHP 5 4) (OrbitCatalog reps) t4707 c4707 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,1),true),((2,3),true)})
  · exact ⟨{((3,3),false),((4,0),true),((4,1),true),((4,2),true)}, by decide +kernel, p5_03412, p4_0132, by decide +kernel⟩
  · decide +kernel

def c4708 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),false),((2,1),true),((2,3),true)}

def t4708 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4708 : Sem (PHP 5 4) (OrbitCatalog reps) t4708 c4708 := by
  apply sem_redundant (l := ((2,0),false)) (by decide +kernel)
  exact php_redundant_trace c4708 ((2,0),false) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true))] (by decide +kernel) (by decide +kernel)

def c4709 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),false),((2,0),false),((2,1),true),((2,3),true)}

def t4709 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4709 : Sem (PHP 5 4) (OrbitCatalog reps) t4709 c4709 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c4710 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,0),false),((2,1),true),((2,3),true)}

def t4710 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4710 : Sem (PHP 5 4) (OrbitCatalog reps) t4710 c4710 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4710 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,0),false),((2,0),false)},((0,0),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4711 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),false),((2,0),false),((2,1),true),((2,3),true)}

def t4711 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4711 : Sem (PHP 5 4) (OrbitCatalog reps) t4711 c4711 := by
  apply sem_redundant (l := ((2,0),false)) (by decide +kernel)
  exact php_redundant_trace c4711 ((2,0),false) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true))] (by decide +kernel) (by decide +kernel)

def c4712 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),false),((2,0),false),((2,1),true),((2,3),true)}

def t4712 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4712 : Sem (PHP 5 4) (OrbitCatalog reps) t4712 c4712 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c4713 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),false),((2,0),false),((2,1),true),((2,3),true)}

def t4713 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4713 : Sem (PHP 5 4) (OrbitCatalog reps) t4713 c4713 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4713 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,0),false),((2,0),false)},((0,0),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4714 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),false),((1,3),true),((2,0),false),((2,1),true),((2,3),true)}

def t4714 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4714 : Sem (PHP 5 4) (OrbitCatalog reps) t4714 c4714 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34102, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4715 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,1),true),((1,3),true),((2,0),false),((2,1),true),((2,3),true)}

def t4715 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4715 : Sem (PHP 5 4) (OrbitCatalog reps) t4715 c4715 := by
  apply sem_subhit (M := {((0,2),false),((1,1),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c4716 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),false),((1,3),true),((2,1),false),((2,3),true)}

def t4716 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4716 : Sem (PHP 5 4) (OrbitCatalog reps) t4716 c4716 := by
  apply sem_subhit (M := {((0,2),false),((1,0),false),((2,1),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_34021, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4717 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),false),((2,1),false),((2,3),true)}

def t4717 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4717 : Sem (PHP 5 4) (OrbitCatalog reps) t4717 c4717 := by
  apply sem_subhit (M := {((1,2),false),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_03412, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4718 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,2),true),((2,3),true)}

def t4718 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4718 : Sem (PHP 5 4) (OrbitCatalog reps) t4718 c4718 := by
  apply sem_subhit (M := {((2,0),true),((2,1),true),((2,2),true),((2,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_20134, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4719 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((2,2),true),((2,3),true)}

def t4719 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4719 : Sem (PHP 5 4) (OrbitCatalog reps) t4719 c4719 := by
  apply sem_subhit (M := {((2,0),true),((2,1),true),((2,2),true),((2,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_20134, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4720 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true),((2,3),true)}

def t4720 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4720 : Sem (PHP 5 4) (OrbitCatalog reps) t4720 c4720 := by
  apply sem_subhit (M := {((2,0),true),((2,1),true),((2,2),true),((2,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_20134, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4721 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((2,3),true)}

def t4721 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4721 : Sem (PHP 5 4) (OrbitCatalog reps) t4721 c4721 := by
  apply sem_subhit (M := {((2,0),true),((2,1),true),((2,2),true),((2,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_20134, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4722 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((2,3),true)}

def t4722 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4722 : Sem (PHP 5 4) (OrbitCatalog reps) t4722 c4722 := by
  apply sem_subhit (M := {((2,0),true),((2,1),true),((2,2),true),((2,3),true)})
  · exact ⟨{((0,0),true),((0,1),true),((0,2),true),((0,3),true)}, by decide +kernel, p5_20134, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4723 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,2),true),((2,3),true)}

def t4723 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4723 : Sem (PHP 5 4) (OrbitCatalog reps) t4723 c4723 := by
  apply sem_redundant (l := ((2,0),false)) (by decide +kernel)
  exact php_redundant_trace c4723 ((2,0),false) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true))] (by decide +kernel) (by decide +kernel)

def c4724 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true),((2,2),true),((2,3),true)}

def t4724 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4724 : Sem (PHP 5 4) (OrbitCatalog reps) t4724 c4724 := by
  apply sem_redundant (l := ((2,0),false)) (by decide +kernel)
  exact php_redundant_trace c4724 ((2,0),false) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true))] (by decide +kernel) (by decide +kernel)

def c4725 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true),((2,2),true),((2,3),true)}

def t4725 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4725 : Sem (PHP 5 4) (OrbitCatalog reps) t4725 c4725 := by
  apply sem_redundant (l := ((2,0),false)) (by decide +kernel)
  exact php_redundant_trace c4725 ((2,0),false) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true))] (by decide +kernel) (by decide +kernel)

def c4726 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((2,3),true)}

def t4726 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4726 : Sem (PHP 5 4) (OrbitCatalog reps) t4726 c4726 := by
  apply sem_redundant (l := ((2,0),false)) (by decide +kernel)
  exact php_redundant_trace c4726 ((2,0),false) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true))] (by decide +kernel) (by decide +kernel)

def c4727 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((2,3),true)}

def t4727 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4727 : Sem (PHP 5 4) (OrbitCatalog reps) t4727 c4727 := by
  apply sem_redundant (l := ((2,0),false)) (by decide +kernel)
  exact php_redundant_trace c4727 ((2,0),false) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,0),true))] (by decide +kernel) (by decide +kernel)

def c4728 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,2),true),((1,3),true),((2,1),false),((2,2),true),((2,3),true)}

def t4728 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4728 : Sem (PHP 5 4) (OrbitCatalog reps) t4728 c4728 := by
  apply sem_redundant (l := ((1,0),false)) (by decide +kernel)
  exact php_redundant_trace c4728 ((1,0),false) [({((2,1),false),((4,1),false)},((4,1),false)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((2,1),false),((3,1),false)},((3,1),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true))] (by decide +kernel) (by decide +kernel)

def c4729 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((2,2),true),((2,3),true)}

def t4729 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4729 : Sem (PHP 5 4) (OrbitCatalog reps) t4729 c4729 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4506)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4570)
  · exact (sem_grid_rename reps p5_01324 p4_3012 (by decide +kernel) (by decide +kernel) n4507)

def c4730 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),false),((2,1),false),((2,2),true),((2,3),true)}

def t4730 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4730 : Sem (PHP 5 4) (OrbitCatalog reps) t4730 c4730 := by
  apply sem_subhit (M := {((1,2),true),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03412, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4731 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),false),((2,1),false),((2,2),true),((2,3),true)}

def t4731 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4731 : Sem (PHP 5 4) (OrbitCatalog reps) t4731 c4731 := by
  apply sem_subhit (M := {((0,2),true),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_13402, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4732 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),false),((2,1),false),((2,2),true),((2,3),true)}

def t4732 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4732 : Sem (PHP 5 4) (OrbitCatalog reps) t4732 c4732 := by
  apply sem_subhit (M := {((1,2),false),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_03412, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4733 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,0),false),((2,1),false),((2,2),true),((2,3),true)}

def t4733 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4733 : Sem (PHP 5 4) (OrbitCatalog reps) t4733 c4733 := by
  apply sem_subhit (M := {((0,2),true),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_13402, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4734 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true),((2,0),false),((2,1),false),((2,2),true),((2,3),true)}

def t4734 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4734 : Sem (PHP 5 4) (OrbitCatalog reps) t4734 c4734 := by
  apply sem_subhit (M := {((1,2),true),((2,0),false),((2,1),false)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03412, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4735 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),false),((1,3),true),((2,2),false),((2,3),true)}

def t4735 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4735 : Sem (PHP 5 4) (OrbitCatalog reps) t4735 c4735 := by
  apply sem_subhit (M := {((1,0),false),((1,1),false),((2,2),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4736 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((2,2),false),((2,3),true)}

def t4736 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4736 : Sem (PHP 5 4) (OrbitCatalog reps) t4736 c4736 := by
  apply sem_subhit (M := {((2,0),false),((2,1),false),((2,2),false)})
  · exact ⟨{((4,1),false),((4,2),false),((4,3),false)}, by decide +kernel, p5_01342, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4737 : Clause (Fin 5 × Fin 4) := ∅

def t4737 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4737 : Sem (PHP 5 4) (OrbitCatalog reps) t4737 c4737 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4571)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4575)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4572)

def c4738 : Clause (Fin 5 × Fin 4) := {((2,1),true)}

def t4738 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4738 : Sem (PHP 5 4) (OrbitCatalog reps) t4738 c4738 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4572)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4578)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4576)

def c4739 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true)}

def t4739 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4739 : Sem (PHP 5 4) (OrbitCatalog reps) t4739 c4739 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4573)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4579)
  · exact (sem_grid_rename reps p5_20134 p4_1023 (by decide +kernel) (by decide +kernel) n4577)

def c4740 : Clause (Fin 5 × Fin 4) := {((2,1),true)}

def t4740 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4740 : Sem (PHP 5 4) (OrbitCatalog reps) t4740 c4740 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4572)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4587)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4580)

def c4741 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true)}

def t4741 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4741 : Sem (PHP 5 4) (OrbitCatalog reps) t4741 c4741 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4573)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4588)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4581)

def c4742 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true)}

def t4742 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4742 : Sem (PHP 5 4) (OrbitCatalog reps) t4742 c4742 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4574)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4589)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4582)

def c4743 : Clause (Fin 5 × Fin 4) := {((2,1),false)}

def t4743 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4743 : Sem (PHP 5 4) (OrbitCatalog reps) t4743 c4743 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4575)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4590)
  · exact (sem_grid_rename reps p5_02134 p4_1023 (by decide +kernel) (by decide +kernel) n4578)

def c4744 : Clause (Fin 5 × Fin 4) := {((2,1),false)}

def t4744 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4744 : Sem (PHP 5 4) (OrbitCatalog reps) t4744 c4744 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4575)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4591)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4587)

def c4745 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true)}

def t4745 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4745 : Sem (PHP 5 4) (OrbitCatalog reps) t4745 c4745 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4576)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4593)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4592)

def c4746 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true)}

def t4746 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4746 : Sem (PHP 5 4) (OrbitCatalog reps) t4746 c4746 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4576)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4597)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4594)

def c4747 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true)}

def t4747 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4747 : Sem (PHP 5 4) (OrbitCatalog reps) t4747 c4747 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4577)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4598)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4595)

def c4748 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true)}

def t4748 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4748 : Sem (PHP 5 4) (OrbitCatalog reps) t4748 c4748 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4578)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4599)
  · exact (sem_grid_rename reps p5_10234 p4_1023 (by decide +kernel) (by decide +kernel) n4593)

def c4749 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true)}

def t4749 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4749 : Sem (PHP 5 4) (OrbitCatalog reps) t4749 c4749 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4578)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4600)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4597)

def c4750 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true)}

def t4750 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4750 : Sem (PHP 5 4) (OrbitCatalog reps) t4750 c4750 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_2103 (by decide +kernel) (by decide +kernel) n4577)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4602)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4601)

def c4751 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true)}

def t4751 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4751 : Sem (PHP 5 4) (OrbitCatalog reps) t4751 c4751 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4579)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4603)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4602)

def c4752 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,2),true)}

def t4752 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4752 : Sem (PHP 5 4) (OrbitCatalog reps) t4752 c4752 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4580)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4608)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n4594)

def c4753 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,2),true)}

def t4753 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4753 : Sem (PHP 5 4) (OrbitCatalog reps) t4753 c4753 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4581)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4609)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n4595)

def c4754 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,2),true)}

def t4754 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4754 : Sem (PHP 5 4) (OrbitCatalog reps) t4754 c4754 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4581)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4610)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4604)

def c4755 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,2),true)}

def t4755 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4755 : Sem (PHP 5 4) (OrbitCatalog reps) t4755 c4755 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4582)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4611)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4605)

def c4756 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,2),true)}

def t4756 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4756 : Sem (PHP 5 4) (OrbitCatalog reps) t4756 c4756 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4583)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4612)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n4606)

def c4757 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,2),true)}

def t4757 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4757 : Sem (PHP 5 4) (OrbitCatalog reps) t4757 c4757 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4584)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4613)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n4596)

def c4758 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,2),true)}

def t4758 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4758 : Sem (PHP 5 4) (OrbitCatalog reps) t4758 c4758 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4585)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4614)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n4607)

def c4759 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,2),true)}

def t4759 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4759 : Sem (PHP 5 4) (OrbitCatalog reps) t4759 c4759 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4587)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4615)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n4597)

def c4760 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),false),((2,2),true)}

def t4760 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4760 : Sem (PHP 5 4) (OrbitCatalog reps) t4760 c4760 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4588)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4616)
  · exact (sem_grid_rename reps p5_20134 p4_0213 (by decide +kernel) (by decide +kernel) n4598)

def c4761 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),true)}

def t4761 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4761 : Sem (PHP 5 4) (OrbitCatalog reps) t4761 c4761 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4578)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4615)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4608)

def c4762 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,2),true)}

def t4762 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4762 : Sem (PHP 5 4) (OrbitCatalog reps) t4762 c4762 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4579)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4616)
  · exact (sem_grid_rename reps p5_10234 p4_2103 (by decide +kernel) (by decide +kernel) n4609)

def c4763 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true)}

def t4763 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4763 : Sem (PHP 5 4) (OrbitCatalog reps) t4763 c4763 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4580)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4625)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4618)

def c4764 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true)}

def t4764 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4764 : Sem (PHP 5 4) (OrbitCatalog reps) t4764 c4764 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4581)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4626)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4619)

def c4765 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true)}

def t4765 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4765 : Sem (PHP 5 4) (OrbitCatalog reps) t4765 c4765 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4582)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4627)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4620)

def c4766 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true)}

def t4766 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4766 : Sem (PHP 5 4) (OrbitCatalog reps) t4766 c4766 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4583)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4628)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4621)

def c4767 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true)}

def t4767 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4767 : Sem (PHP 5 4) (OrbitCatalog reps) t4767 c4767 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4584)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4629)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4622)

#print axioms n4767

end RUPResearch.KernelCoverage

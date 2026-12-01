import KernelCoverageNode21

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c2720 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2720 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2720 : Sem (PHP 5 4) (OrbitCatalog reps) t2720 c2720 := by
  apply sem_subhit (M := {((2,0),true),((2,3),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2721 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2721 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2721 : Sem (PHP 5 4) (OrbitCatalog reps) t2721 c2721 := by
  apply sem_subhit (M := {((2,0),true),((2,3),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2722 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2722 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2722 : Sem (PHP 5 4) (OrbitCatalog reps) t2722 c2722 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2723 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2723 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2723 : Sem (PHP 5 4) (OrbitCatalog reps) t2723 c2723 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2724 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2724 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2724 : Sem (PHP 5 4) (OrbitCatalog reps) t2724 c2724 := by
  apply sem_subhit (M := {((2,0),true),((2,3),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2725 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2725 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2725 : Sem (PHP 5 4) (OrbitCatalog reps) t2725 c2725 := by
  apply sem_subhit (M := {((2,0),true),((2,3),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2726 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2726 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2726 : Sem (PHP 5 4) (OrbitCatalog reps) t2726 c2726 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,1),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_3201, by decide +kernel⟩
  · decide +kernel

def c2727 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2727 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2727 : Sem (PHP 5 4) (OrbitCatalog reps) t2727 c2727 := by
  apply sem_subhit (M := {((2,0),true),((2,3),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01324, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2728 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2728 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2728 : Sem (PHP 5 4) (OrbitCatalog reps) t2728 c2728 := by
  apply sem_subhit (M := {((1,3),true),((2,0),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2729 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2729 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2729 : Sem (PHP 5 4) (OrbitCatalog reps) t2729 c2729 := by
  apply sem_subhit (M := {((1,3),true),((2,0),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2730 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2730 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2730 : Sem (PHP 5 4) (OrbitCatalog reps) t2730 c2730 := by
  apply sem_subhit (M := {((1,3),true),((2,0),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2731 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2731 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2731 : Sem (PHP 5 4) (OrbitCatalog reps) t2731 c2731 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2732 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2732 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2732 : Sem (PHP 5 4) (OrbitCatalog reps) t2732 c2732 := by
  apply sem_subhit (M := {((1,3),true),((2,0),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03124, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2733 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,0),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2733 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2733 : Sem (PHP 5 4) (OrbitCatalog reps) t2733 c2733 := by
  apply sem_subhit (M := {((0,3),true),((2,0),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13024, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2734 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2734 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2734 : Sem (PHP 5 4) (OrbitCatalog reps) t2734 c2734 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2735 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2735 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2735 : Sem (PHP 5 4) (OrbitCatalog reps) t2735 c2735 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2736 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2736 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2736 : Sem (PHP 5 4) (OrbitCatalog reps) t2736 c2736 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2737 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2737 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2737 : Sem (PHP 5 4) (OrbitCatalog reps) t2737 c2737 := by
  apply sem_subhit (M := {((0,3),true),((1,0),true),((1,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2738 : Clause (Fin 5 × Fin 4) := {((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2738 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2738 : Sem (PHP 5 4) (OrbitCatalog reps) t2738 c2738 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2738 ((2,2),true) [({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2739 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2739 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2739 : Sem (PHP 5 4) (OrbitCatalog reps) t2739 c2739 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2739 ((2,2),true) [({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2740 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2740 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2740 : Sem (PHP 5 4) (OrbitCatalog reps) t2740 c2740 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2740 ((2,2),true) [({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2741 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2741 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2741 : Sem (PHP 5 4) (OrbitCatalog reps) t2741 c2741 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2741 ((2,2),true) [({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2742 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2742 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2742 : Sem (PHP 5 4) (OrbitCatalog reps) t2742 c2742 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_3210, by decide +kernel⟩
  · decide +kernel

def c2743 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2743 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2743 : Sem (PHP 5 4) (OrbitCatalog reps) t2743 c2743 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2743 ((2,2),true) [({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2744 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2744 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2744 : Sem (PHP 5 4) (OrbitCatalog reps) t2744 c2744 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2744 ((2,2),true) [({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2745 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2745 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2745 : Sem (PHP 5 4) (OrbitCatalog reps) t2745 c2745 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c2745 ((0,2),true) [({((1,2),false),((4,2),false)},((1,2),false)),({((0,2),false),((4,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c2746 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2746 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2746 : Sem (PHP 5 4) (OrbitCatalog reps) t2746 c2746 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2746 ((2,2),true) [({((2,2),false),((4,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2747 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2747 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2747 : Sem (PHP 5 4) (OrbitCatalog reps) t2747 c2747 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2748 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2748 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2748 : Sem (PHP 5 4) (OrbitCatalog reps) t2748 c2748 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2749 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2749 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2749 : Sem (PHP 5 4) (OrbitCatalog reps) t2749 c2749 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2750 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2750 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2750 : Sem (PHP 5 4) (OrbitCatalog reps) t2750 c2750 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2751 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2751 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2751 : Sem (PHP 5 4) (OrbitCatalog reps) t2751 c2751 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2752 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2752 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2752 : Sem (PHP 5 4) (OrbitCatalog reps) t2752 c2752 := by
  apply sem_subhit (M := {((1,0),true),((1,3),true),((2,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03214, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2753 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2753 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2753 : Sem (PHP 5 4) (OrbitCatalog reps) t2753 c2753 := by
  apply sem_subhit (M := {((0,3),true),((1,0),true),((1,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23014, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2754 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,0),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2754 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2754 : Sem (PHP 5 4) (OrbitCatalog reps) t2754 c2754 := by
  apply sem_subhit (M := {((0,0),true),((0,3),true),((1,0),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2755 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,1),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2755 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2755 : Sem (PHP 5 4) (OrbitCatalog reps) t2755 c2755 := by
  apply sem_subhit (M := {((0,0),true),((0,3),true),((1,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2756 : Clause (Fin 5 × Fin 4) := {((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2756 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2756 : Sem (PHP 5 4) (OrbitCatalog reps) t2756 c2756 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c2756 ((1,2),true) [({((1,2),false),((4,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c2757 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2757 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2757 : Sem (PHP 5 4) (OrbitCatalog reps) t2757 c2757 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c2757 ((1,2),true) [({((1,2),false),((4,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c2758 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2758 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2758 : Sem (PHP 5 4) (OrbitCatalog reps) t2758 c2758 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c2758 ((1,2),true) [({((1,2),false),((4,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c2759 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2759 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2759 : Sem (PHP 5 4) (OrbitCatalog reps) t2759 c2759 := by
  apply sem_subhit (M := {((0,0),true),((0,3),true),((1,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23104, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2760 : Clause (Fin 5 × Fin 4) := {((0,2),true),((0,3),true),((1,2),true),((1,3),true),((2,2),true),((2,3),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2760 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2760 : Sem (PHP 5 4) (OrbitCatalog reps) t2760 c2760 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c2760 ((0,2),true) [({((0,2),false),((4,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c2761 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2761 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2761 : Sem (PHP 5 4) (OrbitCatalog reps) t2761 c2761 := by
  apply sem_redundant (l := ((3,2),true)) (by decide +kernel)
  exact php_redundant_trace c2761 ((3,2),true) [({((3,2),false),((4,2),false)},((3,2),false))] (by decide +kernel) (by decide +kernel)

def c2762 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,0),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2762 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2762 : Sem (PHP 5 4) (OrbitCatalog reps) t2762 c2762 := by
  apply sem_subhit (M := {((2,3),true),((3,0),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2763 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,0),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2763 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2763 : Sem (PHP 5 4) (OrbitCatalog reps) t2763 c2763 := by
  apply sem_subhit (M := {((2,3),true),((3,0),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2764 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,3),true),((3,0),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2764 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2764 : Sem (PHP 5 4) (OrbitCatalog reps) t2764 c2764 := by
  apply sem_subhit (M := {((0,0),true),((3,0),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2765 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,0),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2765 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2765 : Sem (PHP 5 4) (OrbitCatalog reps) t2765 c2765 := by
  apply sem_subhit (M := {((1,3),true),((3,0),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2766 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,3),true),((3,0),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2766 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2766 : Sem (PHP 5 4) (OrbitCatalog reps) t2766 c2766 := by
  apply sem_subhit (M := {((1,3),true),((3,0),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2767 : Clause (Fin 5 × Fin 4) := {((0,3),true),((1,3),true),((2,3),true),((3,0),true),((3,2),true),((3,3),true),((4,2),false),((4,3),true)}

def t2767 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2767 : Sem (PHP 5 4) (OrbitCatalog reps) t2767 c2767 := by
  apply sem_subhit (M := {((0,3),true),((3,0),true),((3,3),true),((4,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_1203, by decide +kernel⟩
  · decide +kernel

def c2768 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,3),false)}

def t2768 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2768 : Sem (PHP 5 4) (OrbitCatalog reps) t2768 c2768 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1149)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2175)
  · exact (sem_grid_rename reps p5_01423 p4_3012 (by decide +kernel) (by decide +kernel) n1715)

def c2769 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),false),((4,3),false)}

def t2769 : List (Fin 5 × Fin 4) := [(2,0),(2,1)]

theorem n2769 : Sem (PHP 5 4) (OrbitCatalog reps) t2769 c2769 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2769 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((3,3),false),((4,3),false)},((3,3),false)),({((0,3),false),((4,3),false)},((0,3),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2770 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,3),false)}

def t2770 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2770 : Sem (PHP 5 4) (OrbitCatalog reps) t2770 c2770 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1150)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2176)
  · exact (sem_grid_rename reps p5_01243 p4_3012 (by decide +kernel) (by decide +kernel) n1943)

def c2771 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),false),((4,3),false)}

def t2771 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2771 : Sem (PHP 5 4) (OrbitCatalog reps) t2771 c2771 := by
  apply sem_redundant (l := ((2,2),true)) (by decide +kernel)
  exact php_redundant_trace c2771 ((2,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false)),({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((0,2),false),((3,2),false)},((0,2),false)),({((3,3),false),((4,3),false)},((3,3),false)),({((0,3),false),((4,3),false)},((0,3),false)),({((2,2),false),((3,2),false)},((2,2),false))] (by decide +kernel) (by decide +kernel)

def c2772 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,2),false),((4,3),false)}

def t2772 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2772 : Sem (PHP 5 4) (OrbitCatalog reps) t2772 c2772 := by
  apply sem_subhit (M := {((1,0),true),((3,2),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2773 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,2),false),((4,3),false)}

def t2773 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2773 : Sem (PHP 5 4) (OrbitCatalog reps) t2773 c2773 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2774 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),false),((4,3),false)}

def t2774 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2774 : Sem (PHP 5 4) (OrbitCatalog reps) t2774 c2774 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c2774 ((1,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c2775 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,2),false),((4,3),false)}

def t2775 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2775 : Sem (PHP 5 4) (OrbitCatalog reps) t2775 c2775 := by
  apply sem_subhit (M := {((0,0),true),((3,2),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_1230, by decide +kernel⟩
  · decide +kernel

def c2776 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),false),((4,3),false)}

def t2776 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2776 : Sem (PHP 5 4) (OrbitCatalog reps) t2776 c2776 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c2776 ((0,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c2777 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,2),false),((4,3),false)}

def t2777 : List (Fin 5 × Fin 4) := [(3,0),(3,1)]

theorem n2777 : Sem (PHP 5 4) (OrbitCatalog reps) t2777 c2777 := by
  apply sem_subhit (M := {((2,2),false),((3,2),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2778 : Clause (Fin 5 × Fin 4) := {((3,0),false),((4,0),true),((4,3),false)}

def t2778 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2778 : Sem (PHP 5 4) (OrbitCatalog reps) t2778 c2778 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c2778 ((4,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,3),false),((4,3),false)},((0,3),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c2779 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),false),((4,0),true),((4,3),false)}

def t2779 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2779 : Sem (PHP 5 4) (OrbitCatalog reps) t2779 c2779 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c2779 ((2,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false)),({((2,0),false),((3,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c2780 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),false),((4,0),true),((4,3),false)}

def t2780 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2780 : Sem (PHP 5 4) (OrbitCatalog reps) t2780 c2780 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c2780 ((1,0),true) [({((1,0),false),((3,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c2781 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),false),((4,0),true),((4,3),false)}

def t2781 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2781 : Sem (PHP 5 4) (OrbitCatalog reps) t2781 c2781 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c2781 ((0,0),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false)),({((0,3),false),((4,3),false)},((0,3),false)),({((0,0),false),((3,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c2782 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),false),((4,0),true),((4,3),false)}

def t2782 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2782 : Sem (PHP 5 4) (OrbitCatalog reps) t2782 c2782 := by
  apply sem_subhit (M := {((2,1),true),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_2031, by decide +kernel⟩
  · decide +kernel

def c2783 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),false),((4,0),true),((4,3),false)}

def t2783 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2783 : Sem (PHP 5 4) (OrbitCatalog reps) t2783 c2783 := by
  apply sem_subhit (M := {((2,1),true),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_2031, by decide +kernel⟩
  · decide +kernel

def c2784 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),false),((4,0),true),((4,3),false)}

def t2784 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2784 : Sem (PHP 5 4) (OrbitCatalog reps) t2784 c2784 := by
  apply sem_subhit (M := {((2,1),true),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_2031, by decide +kernel⟩
  · decide +kernel

def c2785 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),false),((4,0),true),((4,3),false)}

def t2785 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2785 : Sem (PHP 5 4) (OrbitCatalog reps) t2785 c2785 := by
  apply sem_subhit (M := {((1,1),true),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_2031, by decide +kernel⟩
  · decide +kernel

def c2786 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,0),false),((4,0),true),((4,3),false)}

def t2786 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2786 : Sem (PHP 5 4) (OrbitCatalog reps) t2786 c2786 := by
  apply sem_subhit (M := {((1,1),true),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_2031, by decide +kernel⟩
  · decide +kernel

def c2787 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),false),((4,0),true),((4,3),false)}

def t2787 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2787 : Sem (PHP 5 4) (OrbitCatalog reps) t2787 c2787 := by
  apply sem_subhit (M := {((0,1),true),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_2031, by decide +kernel⟩
  · decide +kernel

def c2788 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),false),((4,0),true),((4,3),false)}

def t2788 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2788 : Sem (PHP 5 4) (OrbitCatalog reps) t2788 c2788 := by
  apply sem_subhit (M := {((2,1),false),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_01423, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2789 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((3,0),false),((4,0),true),((4,3),false)}

def t2789 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2789 : Sem (PHP 5 4) (OrbitCatalog reps) t2789 c2789 := by
  apply sem_subhit (M := {((2,1),false),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_01423, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2790 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,0),false),((4,0),true),((4,3),false)}

def t2790 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2790 : Sem (PHP 5 4) (OrbitCatalog reps) t2790 c2790 := by
  apply sem_subhit (M := {((1,1),true),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_2031, by decide +kernel⟩
  · decide +kernel

def c2791 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,0),false),((4,0),true),((4,3),false)}

def t2791 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2791 : Sem (PHP 5 4) (OrbitCatalog reps) t2791 c2791 := by
  apply sem_subhit (M := {((1,1),true),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_2031, by decide +kernel⟩
  · decide +kernel

def c2792 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,0),false),((4,0),true),((4,3),false)}

def t2792 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2792 : Sem (PHP 5 4) (OrbitCatalog reps) t2792 c2792 := by
  apply sem_subhit (M := {((0,1),true),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_2031, by decide +kernel⟩
  · decide +kernel

def c2793 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((3,0),false),((4,0),true),((4,3),false)}

def t2793 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2793 : Sem (PHP 5 4) (OrbitCatalog reps) t2793 c2793 := by
  apply sem_subhit (M := {((2,1),false),((3,0),false),((4,3),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_01423, p4_2013, by decide +kernel⟩
  · decide +kernel

def c2794 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,3),false)}

def t2794 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2794 : Sem (PHP 5 4) (OrbitCatalog reps) t2794 c2794 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n1151)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n2177)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n1716)

def c2795 : Clause (Fin 5 × Fin 4) := {((3,0),true),((4,0),false),((4,3),false)}

def t2795 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2795 : Sem (PHP 5 4) (OrbitCatalog reps) t2795 c2795 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c2795 ((3,0),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((0,3),false),((4,3),false)},((0,3),false)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c2796 : Clause (Fin 5 × Fin 4) := {((3,0),false),((4,0),false),((4,3),false)}

def t2796 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2796 : Sem (PHP 5 4) (OrbitCatalog reps) t2796 c2796 := by
  apply sem_subhit (M := {((3,0),false),((4,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2797 : Clause (Fin 5 × Fin 4) := {((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2797 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2797 : Sem (PHP 5 4) (OrbitCatalog reps) t2797 c2797 := by
  apply sem_redundant (l := ((4,1),true)) (by decide +kernel)
  exact php_redundant_trace c2797 ((4,1),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,1),false),((3,1),false)},((1,1),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((0,3),false),((4,3),false)},((0,3),false)),({((3,1),false),((4,1),false)},((4,1),false))] (by decide +kernel) (by decide +kernel)

def c2798 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2798 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2798 : Sem (PHP 5 4) (OrbitCatalog reps) t2798 c2798 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c2798 ((2,1),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,1),false),((3,1),false)},((1,1),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((0,3),false),((4,3),false)},((0,3),false)),({((2,1),false),((3,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c2799 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2799 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2799 : Sem (PHP 5 4) (OrbitCatalog reps) t2799 c2799 := by
  apply sem_subhit (M := {((1,0),true),((3,1),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2800 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2800 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2800 : Sem (PHP 5 4) (OrbitCatalog reps) t2800 c2800 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c2800 ((1,1),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,1),false),((3,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c2801 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2801 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2801 : Sem (PHP 5 4) (OrbitCatalog reps) t2801 c2801 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2802 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2802 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2802 : Sem (PHP 5 4) (OrbitCatalog reps) t2802 c2802 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c2802 ((0,1),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false)),({((0,1),false),((3,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c2803 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2803 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2803 : Sem (PHP 5 4) (OrbitCatalog reps) t2803 c2803 := by
  apply sem_subhit (M := {((2,0),true),((3,1),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2804 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2804 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2804 : Sem (PHP 5 4) (OrbitCatalog reps) t2804 c2804 := by
  apply sem_subhit (M := {((2,2),true),((3,1),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2805 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2805 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2805 : Sem (PHP 5 4) (OrbitCatalog reps) t2805 c2805 := by
  apply sem_subhit (M := {((2,2),true),((3,1),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2806 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2806 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2806 : Sem (PHP 5 4) (OrbitCatalog reps) t2806 c2806 := by
  apply sem_subhit (M := {((0,0),true),((3,1),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_2130, by decide +kernel⟩
  · decide +kernel

def c2807 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2807 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2807 : Sem (PHP 5 4) (OrbitCatalog reps) t2807 c2807 := by
  apply sem_subhit (M := {((2,2),true),((3,1),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01243, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2808 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2808 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2808 : Sem (PHP 5 4) (OrbitCatalog reps) t2808 c2808 := by
  apply sem_subhit (M := {((1,2),true),((3,1),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2809 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2809 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2809 : Sem (PHP 5 4) (OrbitCatalog reps) t2809 c2809 := by
  apply sem_subhit (M := {((1,2),true),((3,1),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02143, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2810 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,1),false),((4,0),true),((4,1),true),((4,3),false)}

def t2810 : List (Fin 5 × Fin 4) := [(3,0),(3,2)]

theorem n2810 : Sem (PHP 5 4) (OrbitCatalog reps) t2810 c2810 := by
  apply sem_subhit (M := {((0,2),true),((3,1),false),((4,3),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12043, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2811 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),true),((4,3),false)}

def t2811 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2811 : Sem (PHP 5 4) (OrbitCatalog reps) t2811 c2811 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0321 (by decide +kernel) (by decide +kernel) n1942)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n2178)
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n2168)

def c2812 : Clause (Fin 5 × Fin 4) := {((3,0),true),((4,0),false),((4,1),true),((4,3),false)}

def t2812 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2812 : Sem (PHP 5 4) (OrbitCatalog reps) t2812 c2812 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c2812 ((3,0),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((0,3),false),((4,3),false)},((0,3),false)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c2813 : Clause (Fin 5 × Fin 4) := {((3,0),false),((4,0),false),((4,1),true),((4,3),false)}

def t2813 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2813 : Sem (PHP 5 4) (OrbitCatalog reps) t2813 c2813 := by
  apply sem_subhit (M := {((3,0),false),((4,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2814 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),true),((4,2),true),((4,3),false)}

def t2814 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2814 : Sem (PHP 5 4) (OrbitCatalog reps) t2814 c2814 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0321 (by decide +kernel) (by decide +kernel) n2057)
  · exact (sem_grid_rename reps p5_01243 p4_1302 (by decide +kernel) (by decide +kernel) n2179)
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n2169)

def c2815 : Clause (Fin 5 × Fin 4) := {((3,0),true),((4,0),false),((4,1),true),((4,2),true),((4,3),false)}

def t2815 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2815 : Sem (PHP 5 4) (OrbitCatalog reps) t2815 c2815 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c2815 ((3,0),true) [({((2,3),false),((4,3),false)},((2,3),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((1,3),false),((4,3),false)},((1,3),false)),({((3,3),false),((4,3),false)},((3,3),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((0,3),false),((4,3),false)},((0,3),false)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c2816 : Clause (Fin 5 × Fin 4) := {((3,0),false),((4,0),false),((4,1),true),((4,2),true),((4,3),false)}

def t2816 : List (Fin 5 × Fin 4) := [(3,1),(3,2)]

theorem n2816 : Sem (PHP 5 4) (OrbitCatalog reps) t2816 c2816 := by
  apply sem_subhit (M := {((3,0),false),((4,0),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_34012, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2817 : Clause (Fin 5 × Fin 4) := {((4,2),false),((4,3),false)}

def t2817 : List (Fin 5 × Fin 4) := [(4,0),(4,1)]

theorem n2817 : Sem (PHP 5 4) (OrbitCatalog reps) t2817 c2817 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1152)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n2180)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2170)

def c2818 : Clause (Fin 5 × Fin 4) := ∅

def t2818 : List (Fin 5 × Fin 4) := [(4,0),(4,1),(4,2)]

theorem n2818 : Sem (PHP 5 4) (OrbitCatalog reps) t2818 c2818 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2181)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2192)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2186)

def c2819 : Clause (Fin 5 × Fin 4) := {((4,3),true)}

def t2819 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2819 : Sem (PHP 5 4) (OrbitCatalog reps) t2819 c2819 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2182)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2209)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2199)

def c2820 : Clause (Fin 5 × Fin 4) := {((2,0),true),((4,3),true)}

def t2820 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2820 : Sem (PHP 5 4) (OrbitCatalog reps) t2820 c2820 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_2013 (by decide +kernel) (by decide +kernel) n2193)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2210)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2200)

def c2821 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((4,3),true)}

def t2821 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2821 : Sem (PHP 5 4) (OrbitCatalog reps) t2821 c2821 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_2013 (by decide +kernel) (by decide +kernel) n2194)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n2211)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n2201)

def c2822 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((4,3),true)}

def t2822 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2822 : Sem (PHP 5 4) (OrbitCatalog reps) t2822 c2822 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_2013 (by decide +kernel) (by decide +kernel) n2195)
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n2212)
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n2202)

def c2823 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,3),true)}

def t2823 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2823 : Sem (PHP 5 4) (OrbitCatalog reps) t2823 c2823 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2183)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2220)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2214)

def c2824 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,3),true),((4,3),true)}

def t2824 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2824 : Sem (PHP 5 4) (OrbitCatalog reps) t2824 c2824 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_3012 (by decide +kernel) (by decide +kernel) n2196)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2221)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2215)

def c2825 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((3,3),true),((4,3),true)}

def t2825 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2825 : Sem (PHP 5 4) (OrbitCatalog reps) t2825 c2825 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_2013 (by decide +kernel) (by decide +kernel) n2213)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2223)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2217)

def c2826 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,3),true),((4,3),true)}

def t2826 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2826 : Sem (PHP 5 4) (OrbitCatalog reps) t2826 c2826 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n2197)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n2222)
  · exact (sem_grid_rename reps p5_10234 p4_2013 (by decide +kernel) (by decide +kernel) n2216)

def c2827 : Clause (Fin 5 × Fin 4) := {((2,3),true),((3,3),true),((4,3),true)}

def t2827 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2827 : Sem (PHP 5 4) (OrbitCatalog reps) t2827 c2827 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2184)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2227)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2224)

def c2828 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,3),true),((3,3),true),((4,3),true)}

def t2828 : List (Fin 5 × Fin 4) := [(1,0),(1,1),(1,2)]

theorem n2828 : Sem (PHP 5 4) (OrbitCatalog reps) t2828 c2828 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_3012 (by decide +kernel) (by decide +kernel) n2198)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2228)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2225)

def c2829 : Clause (Fin 5 × Fin 4) := {((1,3),true),((2,3),true),((3,3),true),((4,3),true)}

def t2829 : List (Fin 5 × Fin 4) := [(0,0),(0,1),(0,2)]

theorem n2829 : Sem (PHP 5 4) (OrbitCatalog reps) t2829 c2829 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n2185)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2230)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n2229)

def c2830 : Clause (Fin 5 × Fin 4) := {((4,0),true),((4,3),true)}

def t2830 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2830 : Sem (PHP 5 4) (OrbitCatalog reps) t2830 c2830 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2231)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2293)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2262)

def c2831 : Clause (Fin 5 × Fin 4) := {((2,1),true),((4,0),true),((4,3),true)}

def t2831 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2831 : Sem (PHP 5 4) (OrbitCatalog reps) t2831 c2831 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2235)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2294)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2266)

def c2832 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((4,0),true),((4,3),true)}

def t2832 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2832 : Sem (PHP 5 4) (OrbitCatalog reps) t2832 c2832 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2238)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2295)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2269)

def c2833 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((4,0),true),((4,3),true)}

def t2833 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2833 : Sem (PHP 5 4) (OrbitCatalog reps) t2833 c2833 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2240)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2296)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2271)

def c2834 : Clause (Fin 5 × Fin 4) := {((2,1),false),((4,0),true),((4,3),true)}

def t2834 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2834 : Sem (PHP 5 4) (OrbitCatalog reps) t2834 c2834 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2244)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2297)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2275)

def c2835 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2835 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2835 : Sem (PHP 5 4) (OrbitCatalog reps) t2835 c2835 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2245)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2298)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2276)

def c2836 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2836 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2836 : Sem (PHP 5 4) (OrbitCatalog reps) t2836 c2836 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2247)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2299)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2278)

def c2837 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2837 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2837 : Sem (PHP 5 4) (OrbitCatalog reps) t2837 c2837 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2253)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2300)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2284)

def c2838 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2838 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2838 : Sem (PHP 5 4) (OrbitCatalog reps) t2838 c2838 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2257)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2301)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2288)

def c2839 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2839 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2839 : Sem (PHP 5 4) (OrbitCatalog reps) t2839 c2839 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2258)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2302)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2289)

def c2840 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2840 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2840 : Sem (PHP 5 4) (OrbitCatalog reps) t2840 c2840 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2260)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2303)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2291)

def c2841 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((4,0),true),((4,3),true)}

def t2841 : List (Fin 5 × Fin 4) := [(3,0),(3,1),(3,2)]

theorem n2841 : Sem (PHP 5 4) (OrbitCatalog reps) t2841 c2841 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2261)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2304)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2292)

def c2842 : Clause (Fin 5 × Fin 4) := {((3,3),true),((4,0),true),((4,3),true)}

def t2842 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2842 : Sem (PHP 5 4) (OrbitCatalog reps) t2842 c2842 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_3120 (by decide +kernel) (by decide +kernel) n2232)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2328)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2313)

def c2843 : Clause (Fin 5 × Fin 4) := {((1,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t2843 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2843 : Sem (PHP 5 4) (OrbitCatalog reps) t2843 c2843 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2305)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2329)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2314)

def c2844 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,3),true),((4,0),true),((4,3),true)}

def t2844 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2844 : Sem (PHP 5 4) (OrbitCatalog reps) t2844 c2844 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_3120 (by decide +kernel) (by decide +kernel) n2236)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2330)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2316)

def c2845 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,3),true),((4,0),true),((4,3),true)}

def t2845 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2845 : Sem (PHP 5 4) (OrbitCatalog reps) t2845 c2845 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2307)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2331)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2317)

def c2846 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,3),true),((4,0),true),((4,3),true)}

def t2846 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2846 : Sem (PHP 5 4) (OrbitCatalog reps) t2846 c2846 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n2239)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2332)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2318)

def c2847 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t2847 : List (Fin 5 × Fin 4) := [(2,0),(2,1),(2,2)]

theorem n2847 : Sem (PHP 5 4) (OrbitCatalog reps) t2847 c2847 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_3120 (by decide +kernel) (by decide +kernel) n2246)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2333)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n2322)

#print axioms n2847

end RUPResearch.KernelCoverage

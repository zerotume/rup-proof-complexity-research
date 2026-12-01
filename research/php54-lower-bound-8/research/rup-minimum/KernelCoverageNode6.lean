import KernelCoverageNode5

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c672 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t672 : List (Fin 5 × Fin 4) := []

theorem n672 : Sem (PHP 5 4) (OrbitCatalog reps) t672 c672 := by
  apply sem_subhit (M := {((0,1),false),((1,2),true),((2,0),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3102, by decide +kernel⟩
  · decide +kernel

def c673 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t673 : List (Fin 5 × Fin 4) := []

theorem n673 : Sem (PHP 5 4) (OrbitCatalog reps) t673 c673 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c674 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t674 : List (Fin 5 × Fin 4) := []

theorem n674 : Sem (PHP 5 4) (OrbitCatalog reps) t674 c674 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c675 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t675 : List (Fin 5 × Fin 4) := []

theorem n675 : Sem (PHP 5 4) (OrbitCatalog reps) t675 c675 := by
  apply sem_leaf
  exact php_safe c675 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u560529416714 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good560529416714) (by decide +kernel)

def c676 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t676 : List (Fin 5 × Fin 4) := []

theorem n676 : Sem (PHP 5 4) (OrbitCatalog reps) t676 c676 := by
  apply sem_subhit (M := {((0,0),false),((1,2),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3012, by decide +kernel⟩
  · decide +kernel

def c677 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t677 : List (Fin 5 × Fin 4) := []

theorem n677 : Sem (PHP 5 4) (OrbitCatalog reps) t677 c677 := by
  apply sem_leaf
  exact php_safe c677 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u560529416714 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good560529416714) (by decide +kernel)

def c678 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t678 : List (Fin 5 × Fin 4) := []

theorem n678 : Sem (PHP 5 4) (OrbitCatalog reps) t678 c678 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3102, by decide +kernel⟩
  · decide +kernel

def c679 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t679 : List (Fin 5 × Fin 4) := []

theorem n679 : Sem (PHP 5 4) (OrbitCatalog reps) t679 c679 := by
  apply sem_leaf
  exact php_safe c679 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u560529418250 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good560529418250) (by decide +kernel)

def c680 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t680 : List (Fin 5 × Fin 4) := []

theorem n680 : Sem (PHP 5 4) (OrbitCatalog reps) t680 c680 := by
  apply sem_leaf
  exact php_safe c680 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u560529418250 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good560529418250) (by decide +kernel)

def c681 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t681 : List (Fin 5 × Fin 4) := []

theorem n681 : Sem (PHP 5 4) (OrbitCatalog reps) t681 c681 := by
  apply sem_subhit (M := {((0,1),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12340, p4_2103, by decide +kernel⟩
  · decide +kernel

def c682 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t682 : List (Fin 5 × Fin 4) := []

theorem n682 : Sem (PHP 5 4) (OrbitCatalog reps) t682 c682 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c682 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c683 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t683 : List (Fin 5 × Fin 4) := []

theorem n683 : Sem (PHP 5 4) (OrbitCatalog reps) t683 c683 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c683 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c684 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t684 : List (Fin 5 × Fin 4) := []

theorem n684 : Sem (PHP 5 4) (OrbitCatalog reps) t684 c684 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c684 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c685 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t685 : List (Fin 5 × Fin 4) := []

theorem n685 : Sem (PHP 5 4) (OrbitCatalog reps) t685 c685 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c685 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c686 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t686 : List (Fin 5 × Fin 4) := []

theorem n686 : Sem (PHP 5 4) (OrbitCatalog reps) t686 c686 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c686 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c687 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t687 : List (Fin 5 × Fin 4) := []

theorem n687 : Sem (PHP 5 4) (OrbitCatalog reps) t687 c687 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c687 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c688 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t688 : List (Fin 5 × Fin 4) := []

theorem n688 : Sem (PHP 5 4) (OrbitCatalog reps) t688 c688 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03412, p4_3210, by decide +kernel⟩
  · decide +kernel

def c689 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t689 : List (Fin 5 × Fin 4) := []

theorem n689 : Sem (PHP 5 4) (OrbitCatalog reps) t689 c689 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3210, by decide +kernel⟩
  · decide +kernel

def c690 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t690 : List (Fin 5 × Fin 4) := []

theorem n690 : Sem (PHP 5 4) (OrbitCatalog reps) t690 c690 := by
  apply sem_subhit (M := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3201, by decide +kernel⟩
  · decide +kernel

def c691 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t691 : List (Fin 5 × Fin 4) := []

theorem n691 : Sem (PHP 5 4) (OrbitCatalog reps) t691 c691 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c692 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t692 : List (Fin 5 × Fin 4) := []

theorem n692 : Sem (PHP 5 4) (OrbitCatalog reps) t692 c692 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c692 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c693 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t693 : List (Fin 5 × Fin 4) := []

theorem n693 : Sem (PHP 5 4) (OrbitCatalog reps) t693 c693 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((2,0),true),((2,1),true),((2,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13402, p4_3210, by decide +kernel⟩
  · decide +kernel

def c694 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t694 : List (Fin 5 × Fin 4) := []

theorem n694 : Sem (PHP 5 4) (OrbitCatalog reps) t694 c694 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c695 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t695 : List (Fin 5 × Fin 4) := []

theorem n695 : Sem (PHP 5 4) (OrbitCatalog reps) t695 c695 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c695 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c696 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t696 : List (Fin 5 × Fin 4) := []

theorem n696 : Sem (PHP 5 4) (OrbitCatalog reps) t696 c696 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c696 ((0,0),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true)),({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c697 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t697 : List (Fin 5 × Fin 4) := []

theorem n697 : Sem (PHP 5 4) (OrbitCatalog reps) t697 c697 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c698 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t698 : List (Fin 5 × Fin 4) := []

theorem n698 : Sem (PHP 5 4) (OrbitCatalog reps) t698 c698 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3201, by decide +kernel⟩
  · decide +kernel

def c699 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t699 : List (Fin 5 × Fin 4) := []

theorem n699 : Sem (PHP 5 4) (OrbitCatalog reps) t699 c699 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c700 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t700 : List (Fin 5 × Fin 4) := []

theorem n700 : Sem (PHP 5 4) (OrbitCatalog reps) t700 c700 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c700 ((0,0),true) [({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((2,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c701 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t701 : List (Fin 5 × Fin 4) := []

theorem n701 : Sem (PHP 5 4) (OrbitCatalog reps) t701 c701 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c702 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t702 : List (Fin 5 × Fin 4) := []

theorem n702 : Sem (PHP 5 4) (OrbitCatalog reps) t702 c702 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_2130, by decide +kernel⟩
  · decide +kernel

def c703 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t703 : List (Fin 5 × Fin 4) := []

theorem n703 : Sem (PHP 5 4) (OrbitCatalog reps) t703 c703 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2130, by decide +kernel⟩
  · decide +kernel

def c704 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t704 : List (Fin 5 × Fin 4) := []

theorem n704 : Sem (PHP 5 4) (OrbitCatalog reps) t704 c704 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2130, by decide +kernel⟩
  · decide +kernel

def c705 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t705 : List (Fin 5 × Fin 4) := []

theorem n705 : Sem (PHP 5 4) (OrbitCatalog reps) t705 c705 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03412, p4_3120, by decide +kernel⟩
  · decide +kernel

def c706 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t706 : List (Fin 5 × Fin 4) := []

theorem n706 : Sem (PHP 5 4) (OrbitCatalog reps) t706 c706 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c707 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t707 : List (Fin 5 × Fin 4) := []

theorem n707 : Sem (PHP 5 4) (OrbitCatalog reps) t707 c707 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03412, p4_3120, by decide +kernel⟩
  · decide +kernel

def c708 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t708 : List (Fin 5 × Fin 4) := []

theorem n708 : Sem (PHP 5 4) (OrbitCatalog reps) t708 c708 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c709 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t709 : List (Fin 5 × Fin 4) := []

theorem n709 : Sem (PHP 5 4) (OrbitCatalog reps) t709 c709 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3102, by decide +kernel⟩
  · decide +kernel

def c710 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t710 : List (Fin 5 × Fin 4) := []

theorem n710 : Sem (PHP 5 4) (OrbitCatalog reps) t710 c710 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3120, by decide +kernel⟩
  · decide +kernel

def c711 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t711 : List (Fin 5 × Fin 4) := []

theorem n711 : Sem (PHP 5 4) (OrbitCatalog reps) t711 c711 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3102, by decide +kernel⟩
  · decide +kernel

def c712 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t712 : List (Fin 5 × Fin 4) := []

theorem n712 : Sem (PHP 5 4) (OrbitCatalog reps) t712 c712 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2103, by decide +kernel⟩
  · decide +kernel

def c713 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t713 : List (Fin 5 × Fin 4) := []

theorem n713 : Sem (PHP 5 4) (OrbitCatalog reps) t713 c713 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_2130, by decide +kernel⟩
  · decide +kernel

def c714 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t714 : List (Fin 5 × Fin 4) := []

theorem n714 : Sem (PHP 5 4) (OrbitCatalog reps) t714 c714 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2130, by decide +kernel⟩
  · decide +kernel

def c715 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t715 : List (Fin 5 × Fin 4) := []

theorem n715 : Sem (PHP 5 4) (OrbitCatalog reps) t715 c715 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2103, by decide +kernel⟩
  · decide +kernel

def c716 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t716 : List (Fin 5 × Fin 4) := []

theorem n716 : Sem (PHP 5 4) (OrbitCatalog reps) t716 c716 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2130, by decide +kernel⟩
  · decide +kernel

def c717 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t717 : List (Fin 5 × Fin 4) := []

theorem n717 : Sem (PHP 5 4) (OrbitCatalog reps) t717 c717 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2103, by decide +kernel⟩
  · decide +kernel

def c718 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t718 : List (Fin 5 × Fin 4) := []

theorem n718 : Sem (PHP 5 4) (OrbitCatalog reps) t718 c718 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2103, by decide +kernel⟩
  · decide +kernel

def c719 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t719 : List (Fin 5 × Fin 4) := []

theorem n719 : Sem (PHP 5 4) (OrbitCatalog reps) t719 c719 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03412, p4_3120, by decide +kernel⟩
  · decide +kernel

def c720 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t720 : List (Fin 5 × Fin 4) := []

theorem n720 : Sem (PHP 5 4) (OrbitCatalog reps) t720 c720 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c721 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t721 : List (Fin 5 × Fin 4) := []

theorem n721 : Sem (PHP 5 4) (OrbitCatalog reps) t721 c721 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03412, p4_3120, by decide +kernel⟩
  · decide +kernel

def c722 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t722 : List (Fin 5 × Fin 4) := []

theorem n722 : Sem (PHP 5 4) (OrbitCatalog reps) t722 c722 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c723 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t723 : List (Fin 5 × Fin 4) := []

theorem n723 : Sem (PHP 5 4) (OrbitCatalog reps) t723 c723 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3102, by decide +kernel⟩
  · decide +kernel

def c724 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t724 : List (Fin 5 × Fin 4) := []

theorem n724 : Sem (PHP 5 4) (OrbitCatalog reps) t724 c724 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3120, by decide +kernel⟩
  · decide +kernel

def c725 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t725 : List (Fin 5 × Fin 4) := []

theorem n725 : Sem (PHP 5 4) (OrbitCatalog reps) t725 c725 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2103, by decide +kernel⟩
  · decide +kernel

def c726 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t726 : List (Fin 5 × Fin 4) := []

theorem n726 : Sem (PHP 5 4) (OrbitCatalog reps) t726 c726 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2103, by decide +kernel⟩
  · decide +kernel

def c727 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t727 : List (Fin 5 × Fin 4) := []

theorem n727 : Sem (PHP 5 4) (OrbitCatalog reps) t727 c727 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3102, by decide +kernel⟩
  · decide +kernel

def c728 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,3),true),((4,0),true),((4,3),true)}

def t728 : List (Fin 5 × Fin 4) := []

theorem n728 : Sem (PHP 5 4) (OrbitCatalog reps) t728 c728 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2103, by decide +kernel⟩
  · decide +kernel

def c729 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t729 : List (Fin 5 × Fin 4) := []

theorem n729 : Sem (PHP 5 4) (OrbitCatalog reps) t729 c729 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c729 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c730 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t730 : List (Fin 5 × Fin 4) := []

theorem n730 : Sem (PHP 5 4) (OrbitCatalog reps) t730 c730 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c730 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c731 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t731 : List (Fin 5 × Fin 4) := []

theorem n731 : Sem (PHP 5 4) (OrbitCatalog reps) t731 c731 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c731 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c732 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t732 : List (Fin 5 × Fin 4) := []

theorem n732 : Sem (PHP 5 4) (OrbitCatalog reps) t732 c732 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23401, p4_3210, by decide +kernel⟩
  · decide +kernel

def c733 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t733 : List (Fin 5 × Fin 4) := []

theorem n733 : Sem (PHP 5 4) (OrbitCatalog reps) t733 c733 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c733 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c734 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t734 : List (Fin 5 × Fin 4) := []

theorem n734 : Sem (PHP 5 4) (OrbitCatalog reps) t734 c734 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23401, p4_3120, by decide +kernel⟩
  · decide +kernel

def c735 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t735 : List (Fin 5 × Fin 4) := []

theorem n735 : Sem (PHP 5 4) (OrbitCatalog reps) t735 c735 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2103, by decide +kernel⟩
  · decide +kernel

def c736 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t736 : List (Fin 5 × Fin 4) := []

theorem n736 : Sem (PHP 5 4) (OrbitCatalog reps) t736 c736 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_2130, by decide +kernel⟩
  · decide +kernel

def c737 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t737 : List (Fin 5 × Fin 4) := []

theorem n737 : Sem (PHP 5 4) (OrbitCatalog reps) t737 c737 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2103, by decide +kernel⟩
  · decide +kernel

def c738 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t738 : List (Fin 5 × Fin 4) := []

theorem n738 : Sem (PHP 5 4) (OrbitCatalog reps) t738 c738 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23401, p4_3120, by decide +kernel⟩
  · decide +kernel

def c739 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t739 : List (Fin 5 × Fin 4) := []

theorem n739 : Sem (PHP 5 4) (OrbitCatalog reps) t739 c739 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2103, by decide +kernel⟩
  · decide +kernel

def c740 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t740 : List (Fin 5 × Fin 4) := []

theorem n740 : Sem (PHP 5 4) (OrbitCatalog reps) t740 c740 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c740 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c741 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,3),true)}

def t741 : List (Fin 5 × Fin 4) := []

theorem n741 : Sem (PHP 5 4) (OrbitCatalog reps) t741 c741 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((4,0),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23140, p4_2103, by decide +kernel⟩
  · decide +kernel

def c742 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t742 : List (Fin 5 × Fin 4) := []

theorem n742 : Sem (PHP 5 4) (OrbitCatalog reps) t742 c742 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c743 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,2),true),((2,0),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t743 : List (Fin 5 × Fin 4) := []

theorem n743 : Sem (PHP 5 4) (OrbitCatalog reps) t743 c743 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3120, by decide +kernel⟩
  · decide +kernel

def c744 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t744 : List (Fin 5 × Fin 4) := []

theorem n744 : Sem (PHP 5 4) (OrbitCatalog reps) t744 c744 := by
  apply sem_leaf
  exact php_safe c744 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u560529416714 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good560529416714) (by decide +kernel)

def c745 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t745 : List (Fin 5 × Fin 4) := []

theorem n745 : Sem (PHP 5 4) (OrbitCatalog reps) t745 c745 := by
  apply sem_leaf
  exact php_safe c745 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u560529418250 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good560529418250) (by decide +kernel)

def c746 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t746 : List (Fin 5 × Fin 4) := []

theorem n746 : Sem (PHP 5 4) (OrbitCatalog reps) t746 c746 := by
  apply sem_leaf
  exact php_safe c746 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u560529418250 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good560529418250) (by decide +kernel)

def c747 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t747 : List (Fin 5 × Fin 4) := []

theorem n747 : Sem (PHP 5 4) (OrbitCatalog reps) t747 c747 := by
  apply sem_subhit (M := {((0,0),false),((1,1),true),((1,2),true),((2,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3021, by decide +kernel⟩
  · decide +kernel

def c748 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t748 : List (Fin 5 × Fin 4) := []

theorem n748 : Sem (PHP 5 4) (OrbitCatalog reps) t748 c748 := by
  apply sem_leaf
  exact php_safe c748 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u560529418250 {((0,0),false),((0,1),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good560529418250) (by decide +kernel)

def c749 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t749 : List (Fin 5 × Fin 4) := []

theorem n749 : Sem (PHP 5 4) (OrbitCatalog reps) t749 c749 := by
  apply sem_subhit (M := {((0,0),false),((1,1),true),((1,2),true),((2,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_3021, by decide +kernel⟩
  · decide +kernel

def c750 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t750 : List (Fin 5 × Fin 4) := []

theorem n750 : Sem (PHP 5 4) (OrbitCatalog reps) t750 c750 := by
  apply sem_leaf
  exact php_safe c750 {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u560529418280 {((0,1),false),((0,2),false),((1,1),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,0),false),((4,3),false)} (by decide +kernel) good560529418280) (by decide +kernel)

def c751 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t751 : List (Fin 5 × Fin 4) := []

theorem n751 : Sem (PHP 5 4) (OrbitCatalog reps) t751 c751 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c751 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c752 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t752 : List (Fin 5 × Fin 4) := []

theorem n752 : Sem (PHP 5 4) (OrbitCatalog reps) t752 c752 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c752 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c753 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t753 : List (Fin 5 × Fin 4) := []

theorem n753 : Sem (PHP 5 4) (OrbitCatalog reps) t753 c753 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c753 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c754 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t754 : List (Fin 5 × Fin 4) := []

theorem n754 : Sem (PHP 5 4) (OrbitCatalog reps) t754 c754 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c754 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c755 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t755 : List (Fin 5 × Fin 4) := []

theorem n755 : Sem (PHP 5 4) (OrbitCatalog reps) t755 c755 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c755 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c756 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t756 : List (Fin 5 × Fin 4) := []

theorem n756 : Sem (PHP 5 4) (OrbitCatalog reps) t756 c756 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c756 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c757 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t757 : List (Fin 5 × Fin 4) := []

theorem n757 : Sem (PHP 5 4) (OrbitCatalog reps) t757 c757 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04312, p4_3210, by decide +kernel⟩
  · decide +kernel

def c758 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t758 : List (Fin 5 × Fin 4) := []

theorem n758 : Sem (PHP 5 4) (OrbitCatalog reps) t758 c758 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3210, by decide +kernel⟩
  · decide +kernel

def c759 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t759 : List (Fin 5 × Fin 4) := []

theorem n759 : Sem (PHP 5 4) (OrbitCatalog reps) t759 c759 := by
  apply sem_subhit (M := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3201, by decide +kernel⟩
  · decide +kernel

def c760 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t760 : List (Fin 5 × Fin 4) := []

theorem n760 : Sem (PHP 5 4) (OrbitCatalog reps) t760 c760 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c761 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t761 : List (Fin 5 × Fin 4) := []

theorem n761 : Sem (PHP 5 4) (OrbitCatalog reps) t761 c761 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c761 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c762 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t762 : List (Fin 5 × Fin 4) := []

theorem n762 : Sem (PHP 5 4) (OrbitCatalog reps) t762 c762 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14302, p4_3210, by decide +kernel⟩
  · decide +kernel

def c763 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t763 : List (Fin 5 × Fin 4) := []

theorem n763 : Sem (PHP 5 4) (OrbitCatalog reps) t763 c763 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c764 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t764 : List (Fin 5 × Fin 4) := []

theorem n764 : Sem (PHP 5 4) (OrbitCatalog reps) t764 c764 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c764 ((3,0),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((1,3),false),((2,3),false)},((1,3),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,0),true)),({((1,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c765 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t765 : List (Fin 5 × Fin 4) := []

theorem n765 : Sem (PHP 5 4) (OrbitCatalog reps) t765 c765 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c766 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t766 : List (Fin 5 × Fin 4) := []

theorem n766 : Sem (PHP 5 4) (OrbitCatalog reps) t766 c766 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c767 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t767 : List (Fin 5 × Fin 4) := []

theorem n767 : Sem (PHP 5 4) (OrbitCatalog reps) t767 c767 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c767 ((3,0),true) [({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c768 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t768 : List (Fin 5 × Fin 4) := []

theorem n768 : Sem (PHP 5 4) (OrbitCatalog reps) t768 c768 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c769 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t769 : List (Fin 5 × Fin 4) := []

theorem n769 : Sem (PHP 5 4) (OrbitCatalog reps) t769 c769 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c770 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t770 : List (Fin 5 × Fin 4) := []

theorem n770 : Sem (PHP 5 4) (OrbitCatalog reps) t770 c770 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2130, by decide +kernel⟩
  · decide +kernel

def c771 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t771 : List (Fin 5 × Fin 4) := []

theorem n771 : Sem (PHP 5 4) (OrbitCatalog reps) t771 c771 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_2130, by decide +kernel⟩
  · decide +kernel

def c772 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t772 : List (Fin 5 × Fin 4) := []

theorem n772 : Sem (PHP 5 4) (OrbitCatalog reps) t772 c772 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c773 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t773 : List (Fin 5 × Fin 4) := []

theorem n773 : Sem (PHP 5 4) (OrbitCatalog reps) t773 c773 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2130, by decide +kernel⟩
  · decide +kernel

def c774 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t774 : List (Fin 5 × Fin 4) := []

theorem n774 : Sem (PHP 5 4) (OrbitCatalog reps) t774 c774 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c775 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t775 : List (Fin 5 × Fin 4) := []

theorem n775 : Sem (PHP 5 4) (OrbitCatalog reps) t775 c775 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2130, by decide +kernel⟩
  · decide +kernel

def c776 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t776 : List (Fin 5 × Fin 4) := []

theorem n776 : Sem (PHP 5 4) (OrbitCatalog reps) t776 c776 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2130, by decide +kernel⟩
  · decide +kernel

def c777 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t777 : List (Fin 5 × Fin 4) := []

theorem n777 : Sem (PHP 5 4) (OrbitCatalog reps) t777 c777 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3120, by decide +kernel⟩
  · decide +kernel

def c778 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t778 : List (Fin 5 × Fin 4) := []

theorem n778 : Sem (PHP 5 4) (OrbitCatalog reps) t778 c778 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c779 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t779 : List (Fin 5 × Fin 4) := []

theorem n779 : Sem (PHP 5 4) (OrbitCatalog reps) t779 c779 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3120, by decide +kernel⟩
  · decide +kernel

def c780 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t780 : List (Fin 5 × Fin 4) := []

theorem n780 : Sem (PHP 5 4) (OrbitCatalog reps) t780 c780 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c781 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t781 : List (Fin 5 × Fin 4) := []

theorem n781 : Sem (PHP 5 4) (OrbitCatalog reps) t781 c781 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3102, by decide +kernel⟩
  · decide +kernel

def c782 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t782 : List (Fin 5 × Fin 4) := []

theorem n782 : Sem (PHP 5 4) (OrbitCatalog reps) t782 c782 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3120, by decide +kernel⟩
  · decide +kernel

def c783 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t783 : List (Fin 5 × Fin 4) := []

theorem n783 : Sem (PHP 5 4) (OrbitCatalog reps) t783 c783 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3102, by decide +kernel⟩
  · decide +kernel

def c784 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t784 : List (Fin 5 × Fin 4) := []

theorem n784 : Sem (PHP 5 4) (OrbitCatalog reps) t784 c784 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2130, by decide +kernel⟩
  · decide +kernel

def c785 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t785 : List (Fin 5 × Fin 4) := []

theorem n785 : Sem (PHP 5 4) (OrbitCatalog reps) t785 c785 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2130, by decide +kernel⟩
  · decide +kernel

def c786 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t786 : List (Fin 5 × Fin 4) := []

theorem n786 : Sem (PHP 5 4) (OrbitCatalog reps) t786 c786 := by
  apply sem_subhit (M := {((1,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_2130, by decide +kernel⟩
  · decide +kernel

def c787 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t787 : List (Fin 5 × Fin 4) := []

theorem n787 : Sem (PHP 5 4) (OrbitCatalog reps) t787 c787 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c788 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t788 : List (Fin 5 × Fin 4) := []

theorem n788 : Sem (PHP 5 4) (OrbitCatalog reps) t788 c788 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2130, by decide +kernel⟩
  · decide +kernel

def c789 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t789 : List (Fin 5 × Fin 4) := []

theorem n789 : Sem (PHP 5 4) (OrbitCatalog reps) t789 c789 := by
  apply sem_subhit (M := {((0,0),true),((2,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_2130, by decide +kernel⟩
  · decide +kernel

def c790 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t790 : List (Fin 5 × Fin 4) := []

theorem n790 : Sem (PHP 5 4) (OrbitCatalog reps) t790 c790 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2130, by decide +kernel⟩
  · decide +kernel

def c791 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t791 : List (Fin 5 × Fin 4) := []

theorem n791 : Sem (PHP 5 4) (OrbitCatalog reps) t791 c791 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2130, by decide +kernel⟩
  · decide +kernel

def c792 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t792 : List (Fin 5 × Fin 4) := []

theorem n792 : Sem (PHP 5 4) (OrbitCatalog reps) t792 c792 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3120, by decide +kernel⟩
  · decide +kernel

def c793 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t793 : List (Fin 5 × Fin 4) := []

theorem n793 : Sem (PHP 5 4) (OrbitCatalog reps) t793 c793 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c794 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t794 : List (Fin 5 × Fin 4) := []

theorem n794 : Sem (PHP 5 4) (OrbitCatalog reps) t794 c794 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3120, by decide +kernel⟩
  · decide +kernel

def c795 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t795 : List (Fin 5 × Fin 4) := []

theorem n795 : Sem (PHP 5 4) (OrbitCatalog reps) t795 c795 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c796 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t796 : List (Fin 5 × Fin 4) := []

theorem n796 : Sem (PHP 5 4) (OrbitCatalog reps) t796 c796 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3102, by decide +kernel⟩
  · decide +kernel

def c797 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t797 : List (Fin 5 × Fin 4) := []

theorem n797 : Sem (PHP 5 4) (OrbitCatalog reps) t797 c797 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3120, by decide +kernel⟩
  · decide +kernel

def c798 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),false),((2,2),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t798 : List (Fin 5 × Fin 4) := []

theorem n798 : Sem (PHP 5 4) (OrbitCatalog reps) t798 c798 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2130, by decide +kernel⟩
  · decide +kernel

def c799 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t799 : List (Fin 5 × Fin 4) := []

theorem n799 : Sem (PHP 5 4) (OrbitCatalog reps) t799 c799 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c799 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

#print axioms n799

end RUPResearch.KernelCoverage

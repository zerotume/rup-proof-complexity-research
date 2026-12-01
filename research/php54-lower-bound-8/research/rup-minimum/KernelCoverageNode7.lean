import KernelCoverageNode6

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c800 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t800 : List (Fin 5 × Fin 4) := []

theorem n800 : Sem (PHP 5 4) (OrbitCatalog reps) t800 c800 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c800 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c801 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t801 : List (Fin 5 × Fin 4) := []

theorem n801 : Sem (PHP 5 4) (OrbitCatalog reps) t801 c801 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c801 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c802 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t802 : List (Fin 5 × Fin 4) := []

theorem n802 : Sem (PHP 5 4) (OrbitCatalog reps) t802 c802 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24301, p4_3210, by decide +kernel⟩
  · decide +kernel

def c803 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t803 : List (Fin 5 × Fin 4) := []

theorem n803 : Sem (PHP 5 4) (OrbitCatalog reps) t803 c803 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c803 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c804 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t804 : List (Fin 5 × Fin 4) := []

theorem n804 : Sem (PHP 5 4) (OrbitCatalog reps) t804 c804 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c804 ((2,3),true) [({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c805 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t805 : List (Fin 5 × Fin 4) := []

theorem n805 : Sem (PHP 5 4) (OrbitCatalog reps) t805 c805 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_2130, by decide +kernel⟩
  · decide +kernel

def c806 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t806 : List (Fin 5 × Fin 4) := []

theorem n806 : Sem (PHP 5 4) (OrbitCatalog reps) t806 c806 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24301, p4_3120, by decide +kernel⟩
  · decide +kernel

def c807 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t807 : List (Fin 5 × Fin 4) := []

theorem n807 : Sem (PHP 5 4) (OrbitCatalog reps) t807 c807 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2103, by decide +kernel⟩
  · decide +kernel

def c808 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t808 : List (Fin 5 × Fin 4) := []

theorem n808 : Sem (PHP 5 4) (OrbitCatalog reps) t808 c808 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_2130, by decide +kernel⟩
  · decide +kernel

def c809 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t809 : List (Fin 5 × Fin 4) := []

theorem n809 : Sem (PHP 5 4) (OrbitCatalog reps) t809 c809 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_2103, by decide +kernel⟩
  · decide +kernel

def c810 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t810 : List (Fin 5 × Fin 4) := []

theorem n810 : Sem (PHP 5 4) (OrbitCatalog reps) t810 c810 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24301, p4_3120, by decide +kernel⟩
  · decide +kernel

def c811 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t811 : List (Fin 5 × Fin 4) := []

theorem n811 : Sem (PHP 5 4) (OrbitCatalog reps) t811 c811 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c811 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c812 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t812 : List (Fin 5 × Fin 4) := []

theorem n812 : Sem (PHP 5 4) (OrbitCatalog reps) t812 c812 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_2103, by decide +kernel⟩
  · decide +kernel

def c813 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t813 : List (Fin 5 × Fin 4) := []

theorem n813 : Sem (PHP 5 4) (OrbitCatalog reps) t813 c813 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c813 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c814 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t814 : List (Fin 5 × Fin 4) := []

theorem n814 : Sem (PHP 5 4) (OrbitCatalog reps) t814 c814 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c814 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c815 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t815 : List (Fin 5 × Fin 4) := []

theorem n815 : Sem (PHP 5 4) (OrbitCatalog reps) t815 c815 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c815 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c816 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t816 : List (Fin 5 × Fin 4) := []

theorem n816 : Sem (PHP 5 4) (OrbitCatalog reps) t816 c816 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

def c817 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t817 : List (Fin 5 × Fin 4) := []

theorem n817 : Sem (PHP 5 4) (OrbitCatalog reps) t817 c817 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c817 ((2,0),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((0,3),false),((1,3),false)},((0,3),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,0),true)),({((0,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c818 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t818 : List (Fin 5 × Fin 4) := []

theorem n818 : Sem (PHP 5 4) (OrbitCatalog reps) t818 c818 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c818 ((2,0),true) [({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c819 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t819 : List (Fin 5 × Fin 4) := []

theorem n819 : Sem (PHP 5 4) (OrbitCatalog reps) t819 c819 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c820 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t820 : List (Fin 5 × Fin 4) := []

theorem n820 : Sem (PHP 5 4) (OrbitCatalog reps) t820 c820 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2130, by decide +kernel⟩
  · decide +kernel

def c821 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t821 : List (Fin 5 × Fin 4) := []

theorem n821 : Sem (PHP 5 4) (OrbitCatalog reps) t821 c821 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c822 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t822 : List (Fin 5 × Fin 4) := []

theorem n822 : Sem (PHP 5 4) (OrbitCatalog reps) t822 c822 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3120, by decide +kernel⟩
  · decide +kernel

def c823 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t823 : List (Fin 5 × Fin 4) := []

theorem n823 : Sem (PHP 5 4) (OrbitCatalog reps) t823 c823 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c824 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t824 : List (Fin 5 × Fin 4) := []

theorem n824 : Sem (PHP 5 4) (OrbitCatalog reps) t824 c824 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2130, by decide +kernel⟩
  · decide +kernel

def c825 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t825 : List (Fin 5 × Fin 4) := []

theorem n825 : Sem (PHP 5 4) (OrbitCatalog reps) t825 c825 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c826 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t826 : List (Fin 5 × Fin 4) := []

theorem n826 : Sem (PHP 5 4) (OrbitCatalog reps) t826 c826 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3120, by decide +kernel⟩
  · decide +kernel

def c827 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t827 : List (Fin 5 × Fin 4) := []

theorem n827 : Sem (PHP 5 4) (OrbitCatalog reps) t827 c827 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c827 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c828 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t828 : List (Fin 5 × Fin 4) := []

theorem n828 : Sem (PHP 5 4) (OrbitCatalog reps) t828 c828 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2103, by decide +kernel⟩
  · decide +kernel

def c829 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t829 : List (Fin 5 × Fin 4) := []

theorem n829 : Sem (PHP 5 4) (OrbitCatalog reps) t829 c829 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c829 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c830 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t830 : List (Fin 5 × Fin 4) := []

theorem n830 : Sem (PHP 5 4) (OrbitCatalog reps) t830 c830 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2130, by decide +kernel⟩
  · decide +kernel

def c831 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,0),true),((4,3),true)}

def t831 : List (Fin 5 × Fin 4) := []

theorem n831 : Sem (PHP 5 4) (OrbitCatalog reps) t831 c831 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2130, by decide +kernel⟩
  · decide +kernel

def c832 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),true),((4,0),false),((4,3),true)}

def t832 : List (Fin 5 × Fin 4) := []

theorem n832 : Sem (PHP 5 4) (OrbitCatalog reps) t832 c832 := by
  apply sem_leaf
  exact php_safe c832 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (good_php_transport p5_34012 p4_2301 RUPResearch.KernelBase.u689889647210 {((0,0),false),((0,1),false),((1,0),false),((1,1),false),((2,0),false),((2,1),false),((3,0),false),((3,1),true),((3,2),false),((3,3),false),((4,0),true),((4,1),false),((4,2),false),((4,3),false)} (by decide +kernel) RUPResearch.KernelBase.good689889647210) (by decide +kernel)

def c833 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),false),((3,2),true),((4,0),false),((4,3),true)}

def t833 : List (Fin 5 × Fin 4) := []

theorem n833 : Sem (PHP 5 4) (OrbitCatalog reps) t833 c833 := by
  apply sem_subhit (M := {((2,2),true),((3,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c834 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),false),((3,2),true),((4,0),false),((4,3),true)}

def t834 : List (Fin 5 × Fin 4) := []

theorem n834 : Sem (PHP 5 4) (OrbitCatalog reps) t834 c834 := by
  apply sem_subhit (M := {((2,2),true),((3,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c835 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,0),false),((4,3),true)}

def t835 : List (Fin 5 × Fin 4) := []

theorem n835 : Sem (PHP 5 4) (OrbitCatalog reps) t835 c835 := by
  apply sem_subhit (M := {((1,2),true),((3,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02134, p4_3012, by decide +kernel⟩
  · decide +kernel

def c836 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,0),false),((4,3),true)}

def t836 : List (Fin 5 × Fin 4) := []

theorem n836 : Sem (PHP 5 4) (OrbitCatalog reps) t836 c836 := by
  apply sem_subhit (M := {((1,2),true),((3,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02134, p4_3012, by decide +kernel⟩
  · decide +kernel

def c837 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,1),false),((3,2),true),((4,0),false),((4,3),true)}

def t837 : List (Fin 5 × Fin 4) := []

theorem n837 : Sem (PHP 5 4) (OrbitCatalog reps) t837 c837 := by
  apply sem_subhit (M := {((0,2),true),((3,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c838 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),false),((4,0),false),((4,3),true)}

def t838 : List (Fin 5 × Fin 4) := []

theorem n838 : Sem (PHP 5 4) (OrbitCatalog reps) t838 c838 := by
  apply sem_subhit (M := {((2,1),false),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_3012, by decide +kernel⟩
  · decide +kernel

def c839 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true),((3,2),false),((4,0),false),((4,3),true)}

def t839 : List (Fin 5 × Fin 4) := []

theorem n839 : Sem (PHP 5 4) (OrbitCatalog reps) t839 c839 := by
  apply sem_subhit (M := {((2,1),false),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),false),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_3012, by decide +kernel⟩
  · decide +kernel

def c840 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),false),((4,0),false),((4,3),true)}

def t840 : List (Fin 5 × Fin 4) := []

theorem n840 : Sem (PHP 5 4) (OrbitCatalog reps) t840 c840 := by
  apply sem_subhit (M := {((3,1),false),((3,2),false),((4,0),false)})
  · exact ⟨{((3,3),false),((4,1),false),((4,2),false)}, by decide +kernel, p5_01243, p4_3120, by decide +kernel⟩
  · decide +kernel

def c841 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,0),false),((4,3),true)}

def t841 : List (Fin 5 × Fin 4) := []

theorem n841 : Sem (PHP 5 4) (OrbitCatalog reps) t841 c841 := by
  apply sem_subhit (M := {((1,2),true),((2,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03124, p4_3012, by decide +kernel⟩
  · decide +kernel

def c842 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,0),false),((4,3),true)}

def t842 : List (Fin 5 × Fin 4) := []

theorem n842 : Sem (PHP 5 4) (OrbitCatalog reps) t842 c842 := by
  apply sem_subhit (M := {((1,2),true),((2,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03124, p4_3012, by decide +kernel⟩
  · decide +kernel

def c843 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((2,2),true),((3,3),true),((4,0),false),((4,3),true)}

def t843 : List (Fin 5 × Fin 4) := []

theorem n843 : Sem (PHP 5 4) (OrbitCatalog reps) t843 c843 := by
  apply sem_subhit (M := {((0,2),true),((2,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_13024, p4_3012, by decide +kernel⟩
  · decide +kernel

def c844 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t844 : List (Fin 5 × Fin 4) := []

theorem n844 : Sem (PHP 5 4) (OrbitCatalog reps) t844 c844 := by
  apply sem_leaf
  exact php_safe c844 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u586299220490 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)} (by decide +kernel) good586299220490) (by decide +kernel)

def c845 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t845 : List (Fin 5 × Fin 4) := []

theorem n845 : Sem (PHP 5 4) (OrbitCatalog reps) t845 c845 := by
  apply sem_leaf
  exact php_safe c845 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u586299220490 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)} (by decide +kernel) good586299220490) (by decide +kernel)

def c846 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t846 : List (Fin 5 × Fin 4) := []

theorem n846 : Sem (PHP 5 4) (OrbitCatalog reps) t846 c846 := by
  apply sem_subhit (M := {((0,0),false),((1,2),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_3012, by decide +kernel⟩
  · decide +kernel

def c847 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t847 : List (Fin 5 × Fin 4) := []

theorem n847 : Sem (PHP 5 4) (OrbitCatalog reps) t847 c847 := by
  apply sem_leaf
  exact php_safe c847 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u586299220490 {((0,0),false),((0,1),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)} (by decide +kernel) good586299220490) (by decide +kernel)

def c848 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t848 : List (Fin 5 × Fin 4) := []

theorem n848 : Sem (PHP 5 4) (OrbitCatalog reps) t848 c848 := by
  apply sem_leaf
  exact php_safe c848 {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)} (good_php_transport p5_01234 p4_0123 u586299220514 {((0,0),false),((0,2),false),((1,0),false),((1,2),false),((2,1),false),((2,2),false),((3,0),false),((3,3),false),((4,1),false),((4,3),false)} (by decide +kernel) good586299220514) (by decide +kernel)

def c849 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t849 : List (Fin 5 × Fin 4) := []

theorem n849 : Sem (PHP 5 4) (OrbitCatalog reps) t849 c849 := by
  apply sem_subhit (M := {((1,0),false),((2,1),true),((2,2),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03421, p4_3021, by decide +kernel⟩
  · decide +kernel

def c850 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t850 : List (Fin 5 × Fin 4) := []

theorem n850 : Sem (PHP 5 4) (OrbitCatalog reps) t850 c850 := by
  apply sem_subhit (M := {((0,2),true),((1,0),false),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3012, by decide +kernel⟩
  · decide +kernel

def c851 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),false),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t851 : List (Fin 5 × Fin 4) := []

theorem n851 : Sem (PHP 5 4) (OrbitCatalog reps) t851 c851 := by
  apply sem_subhit (M := {((0,2),true),((1,0),false),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_3012, by decide +kernel⟩
  · decide +kernel

def c852 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t852 : List (Fin 5 × Fin 4) := []

theorem n852 : Sem (PHP 5 4) (OrbitCatalog reps) t852 c852 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c852 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c853 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t853 : List (Fin 5 × Fin 4) := []

theorem n853 : Sem (PHP 5 4) (OrbitCatalog reps) t853 c853 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c853 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c854 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t854 : List (Fin 5 × Fin 4) := []

theorem n854 : Sem (PHP 5 4) (OrbitCatalog reps) t854 c854 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c854 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c855 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t855 : List (Fin 5 × Fin 4) := []

theorem n855 : Sem (PHP 5 4) (OrbitCatalog reps) t855 c855 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c855 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c856 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t856 : List (Fin 5 × Fin 4) := []

theorem n856 : Sem (PHP 5 4) (OrbitCatalog reps) t856 c856 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04312, p4_3210, by decide +kernel⟩
  · decide +kernel

def c857 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t857 : List (Fin 5 × Fin 4) := []

theorem n857 : Sem (PHP 5 4) (OrbitCatalog reps) t857 c857 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3210, by decide +kernel⟩
  · decide +kernel

def c858 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t858 : List (Fin 5 × Fin 4) := []

theorem n858 : Sem (PHP 5 4) (OrbitCatalog reps) t858 c858 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c859 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t859 : List (Fin 5 × Fin 4) := []

theorem n859 : Sem (PHP 5 4) (OrbitCatalog reps) t859 c859 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c859 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c860 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t860 : List (Fin 5 × Fin 4) := []

theorem n860 : Sem (PHP 5 4) (OrbitCatalog reps) t860 c860 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c860 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c861 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t861 : List (Fin 5 × Fin 4) := []

theorem n861 : Sem (PHP 5 4) (OrbitCatalog reps) t861 c861 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_14302, p4_3210, by decide +kernel⟩
  · decide +kernel

def c862 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t862 : List (Fin 5 × Fin 4) := []

theorem n862 : Sem (PHP 5 4) (OrbitCatalog reps) t862 c862 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c862 ((3,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c863 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t863 : List (Fin 5 × Fin 4) := []

theorem n863 : Sem (PHP 5 4) (OrbitCatalog reps) t863 c863 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04312, p4_3120, by decide +kernel⟩
  · decide +kernel

def c864 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t864 : List (Fin 5 × Fin 4) := []

theorem n864 : Sem (PHP 5 4) (OrbitCatalog reps) t864 c864 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3120, by decide +kernel⟩
  · decide +kernel

def c865 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t865 : List (Fin 5 × Fin 4) := []

theorem n865 : Sem (PHP 5 4) (OrbitCatalog reps) t865 c865 := by
  apply sem_subhit (M := {((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_04312, p4_3120, by decide +kernel⟩
  · decide +kernel

def c866 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t866 : List (Fin 5 × Fin 4) := []

theorem n866 : Sem (PHP 5 4) (OrbitCatalog reps) t866 c866 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c867 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t867 : List (Fin 5 × Fin 4) := []

theorem n867 : Sem (PHP 5 4) (OrbitCatalog reps) t867 c867 := by
  apply sem_subhit (M := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_3102, by decide +kernel⟩
  · decide +kernel

def c868 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t868 : List (Fin 5 × Fin 4) := []

theorem n868 : Sem (PHP 5 4) (OrbitCatalog reps) t868 c868 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3120, by decide +kernel⟩
  · decide +kernel

def c869 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t869 : List (Fin 5 × Fin 4) := []

theorem n869 : Sem (PHP 5 4) (OrbitCatalog reps) t869 c869 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,2),true),((2,0),true),((2,1),true),((2,2),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_3102, by decide +kernel⟩
  · decide +kernel

def c870 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t870 : List (Fin 5 × Fin 4) := []

theorem n870 : Sem (PHP 5 4) (OrbitCatalog reps) t870 c870 := by
  apply sem_subhit (M := {((0,2),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c871 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t871 : List (Fin 5 × Fin 4) := []

theorem n871 : Sem (PHP 5 4) (OrbitCatalog reps) t871 c871 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,2),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3210, by decide +kernel⟩
  · decide +kernel

def c872 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t872 : List (Fin 5 × Fin 4) := []

theorem n872 : Sem (PHP 5 4) (OrbitCatalog reps) t872 c872 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3210, by decide +kernel⟩
  · decide +kernel

def c873 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t873 : List (Fin 5 × Fin 4) := []

theorem n873 : Sem (PHP 5 4) (OrbitCatalog reps) t873 c873 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c874 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t874 : List (Fin 5 × Fin 4) := []

theorem n874 : Sem (PHP 5 4) (OrbitCatalog reps) t874 c874 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((2,2),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14302, p4_3210, by decide +kernel⟩
  · decide +kernel

def c875 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t875 : List (Fin 5 × Fin 4) := []

theorem n875 : Sem (PHP 5 4) (OrbitCatalog reps) t875 c875 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c876 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t876 : List (Fin 5 × Fin 4) := []

theorem n876 : Sem (PHP 5 4) (OrbitCatalog reps) t876 c876 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,2),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3210, by decide +kernel⟩
  · decide +kernel

def c877 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t877 : List (Fin 5 × Fin 4) := []

theorem n877 : Sem (PHP 5 4) (OrbitCatalog reps) t877 c877 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3210, by decide +kernel⟩
  · decide +kernel

def c878 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t878 : List (Fin 5 × Fin 4) := []

theorem n878 : Sem (PHP 5 4) (OrbitCatalog reps) t878 c878 := by
  apply sem_subhit (M := {((0,1),true),((1,0),true),((1,1),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3201, by decide +kernel⟩
  · decide +kernel

def c879 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t879 : List (Fin 5 × Fin 4) := []

theorem n879 : Sem (PHP 5 4) (OrbitCatalog reps) t879 c879 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c880 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t880 : List (Fin 5 × Fin 4) := []

theorem n880 : Sem (PHP 5 4) (OrbitCatalog reps) t880 c880 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((2,2),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14302, p4_3210, by decide +kernel⟩
  · decide +kernel

def c881 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t881 : List (Fin 5 × Fin 4) := []

theorem n881 : Sem (PHP 5 4) (OrbitCatalog reps) t881 c881 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c882 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t882 : List (Fin 5 × Fin 4) := []

theorem n882 : Sem (PHP 5 4) (OrbitCatalog reps) t882 c882 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_0231, by decide +kernel⟩
  · decide +kernel

def c883 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t883 : List (Fin 5 × Fin 4) := []

theorem n883 : Sem (PHP 5 4) (OrbitCatalog reps) t883 c883 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,1),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3201, by decide +kernel⟩
  · decide +kernel

def c884 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t884 : List (Fin 5 × Fin 4) := []

theorem n884 : Sem (PHP 5 4) (OrbitCatalog reps) t884 c884 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_0231, by decide +kernel⟩
  · decide +kernel

def c885 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t885 : List (Fin 5 × Fin 4) := []

theorem n885 : Sem (PHP 5 4) (OrbitCatalog reps) t885 c885 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1203, by decide +kernel⟩
  · decide +kernel

def c886 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t886 : List (Fin 5 × Fin 4) := []

theorem n886 : Sem (PHP 5 4) (OrbitCatalog reps) t886 c886 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c887 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t887 : List (Fin 5 × Fin 4) := []

theorem n887 : Sem (PHP 5 4) (OrbitCatalog reps) t887 c887 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c888 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t888 : List (Fin 5 × Fin 4) := []

theorem n888 : Sem (PHP 5 4) (OrbitCatalog reps) t888 c888 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c889 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t889 : List (Fin 5 × Fin 4) := []

theorem n889 : Sem (PHP 5 4) (OrbitCatalog reps) t889 c889 := by
  apply sem_subhit (M := {((1,0),true),((1,1),true),((2,2),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04312, p4_3210, by decide +kernel⟩
  · decide +kernel

def c890 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t890 : List (Fin 5 × Fin 4) := []

theorem n890 : Sem (PHP 5 4) (OrbitCatalog reps) t890 c890 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3210, by decide +kernel⟩
  · decide +kernel

def c891 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t891 : List (Fin 5 × Fin 4) := []

theorem n891 : Sem (PHP 5 4) (OrbitCatalog reps) t891 c891 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c892 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t892 : List (Fin 5 × Fin 4) := []

theorem n892 : Sem (PHP 5 4) (OrbitCatalog reps) t892 c892 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1203, by decide +kernel⟩
  · decide +kernel

def c893 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t893 : List (Fin 5 × Fin 4) := []

theorem n893 : Sem (PHP 5 4) (OrbitCatalog reps) t893 c893 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c894 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t894 : List (Fin 5 × Fin 4) := []

theorem n894 : Sem (PHP 5 4) (OrbitCatalog reps) t894 c894 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((2,2),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14302, p4_3210, by decide +kernel⟩
  · decide +kernel

def c895 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t895 : List (Fin 5 × Fin 4) := []

theorem n895 : Sem (PHP 5 4) (OrbitCatalog reps) t895 c895 := by
  apply sem_subhit (M := {((2,2),false),((3,0),true),((3,3),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_1203, by decide +kernel⟩
  · decide +kernel

def c896 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t896 : List (Fin 5 × Fin 4) := []

theorem n896 : Sem (PHP 5 4) (OrbitCatalog reps) t896 c896 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c897 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t897 : List (Fin 5 × Fin 4) := []

theorem n897 : Sem (PHP 5 4) (OrbitCatalog reps) t897 c897 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c898 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t898 : List (Fin 5 × Fin 4) := []

theorem n898 : Sem (PHP 5 4) (OrbitCatalog reps) t898 c898 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_0231, by decide +kernel⟩
  · decide +kernel

def c899 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t899 : List (Fin 5 × Fin 4) := []

theorem n899 : Sem (PHP 5 4) (OrbitCatalog reps) t899 c899 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((2,2),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3210, by decide +kernel⟩
  · decide +kernel

def c900 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t900 : List (Fin 5 × Fin 4) := []

theorem n900 : Sem (PHP 5 4) (OrbitCatalog reps) t900 c900 := by
  apply sem_subhit (M := {((1,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04132, p4_1230, by decide +kernel⟩
  · decide +kernel

def c901 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t901 : List (Fin 5 × Fin 4) := []

theorem n901 : Sem (PHP 5 4) (OrbitCatalog reps) t901 c901 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c902 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t902 : List (Fin 5 × Fin 4) := []

theorem n902 : Sem (PHP 5 4) (OrbitCatalog reps) t902 c902 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c903 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t903 : List (Fin 5 × Fin 4) := []

theorem n903 : Sem (PHP 5 4) (OrbitCatalog reps) t903 c903 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c903 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c904 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t904 : List (Fin 5 × Fin 4) := []

theorem n904 : Sem (PHP 5 4) (OrbitCatalog reps) t904 c904 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c904 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c905 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t905 : List (Fin 5 × Fin 4) := []

theorem n905 : Sem (PHP 5 4) (OrbitCatalog reps) t905 c905 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24301, p4_3210, by decide +kernel⟩
  · decide +kernel

def c906 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t906 : List (Fin 5 × Fin 4) := []

theorem n906 : Sem (PHP 5 4) (OrbitCatalog reps) t906 c906 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c906 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c907 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t907 : List (Fin 5 × Fin 4) := []

theorem n907 : Sem (PHP 5 4) (OrbitCatalog reps) t907 c907 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_24301, p4_3120, by decide +kernel⟩
  · decide +kernel

def c908 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t908 : List (Fin 5 × Fin 4) := []

theorem n908 : Sem (PHP 5 4) (OrbitCatalog reps) t908 c908 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_1203, by decide +kernel⟩
  · decide +kernel

def c909 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t909 : List (Fin 5 × Fin 4) := []

theorem n909 : Sem (PHP 5 4) (OrbitCatalog reps) t909 c909 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_1230, by decide +kernel⟩
  · decide +kernel

def c910 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t910 : List (Fin 5 × Fin 4) := []

theorem n910 : Sem (PHP 5 4) (OrbitCatalog reps) t910 c910 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,2),false),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24301, p4_3210, by decide +kernel⟩
  · decide +kernel

def c911 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t911 : List (Fin 5 × Fin 4) := []

theorem n911 : Sem (PHP 5 4) (OrbitCatalog reps) t911 c911 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04231, p4_1203, by decide +kernel⟩
  · decide +kernel

def c912 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((1,2),false),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t912 : List (Fin 5 × Fin 4) := []

theorem n912 : Sem (PHP 5 4) (OrbitCatalog reps) t912 c912 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24031, p4_1230, by decide +kernel⟩
  · decide +kernel

def c913 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t913 : List (Fin 5 × Fin 4) := []

theorem n913 : Sem (PHP 5 4) (OrbitCatalog reps) t913 c913 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c913 ((1,3),true) [({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c914 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((0,2),false),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t914 : List (Fin 5 × Fin 4) := []

theorem n914 : Sem (PHP 5 4) (OrbitCatalog reps) t914 c914 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_1203, by decide +kernel⟩
  · decide +kernel

def c915 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t915 : List (Fin 5 × Fin 4) := []

theorem n915 : Sem (PHP 5 4) (OrbitCatalog reps) t915 c915 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c915 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c916 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t916 : List (Fin 5 × Fin 4) := []

theorem n916 : Sem (PHP 5 4) (OrbitCatalog reps) t916 c916 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c916 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c917 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t917 : List (Fin 5 × Fin 4) := []

theorem n917 : Sem (PHP 5 4) (OrbitCatalog reps) t917 c917 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c917 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c918 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t918 : List (Fin 5 × Fin 4) := []

theorem n918 : Sem (PHP 5 4) (OrbitCatalog reps) t918 c918 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

def c919 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t919 : List (Fin 5 × Fin 4) := []

theorem n919 : Sem (PHP 5 4) (OrbitCatalog reps) t919 c919 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c919 ((2,3),true) [({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c920 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t920 : List (Fin 5 × Fin 4) := []

theorem n920 : Sem (PHP 5 4) (OrbitCatalog reps) t920 c920 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34201, p4_3120, by decide +kernel⟩
  · decide +kernel

def c921 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t921 : List (Fin 5 × Fin 4) := []

theorem n921 : Sem (PHP 5 4) (OrbitCatalog reps) t921 c921 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,0),true),((1,1),true),((1,2),true),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23401, p4_3021, by decide +kernel⟩
  · decide +kernel

def c922 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t922 : List (Fin 5 × Fin 4) := []

theorem n922 : Sem (PHP 5 4) (OrbitCatalog reps) t922 c922 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3120, by decide +kernel⟩
  · decide +kernel

def c923 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t923 : List (Fin 5 × Fin 4) := []

theorem n923 : Sem (PHP 5 4) (OrbitCatalog reps) t923 c923 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,2),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

def c924 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t924 : List (Fin 5 × Fin 4) := []

theorem n924 : Sem (PHP 5 4) (OrbitCatalog reps) t924 c924 := by
  apply sem_subhit (M := {((1,2),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_1230, by decide +kernel⟩
  · decide +kernel

def c925 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t925 : List (Fin 5 × Fin 4) := []

theorem n925 : Sem (PHP 5 4) (OrbitCatalog reps) t925 c925 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c926 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t926 : List (Fin 5 × Fin 4) := []

theorem n926 : Sem (PHP 5 4) (OrbitCatalog reps) t926 c926 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_0231, by decide +kernel⟩
  · decide +kernel

def c927 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t927 : List (Fin 5 × Fin 4) := []

theorem n927 : Sem (PHP 5 4) (OrbitCatalog reps) t927 c927 := by
  apply sem_subhit (M := {((0,0),true),((0,1),true),((1,2),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3210, by decide +kernel⟩
  · decide +kernel

#print axioms n927

end RUPResearch.KernelCoverage

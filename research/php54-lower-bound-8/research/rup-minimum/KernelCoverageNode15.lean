import KernelCoverageNode14

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c1824 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t1824 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1824 : Sem (PHP 5 4) (OrbitCatalog reps) t1824 c1824 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n182)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n944)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n312)

def c1825 : Clause (Fin 5 × Fin 4) := {((3,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1825 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1825 : Sem (PHP 5 4) (OrbitCatalog reps) t1825 c1825 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n174)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n945)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n525)

def c1826 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1826 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1826 : Sem (PHP 5 4) (OrbitCatalog reps) t1826 c1826 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n175)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n946)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n526)

def c1827 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1827 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1827 : Sem (PHP 5 4) (OrbitCatalog reps) t1827 c1827 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n176)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n947)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n527)

def c1828 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1828 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1828 : Sem (PHP 5 4) (OrbitCatalog reps) t1828 c1828 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n177)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n948)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n528)

def c1829 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1829 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1829 : Sem (PHP 5 4) (OrbitCatalog reps) t1829 c1829 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n178)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n949)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n529)

def c1830 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1830 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1830 : Sem (PHP 5 4) (OrbitCatalog reps) t1830 c1830 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n179)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n950)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n530)

def c1831 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((3,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1831 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1831 : Sem (PHP 5 4) (OrbitCatalog reps) t1831 c1831 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n180)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n951)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n531)

def c1832 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1832 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1832 : Sem (PHP 5 4) (OrbitCatalog reps) t1832 c1832 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1032 (by decide +kernel) (by decide +kernel) n179)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n952)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n532)

def c1833 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1833 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1833 : Sem (PHP 5 4) (OrbitCatalog reps) t1833 c1833 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0132 (by decide +kernel) (by decide +kernel) n181)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n953)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n533)

def c1834 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1834 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1834 : Sem (PHP 5 4) (OrbitCatalog reps) t1834 c1834 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1032 (by decide +kernel) (by decide +kernel) n180)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n954)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n534)

def c1835 : Clause (Fin 5 × Fin 4) := {((3,0),false),((4,0),true),((4,1),true),((4,3),true)}

def t1835 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1835 : Sem (PHP 5 4) (OrbitCatalog reps) t1835 c1835 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c1835 ((4,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c1836 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),false),((4,0),true),((4,1),true),((4,3),true)}

def t1836 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1836 : Sem (PHP 5 4) (OrbitCatalog reps) t1836 c1836 := by
  apply sem_subhit (M := {((2,1),true),((3,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1837 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),false),((4,0),true),((4,1),true),((4,3),true)}

def t1837 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1837 : Sem (PHP 5 4) (OrbitCatalog reps) t1837 c1837 := by
  apply sem_subhit (M := {((1,1),true),((3,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1838 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),false),((4,0),true),((4,1),true),((4,3),true)}

def t1838 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1838 : Sem (PHP 5 4) (OrbitCatalog reps) t1838 c1838 := by
  apply sem_subhit (M := {((0,1),true),((3,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1839 : Clause (Fin 5 × Fin 4) := {((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t1839 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1839 : Sem (PHP 5 4) (OrbitCatalog reps) t1839 c1839 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n182)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n955)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n937)

def c1840 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t1840 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1840 : Sem (PHP 5 4) (OrbitCatalog reps) t1840 c1840 := by
  apply sem_subhit (M := {((2,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01234, p4_2310, by decide +kernel⟩
  · decide +kernel

def c1841 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t1841 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1841 : Sem (PHP 5 4) (OrbitCatalog reps) t1841 c1841 := by
  apply sem_subhit (M := {((1,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_02134, p4_2310, by decide +kernel⟩
  · decide +kernel

def c1842 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t1842 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1842 : Sem (PHP 5 4) (OrbitCatalog reps) t1842 c1842 := by
  apply sem_subhit (M := {((0,0),true),((3,0),true),((3,1),true),((4,0),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_12034, p4_2310, by decide +kernel⟩
  · decide +kernel

def c1843 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t1843 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1843 : Sem (PHP 5 4) (OrbitCatalog reps) t1843 c1843 := by
  apply sem_redundant (l := ((4,0),true)) (by decide +kernel)
  exact php_redundant_trace c1843 ((4,0),true) [({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false))] (by decide +kernel) (by decide +kernel)

def c1844 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),false),((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t1844 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1844 : Sem (PHP 5 4) (OrbitCatalog reps) t1844 c1844 := by
  apply sem_subhit (M := {((2,1),true),((3,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1845 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,0),false),((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t1845 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1845 : Sem (PHP 5 4) (OrbitCatalog reps) t1845 c1845 := by
  apply sem_subhit (M := {((1,1),true),((3,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1846 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,0),false),((3,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t1846 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1846 : Sem (PHP 5 4) (OrbitCatalog reps) t1846 c1846 := by
  apply sem_subhit (M := {((0,1),true),((3,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1847 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1847 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1847 : Sem (PHP 5 4) (OrbitCatalog reps) t1847 c1847 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0132 (by decide +kernel) (by decide +kernel) n195)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n956)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n319)

def c1848 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1848 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1848 : Sem (PHP 5 4) (OrbitCatalog reps) t1848 c1848 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n195)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n957)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n545)

def c1849 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1849 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1849 : Sem (PHP 5 4) (OrbitCatalog reps) t1849 c1849 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n196)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n958)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n546)

def c1850 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1850 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1850 : Sem (PHP 5 4) (OrbitCatalog reps) t1850 c1850 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_1032 (by decide +kernel) (by decide +kernel) n196)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n959)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n547)

def c1851 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1851 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1851 : Sem (PHP 5 4) (OrbitCatalog reps) t1851 c1851 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1852 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),false),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1852 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1852 : Sem (PHP 5 4) (OrbitCatalog reps) t1852 c1852 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1853 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1853 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1853 : Sem (PHP 5 4) (OrbitCatalog reps) t1853 c1853 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1854 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1854 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1854 : Sem (PHP 5 4) (OrbitCatalog reps) t1854 c1854 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c1854 ((3,3),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((3,2),false),((4,2),false)},((3,2),false)),({((2,2),false),((4,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((1,2),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c1855 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1855 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1855 : Sem (PHP 5 4) (OrbitCatalog reps) t1855 c1855 := by
  apply sem_subhit (M := {((1,0),true),((2,0),true),((2,1),true),((4,0),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_2310, by decide +kernel⟩
  · decide +kernel

def c1856 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1856 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1856 : Sem (PHP 5 4) (OrbitCatalog reps) t1856 c1856 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((4,0),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_2310, by decide +kernel⟩
  · decide +kernel

def c1857 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1857 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1857 : Sem (PHP 5 4) (OrbitCatalog reps) t1857 c1857 := by
  apply sem_subhit (M := {((0,0),true),((2,0),true),((2,1),true),((4,0),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_2310, by decide +kernel⟩
  · decide +kernel

def c1858 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1858 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1858 : Sem (PHP 5 4) (OrbitCatalog reps) t1858 c1858 := by
  apply sem_subhit (M := {((2,0),false),((3,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1859 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1859 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1859 : Sem (PHP 5 4) (OrbitCatalog reps) t1859 c1859 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1860 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),false),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1860 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1860 : Sem (PHP 5 4) (OrbitCatalog reps) t1860 c1860 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1861 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1861 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1861 : Sem (PHP 5 4) (OrbitCatalog reps) t1861 c1861 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1862 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1862 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1862 : Sem (PHP 5 4) (OrbitCatalog reps) t1862 c1862 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c1862 ((2,3),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((3,2),false),((4,2),false)},((3,2),false)),({((2,2),false),((4,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((1,2),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c1863 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1863 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1863 : Sem (PHP 5 4) (OrbitCatalog reps) t1863 c1863 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((4,0),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_2310, by decide +kernel⟩
  · decide +kernel

def c1864 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1864 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1864 : Sem (PHP 5 4) (OrbitCatalog reps) t1864 c1864 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1865 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1865 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1865 : Sem (PHP 5 4) (OrbitCatalog reps) t1865 c1865 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1866 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1866 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1866 : Sem (PHP 5 4) (OrbitCatalog reps) t1866 c1866 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c1866 ((1,3),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((3,2),false),((4,2),false)},((3,2),false)),({((2,2),false),((4,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((1,2),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c1867 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,3),true),((2,3),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1867 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1867 : Sem (PHP 5 4) (OrbitCatalog reps) t1867 c1867 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23140, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1868 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1868 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1868 : Sem (PHP 5 4) (OrbitCatalog reps) t1868 c1868 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c1868 ((2,1),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,2),true)),({((0,2),false),((4,2),false)},((0,2),false)),({((3,2),false),((4,2),false)},((3,2),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,1),true)),({((2,2),false),((4,2),false)},((2,2),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((1,2),false),((4,2),false)},((1,2),false)),({((2,1),false),((3,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c1869 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),true),((3,3),true),((4,0),true),((4,1),true),((4,3),true)}

def t1869 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1869 : Sem (PHP 5 4) (OrbitCatalog reps) t1869 c1869 := by
  apply sem_subhit (M := {((2,1),false),((3,0),true),((3,3),true),((4,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01432, p4_2130, by decide +kernel⟩
  · decide +kernel

def c1870 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),true),((4,3),true)}

def t1870 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1870 : Sem (PHP 5 4) (OrbitCatalog reps) t1870 c1870 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n197)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n960)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n323)

def c1871 : Clause (Fin 5 × Fin 4) := {((2,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1871 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1871 : Sem (PHP 5 4) (OrbitCatalog reps) t1871 c1871 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n198)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n961)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n324)

def c1872 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1872 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1872 : Sem (PHP 5 4) (OrbitCatalog reps) t1872 c1872 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0132 (by decide +kernel) (by decide +kernel) n199)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n962)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n325)

def c1873 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1873 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1873 : Sem (PHP 5 4) (OrbitCatalog reps) t1873 c1873 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0132 (by decide +kernel) (by decide +kernel) n200)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n963)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n326)

def c1874 : Clause (Fin 5 × Fin 4) := {((2,2),true),((4,0),false),((4,1),true),((4,3),true)}

def t1874 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1874 : Sem (PHP 5 4) (OrbitCatalog reps) t1874 c1874 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n323)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n964)
  · exact (sem_grid_rename reps p5_01342 p4_0132 (by decide +kernel) (by decide +kernel) n377)

def c1875 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((4,0),false),((4,1),true),((4,3),true)}

def t1875 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1875 : Sem (PHP 5 4) (OrbitCatalog reps) t1875 c1875 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02413 p4_0132 (by decide +kernel) (by decide +kernel) n324)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n965)
  · exact (sem_grid_rename reps p5_01342 p4_0132 (by decide +kernel) (by decide +kernel) n378)

def c1876 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((4,0),false),((4,1),true),((4,3),true)}

def t1876 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1876 : Sem (PHP 5 4) (OrbitCatalog reps) t1876 c1876 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12403 p4_0132 (by decide +kernel) (by decide +kernel) n325)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n966)
  · exact (sem_grid_rename reps p5_01342 p4_0132 (by decide +kernel) (by decide +kernel) n379)

def c1877 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((4,0),false),((4,1),true),((4,3),true)}

def t1877 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1877 : Sem (PHP 5 4) (OrbitCatalog reps) t1877 c1877 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0132 (by decide +kernel) (by decide +kernel) n377)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n967)
  · exact (sem_grid_rename reps p5_02341 p4_0132 (by decide +kernel) (by decide +kernel) n398)

def c1878 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((4,0),false),((4,1),true),((4,3),true)}

def t1878 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1878 : Sem (PHP 5 4) (OrbitCatalog reps) t1878 c1878 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_13402 p4_0132 (by decide +kernel) (by decide +kernel) n378)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n968)
  · exact (sem_grid_rename reps p5_02341 p4_0132 (by decide +kernel) (by decide +kernel) n399)

def c1879 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((4,0),false),((4,1),true),((4,3),true)}

def t1879 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1879 : Sem (PHP 5 4) (OrbitCatalog reps) t1879 c1879 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_0132 (by decide +kernel) (by decide +kernel) n398)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n969)
  · exact (sem_grid_rename reps p5_12340 p4_0132 (by decide +kernel) (by decide +kernel) n405)

def c1880 : Clause (Fin 5 × Fin 4) := {((3,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1880 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1880 : Sem (PHP 5 4) (OrbitCatalog reps) t1880 c1880 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n198)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n970)
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n622)

def c1881 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1881 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1881 : Sem (PHP 5 4) (OrbitCatalog reps) t1881 c1881 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n199)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n971)
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n623)

def c1882 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1882 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1882 : Sem (PHP 5 4) (OrbitCatalog reps) t1882 c1882 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n200)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n972)
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n624)

def c1883 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1883 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1883 : Sem (PHP 5 4) (OrbitCatalog reps) t1883 c1883 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n201)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n973)
  · exact (sem_grid_rename reps p5_01243 p4_1032 (by decide +kernel) (by decide +kernel) n625)

def c1884 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1884 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1884 : Sem (PHP 5 4) (OrbitCatalog reps) t1884 c1884 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n324)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n974)
  · exact (sem_grid_rename reps p5_01342 p4_1032 (by decide +kernel) (by decide +kernel) n712)

def c1885 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1885 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1885 : Sem (PHP 5 4) (OrbitCatalog reps) t1885 c1885 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n325)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n975)
  · exact (sem_grid_rename reps p5_01342 p4_1032 (by decide +kernel) (by decide +kernel) n713)

def c1886 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1886 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1886 : Sem (PHP 5 4) (OrbitCatalog reps) t1886 c1886 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n326)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n976)
  · exact (sem_grid_rename reps p5_01342 p4_1032 (by decide +kernel) (by decide +kernel) n714)

def c1887 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1887 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1887 : Sem (PHP 5 4) (OrbitCatalog reps) t1887 c1887 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0132 (by decide +kernel) (by decide +kernel) n378)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n977)
  · exact (sem_grid_rename reps p5_02341 p4_1032 (by decide +kernel) (by decide +kernel) n735)

def c1888 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1888 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1888 : Sem (PHP 5 4) (OrbitCatalog reps) t1888 c1888 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0132 (by decide +kernel) (by decide +kernel) n379)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n978)
  · exact (sem_grid_rename reps p5_02341 p4_1032 (by decide +kernel) (by decide +kernel) n736)

def c1889 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,1),true),((4,0),false),((4,1),true),((4,3),true)}

def t1889 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1889 : Sem (PHP 5 4) (OrbitCatalog reps) t1889 c1889 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_0132 (by decide +kernel) (by decide +kernel) n399)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n979)
  · exact (sem_grid_rename reps p5_12340 p4_1032 (by decide +kernel) (by decide +kernel) n741)

def c1890 : Clause (Fin 5 × Fin 4) := {((3,1),false),((4,0),false),((4,1),true),((4,3),true)}

def t1890 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1890 : Sem (PHP 5 4) (OrbitCatalog reps) t1890 c1890 := by
  apply sem_redundant (l := ((4,1),true)) (by decide +kernel)
  exact php_redundant_trace c1890 ((4,1),true) [({((1,1),false),((3,1),false)},((1,1),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((0,1),false),((3,1),false)},((0,1),false)),({((3,1),false),((4,1),false)},((4,1),false))] (by decide +kernel) (by decide +kernel)

def c1891 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,1),false),((4,0),false),((4,1),true),((4,3),true)}

def t1891 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1891 : Sem (PHP 5 4) (OrbitCatalog reps) t1891 c1891 := by
  apply sem_subhit (M := {((2,2),true),((3,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01234, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1892 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,1),false),((4,0),false),((4,1),true),((4,3),true)}

def t1892 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1892 : Sem (PHP 5 4) (OrbitCatalog reps) t1892 c1892 := by
  apply sem_subhit (M := {((1,2),true),((3,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_02134, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1893 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,1),false),((4,0),false),((4,1),true),((4,3),true)}

def t1893 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1893 : Sem (PHP 5 4) (OrbitCatalog reps) t1893 c1893 := by
  apply sem_subhit (M := {((0,2),true),((3,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12034, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1894 : Clause (Fin 5 × Fin 4) := {((1,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1894 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1894 : Sem (PHP 5 4) (OrbitCatalog reps) t1894 c1894 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n202)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n980)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n327)

def c1895 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1895 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1895 : Sem (PHP 5 4) (OrbitCatalog reps) t1895 c1895 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0132 (by decide +kernel) (by decide +kernel) n203)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n981)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n329)

def c1896 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1896 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1896 : Sem (PHP 5 4) (OrbitCatalog reps) t1896 c1896 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_14023 p4_0132 (by decide +kernel) (by decide +kernel) n327)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n982)
  · exact (sem_grid_rename reps p5_03412 p4_0132 (by decide +kernel) (by decide +kernel) n380)

def c1897 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1897 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1897 : Sem (PHP 5 4) (OrbitCatalog reps) t1897 c1897 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n202)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n983)
  · exact (sem_grid_rename reps p5_01423 p4_1032 (by decide +kernel) (by decide +kernel) n626)

def c1898 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1898 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1898 : Sem (PHP 5 4) (OrbitCatalog reps) t1898 c1898 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n203)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n984)
  · exact (sem_grid_rename reps p5_01423 p4_1032 (by decide +kernel) (by decide +kernel) n627)

def c1899 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1899 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1899 : Sem (PHP 5 4) (OrbitCatalog reps) t1899 c1899 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n204)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n985)
  · exact (sem_grid_rename reps p5_01423 p4_1032 (by decide +kernel) (by decide +kernel) n628)

def c1900 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1900 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1900 : Sem (PHP 5 4) (OrbitCatalog reps) t1900 c1900 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0132 (by decide +kernel) (by decide +kernel) n327)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n986)
  · exact (sem_grid_rename reps p5_03412 p4_1032 (by decide +kernel) (by decide +kernel) n715)

def c1901 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1901 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1901 : Sem (PHP 5 4) (OrbitCatalog reps) t1901 c1901 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0132 (by decide +kernel) (by decide +kernel) n329)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n987)
  · exact (sem_grid_rename reps p5_03412 p4_1032 (by decide +kernel) (by decide +kernel) n716)

def c1902 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1902 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1902 : Sem (PHP 5 4) (OrbitCatalog reps) t1902 c1902 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0132 (by decide +kernel) (by decide +kernel) n380)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n988)
  · exact (sem_grid_rename reps p5_23401 p4_1032 (by decide +kernel) (by decide +kernel) n737)

def c1903 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1903 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1903 : Sem (PHP 5 4) (OrbitCatalog reps) t1903 c1903 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1904 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1904 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1904 : Sem (PHP 5 4) (OrbitCatalog reps) t1904 c1904 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1905 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1905 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1905 : Sem (PHP 5 4) (OrbitCatalog reps) t1905 c1905 := by
  apply sem_subhit (M := {((1,2),true),((2,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03124, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1906 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1906 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1906 : Sem (PHP 5 4) (OrbitCatalog reps) t1906 c1906 := by
  apply sem_subhit (M := {((1,2),true),((2,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03124, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1907 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1907 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1907 : Sem (PHP 5 4) (OrbitCatalog reps) t1907 c1907 := by
  apply sem_subhit (M := {((0,2),true),((2,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_13024, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1908 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1908 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1908 : Sem (PHP 5 4) (OrbitCatalog reps) t1908 c1908 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0231 (by decide +kernel) (by decide +kernel) n203)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n989)
  · exact (sem_grid_rename reps p5_04123 p4_1032 (by decide +kernel) (by decide +kernel) n631)

def c1909 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1909 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1909 : Sem (PHP 5 4) (OrbitCatalog reps) t1909 c1909 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n205)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n990)
  · exact (sem_grid_rename reps p5_04123 p4_1032 (by decide +kernel) (by decide +kernel) n632)

def c1910 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1910 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1910 : Sem (PHP 5 4) (OrbitCatalog reps) t1910 c1910 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_42013 p4_0231 (by decide +kernel) (by decide +kernel) n329)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n991)
  · exact (sem_grid_rename reps p5_34012 p4_1032 (by decide +kernel) (by decide +kernel) n718)

def c1911 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1911 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1911 : Sem (PHP 5 4) (OrbitCatalog reps) t1911 c1911 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03214, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1912 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),false),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1912 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1912 : Sem (PHP 5 4) (OrbitCatalog reps) t1912 c1912 := by
  apply sem_subhit (M := {((1,1),false),((2,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03214, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1913 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1913 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1913 : Sem (PHP 5 4) (OrbitCatalog reps) t1913 c1913 := by
  apply sem_subhit (M := {((0,2),true),((1,1),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_23014, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1914 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1914 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1914 : Sem (PHP 5 4) (OrbitCatalog reps) t1914 c1914 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0231 (by decide +kernel) (by decide +kernel) n204)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n992)
  · exact (sem_grid_rename reps p5_40123 p4_1032 (by decide +kernel) (by decide +kernel) n634)

def c1915 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,3),true),((2,3),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1915 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1915 : Sem (PHP 5 4) (OrbitCatalog reps) t1915 c1915 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_23104, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1916 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1916 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1916 : Sem (PHP 5 4) (OrbitCatalog reps) t1916 c1916 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n206)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n993)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n330)

def c1917 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1917 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1917 : Sem (PHP 5 4) (OrbitCatalog reps) t1917 c1917 := by
  apply sem_subhit (M := {((2,1),true),((3,1),true),((3,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1918 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,1),true),((3,3),true),((4,0),false),((4,1),true),((4,3),true)}

def t1918 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1918 : Sem (PHP 5 4) (OrbitCatalog reps) t1918 c1918 := by
  apply sem_subhit (M := {((2,1),false),((3,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1919 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,1),true),((4,3),true)}

def t1919 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1919 : Sem (PHP 5 4) (OrbitCatalog reps) t1919 c1919 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n115)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n960)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n938)

def c1920 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),false),((4,1),true),((4,3),true)}

def t1920 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1920 : Sem (PHP 5 4) (OrbitCatalog reps) t1920 c1920 := by
  apply sem_subhit (M := {((2,1),true),((3,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1921 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),false),((4,1),true),((4,3),true)}

def t1921 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1921 : Sem (PHP 5 4) (OrbitCatalog reps) t1921 c1921 := by
  apply sem_subhit (M := {((1,1),true),((3,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1922 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,2),false),((4,1),true),((4,3),true)}

def t1922 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1922 : Sem (PHP 5 4) (OrbitCatalog reps) t1922 c1922 := by
  apply sem_subhit (M := {((0,1),true),((3,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1923 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),false),((4,1),true),((4,3),true)}

def t1923 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1923 : Sem (PHP 5 4) (OrbitCatalog reps) t1923 c1923 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n119)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n970)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n945)

def c1924 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((3,2),false),((4,1),true),((4,3),true)}

def t1924 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1924 : Sem (PHP 5 4) (OrbitCatalog reps) t1924 c1924 := by
  apply sem_subhit (M := {((2,1),true),((3,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1925 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((3,2),false),((4,1),true),((4,3),true)}

def t1925 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1925 : Sem (PHP 5 4) (OrbitCatalog reps) t1925 c1925 := by
  apply sem_subhit (M := {((1,1),true),((3,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02143, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1926 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((3,2),false),((4,1),true),((4,3),true)}

def t1926 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1926 : Sem (PHP 5 4) (OrbitCatalog reps) t1926 c1926 := by
  apply sem_subhit (M := {((0,1),true),((3,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12043, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1927 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),false),((3,3),true),((4,1),true),((4,3),true)}

def t1927 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1927 : Sem (PHP 5 4) (OrbitCatalog reps) t1927 c1927 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1928 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),false),((3,3),true),((4,1),true),((4,3),true)}

def t1928 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1928 : Sem (PHP 5 4) (OrbitCatalog reps) t1928 c1928 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1929 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),false),((3,3),true),((4,1),true),((4,3),true)}

def t1929 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1929 : Sem (PHP 5 4) (OrbitCatalog reps) t1929 c1929 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1930 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),false),((3,3),true),((4,1),true),((4,3),true)}

def t1930 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1930 : Sem (PHP 5 4) (OrbitCatalog reps) t1930 c1930 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_0213, by decide +kernel⟩
  · decide +kernel

def c1931 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),false),((3,3),true),((4,1),true),((4,3),true)}

def t1931 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1931 : Sem (PHP 5 4) (OrbitCatalog reps) t1931 c1931 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_0213, by decide +kernel⟩
  · decide +kernel

def c1932 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),false),((3,3),true),((4,1),true),((4,3),true)}

def t1932 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1932 : Sem (PHP 5 4) (OrbitCatalog reps) t1932 c1932 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1933 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((2,2),false),((3,3),true),((4,1),true),((4,3),true)}

def t1933 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1933 : Sem (PHP 5 4) (OrbitCatalog reps) t1933 c1933 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1934 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),false),((3,3),true),((4,1),true),((4,3),true)}

def t1934 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1934 : Sem (PHP 5 4) (OrbitCatalog reps) t1934 c1934 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1935 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),false),((2,3),true),((3,3),true),((4,1),true),((4,3),true)}

def t1935 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1935 : Sem (PHP 5 4) (OrbitCatalog reps) t1935 c1935 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_0213, by decide +kernel⟩
  · decide +kernel

def c1936 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),false),((2,3),true),((3,3),true),((4,1),true),((4,3),true)}

def t1936 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1936 : Sem (PHP 5 4) (OrbitCatalog reps) t1936 c1936 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_0213, by decide +kernel⟩
  · decide +kernel

def c1937 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),false),((2,3),true),((3,3),true),((4,1),true),((4,3),true)}

def t1937 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1937 : Sem (PHP 5 4) (OrbitCatalog reps) t1937 c1937 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1938 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),false),((1,3),true),((2,3),true),((3,3),true),((4,1),true),((4,3),true)}

def t1938 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1938 : Sem (PHP 5 4) (OrbitCatalog reps) t1938 c1938 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23140, p4_0213, by decide +kernel⟩
  · decide +kernel

def c1939 : Clause (Fin 5 × Fin 4) := {((3,0),false),((3,3),true),((4,1),false),((4,3),true)}

def t1939 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1939 : Sem (PHP 5 4) (OrbitCatalog reps) t1939 c1939 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n219)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n994)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n340)

def c1940 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,0),false),((3,3),true),((4,1),false),((4,3),true)}

def t1940 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1940 : Sem (PHP 5 4) (OrbitCatalog reps) t1940 c1940 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c1940 ((2,0),true) [({((2,1),false),((4,1),false)},((2,1),false)),({((1,0),false),((3,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c1941 : Clause (Fin 5 × Fin 4) := {((2,0),false),((3,0),false),((3,3),true),((4,1),false),((4,3),true)}

def t1941 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1941 : Sem (PHP 5 4) (OrbitCatalog reps) t1941 c1941 := by
  apply sem_subhit (M := {((2,0),false),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01342, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1942 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),false),((4,3),true)}

def t1942 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1942 : Sem (PHP 5 4) (OrbitCatalog reps) t1942 c1942 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n223)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n995)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n345)

def c1943 : Clause (Fin 5 × Fin 4) := {((3,2),false),((4,1),false),((4,3),true)}

def t1943 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1943 : Sem (PHP 5 4) (OrbitCatalog reps) t1943 c1943 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n160)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n995)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n960)

def c1944 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,3),true),((4,1),false),((4,3),true)}

def t1944 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1944 : Sem (PHP 5 4) (OrbitCatalog reps) t1944 c1944 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1945 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),false),((3,3),true),((4,1),false),((4,3),true)}

def t1945 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1945 : Sem (PHP 5 4) (OrbitCatalog reps) t1945 c1945 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1946 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),false),((3,3),true),((4,1),false),((4,3),true)}

def t1946 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1946 : Sem (PHP 5 4) (OrbitCatalog reps) t1946 c1946 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_13024, p4_3120, by decide +kernel⟩
  · decide +kernel

def c1947 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true),((3,3),true),((4,1),false),((4,3),true)}

def t1947 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1947 : Sem (PHP 5 4) (OrbitCatalog reps) t1947 c1947 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03214, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1948 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),false),((2,3),true),((3,3),true),((4,1),false),((4,3),true)}

def t1948 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1948 : Sem (PHP 5 4) (OrbitCatalog reps) t1948 c1948 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03214, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1949 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,3),true),((3,3),true),((4,1),false),((4,3),true)}

def t1949 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1949 : Sem (PHP 5 4) (OrbitCatalog reps) t1949 c1949 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_23104, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1950 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1950 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1950 : Sem (PHP 5 4) (OrbitCatalog reps) t1950 c1950 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3120 (by decide +kernel) (by decide +kernel) n491)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n999)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n996)

def c1951 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1951 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1951 : Sem (PHP 5 4) (OrbitCatalog reps) t1951 c1951 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_3120 (by decide +kernel) (by decide +kernel) n493)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1000)
  · exact (sem_grid_rename reps p5_01324 p4_1023 (by decide +kernel) (by decide +kernel) n997)

#print axioms n1951

end RUPResearch.KernelCoverage

import KernelCoverageNode13

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c1696 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),false),((4,0),false),((4,3),true)}

def t1696 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1696 : Sem (PHP 5 4) (OrbitCatalog reps) t1696 c1696 := by
  apply sem_redundant (l := ((1,2),true)) (by decide +kernel)
  exact php_redundant_trace c1696 ((1,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((3,2),false)},((1,2),false))] (by decide +kernel) (by decide +kernel)

def c1697 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,2),false),((4,0),false),((4,3),true)}

def t1697 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1697 : Sem (PHP 5 4) (OrbitCatalog reps) t1697 c1697 := by
  apply sem_subhit (M := {((0,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_12034, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1698 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),false),((4,0),false),((4,3),true)}

def t1698 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1698 : Sem (PHP 5 4) (OrbitCatalog reps) t1698 c1698 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c1698 ((0,2),true) [({((3,2),false),((4,2),false)},((4,2),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,2),false),((3,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c1699 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,2),false),((4,0),false),((4,3),true)}

def t1699 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1699 : Sem (PHP 5 4) (OrbitCatalog reps) t1699 c1699 := by
  apply sem_subhit (M := {((2,2),false),((3,2),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_23014, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1700 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),false),((3,2),false),((4,0),false),((4,3),true)}

def t1700 : List (Fin 5 × Fin 4) := [(3,1)]

theorem n1700 : Sem (PHP 5 4) (OrbitCatalog reps) t1700 c1700 := by
  apply sem_subhit (M := {((2,1),true),((3,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01234, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1701 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,3),true),((4,0),false),((4,3),true)}

def t1701 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1701 : Sem (PHP 5 4) (OrbitCatalog reps) t1701 c1701 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01423 p4_0321 (by decide +kernel) (by decide +kernel) n67)
  · exact (sem_grid_rename reps p5_01423 p4_1032 (by decide +kernel) (by decide +kernel) n833)
  · exact (sem_grid_rename reps p5_01423 p4_1032 (by decide +kernel) (by decide +kernel) n579)

def c1702 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,3),true),((4,0),false),((4,3),true)}

def t1702 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1702 : Sem (PHP 5 4) (OrbitCatalog reps) t1702 c1702 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03412 p4_0321 (by decide +kernel) (by decide +kernel) n81)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n841)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n580)

def c1703 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,3),true),((4,0),false),((4,3),true)}

def t1703 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1703 : Sem (PHP 5 4) (OrbitCatalog reps) t1703 c1703 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_42301 p4_0321 (by decide +kernel) (by decide +kernel) n254)
  · exact (sem_grid_rename reps p5_03412 p4_1032 (by decide +kernel) (by decide +kernel) n842)
  · exact (sem_grid_rename reps p5_03412 p4_1032 (by decide +kernel) (by decide +kernel) n704)

def c1704 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,3),true),((4,0),false),((4,3),true)}

def t1704 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1704 : Sem (PHP 5 4) (OrbitCatalog reps) t1704 c1704 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_0321 (by decide +kernel) (by decide +kernel) n89)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n843)
  · exact (sem_grid_rename reps p5_01423 p4_1302 (by decide +kernel) (by decide +kernel) n581)

def c1705 : Clause (Fin 5 × Fin 4) := {((2,2),false),((3,3),true),((4,0),false),((4,3),true)}

def t1705 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1705 : Sem (PHP 5 4) (OrbitCatalog reps) t1705 c1705 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_1023, by decide +kernel⟩
  · decide +kernel

def c1706 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),false),((3,3),true),((4,0),false),((4,3),true)}

def t1706 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1706 : Sem (PHP 5 4) (OrbitCatalog reps) t1706 c1706 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_1023, by decide +kernel⟩
  · decide +kernel

def c1707 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),false),((3,3),true),((4,0),false),((4,3),true)}

def t1707 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1707 : Sem (PHP 5 4) (OrbitCatalog reps) t1707 c1707 := by
  apply sem_subhit (M := {((0,1),true),((2,2),false),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_13024, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1708 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),false),((3,3),true),((4,0),false),((4,3),true)}

def t1708 : List (Fin 5 × Fin 4) := [(2,1)]

theorem n1708 : Sem (PHP 5 4) (OrbitCatalog reps) t1708 c1708 := by
  apply sem_subhit (M := {((2,2),false),((3,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01324, p4_1023, by decide +kernel⟩
  · decide +kernel

def c1709 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,3),true),((4,0),false),((4,3),true)}

def t1709 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1709 : Sem (PHP 5 4) (OrbitCatalog reps) t1709 c1709 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0321 (by decide +kernel) (by decide +kernel) n68)
  · exact (sem_grid_rename reps p5_04123 p4_1032 (by decide +kernel) (by decide +kernel) n835)
  · exact (sem_grid_rename reps p5_04123 p4_1032 (by decide +kernel) (by decide +kernel) n584)

def c1710 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,3),true),((4,0),false),((4,3),true)}

def t1710 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1710 : Sem (PHP 5 4) (OrbitCatalog reps) t1710 c1710 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0321 (by decide +kernel) (by decide +kernel) n82)
  · exact (sem_grid_rename reps p5_34012 p4_1032 (by decide +kernel) (by decide +kernel) n843)
  · exact (sem_grid_rename reps p5_04123 p4_1302 (by decide +kernel) (by decide +kernel) n585)

def c1711 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,3),true),((3,3),true),((4,0),false),((4,3),true)}

def t1711 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1711 : Sem (PHP 5 4) (OrbitCatalog reps) t1711 c1711 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03214, p4_1023, by decide +kernel⟩
  · decide +kernel

def c1712 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,3),true),((3,3),true),((4,0),false),((4,3),true)}

def t1712 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1712 : Sem (PHP 5 4) (OrbitCatalog reps) t1712 c1712 := by
  apply sem_subhit (M := {((1,2),false),((2,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_03214, p4_1023, by decide +kernel⟩
  · decide +kernel

def c1713 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,0),false),((4,3),true)}

def t1713 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1713 : Sem (PHP 5 4) (OrbitCatalog reps) t1713 c1713 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_0321 (by decide +kernel) (by decide +kernel) n69)
  · exact (sem_grid_rename reps p5_40123 p4_1032 (by decide +kernel) (by decide +kernel) n837)
  · exact (sem_grid_rename reps p5_40123 p4_1032 (by decide +kernel) (by decide +kernel) n587)

def c1714 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,3),true),((3,3),true),((4,0),false),((4,3),true)}

def t1714 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1714 : Sem (PHP 5 4) (OrbitCatalog reps) t1714 c1714 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((4,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_23104, p4_1023, by decide +kernel⟩
  · decide +kernel

def c1715 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,2),false),((4,3),true)}

def t1715 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1715 : Sem (PHP 5 4) (OrbitCatalog reps) t1715 c1715 := by
  apply sem_subhit (M := {((2,1),false),((3,2),false),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01432, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1716 : Clause (Fin 5 × Fin 4) := {((3,1),false),((3,2),false),((4,3),true)}

def t1716 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1716 : Sem (PHP 5 4) (OrbitCatalog reps) t1716 c1716 := by
  apply sem_subhit (M := {((3,1),false),((3,2),false),((4,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_01243, p4_0123, by decide +kernel⟩
  · decide +kernel

def c1717 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1717 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1717 : Sem (PHP 5 4) (OrbitCatalog reps) t1717 c1717 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n844)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n846)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n845)

def c1718 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1718 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1718 : Sem (PHP 5 4) (OrbitCatalog reps) t1718 c1718 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02341 p4_3120 (by decide +kernel) (by decide +kernel) n480)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n849)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n844)

def c1719 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1719 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1719 : Sem (PHP 5 4) (OrbitCatalog reps) t1719 c1719 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3120 (by decide +kernel) (by decide +kernel) n489)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n850)
  · exact (sem_grid_rename reps p5_01324 p4_2301 (by decide +kernel) (by decide +kernel) n845)

def c1720 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1720 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1720 : Sem (PHP 5 4) (OrbitCatalog reps) t1720 c1720 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10324 p4_2301 (by decide +kernel) (by decide +kernel) n845)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n851)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n848)

def c1721 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1721 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1721 : Sem (PHP 5 4) (OrbitCatalog reps) t1721 c1721 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20143 p4_1023 (by decide +kernel) (by decide +kernel) n848)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n870)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n869)

def c1722 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1722 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1722 : Sem (PHP 5 4) (OrbitCatalog reps) t1722 c1722 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1723 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1723 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1723 : Sem (PHP 5 4) (OrbitCatalog reps) t1723 c1723 := by
  apply sem_subhit (M := {((1,1),true),((2,2),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_0231, by decide +kernel⟩
  · decide +kernel

def c1724 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,2),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1724 : List (Fin 5 × Fin 4) := [(2,0)]

theorem n1724 : Sem (PHP 5 4) (OrbitCatalog reps) t1724 c1724 := by
  apply sem_subhit (M := {((0,0),true),((2,2),false),((3,0),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_14032, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1725 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1725 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1725 : Sem (PHP 5 4) (OrbitCatalog reps) t1725 c1725 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n164)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n871)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n303)

def c1726 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1726 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1726 : Sem (PHP 5 4) (OrbitCatalog reps) t1726 c1726 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0132 (by decide +kernel) (by decide +kernel) n165)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n872)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n304)

def c1727 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1727 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1727 : Sem (PHP 5 4) (OrbitCatalog reps) t1727 c1727 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0132 (by decide +kernel) (by decide +kernel) n168)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n873)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n305)

def c1728 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1728 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1728 : Sem (PHP 5 4) (OrbitCatalog reps) t1728 c1728 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_14023 p4_0132 (by decide +kernel) (by decide +kernel) n303)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n874)
  · exact (sem_grid_rename reps p5_03412 p4_0132 (by decide +kernel) (by decide +kernel) n368)

def c1729 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1729 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1729 : Sem (PHP 5 4) (OrbitCatalog reps) t1729 c1729 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_14023 p4_0132 (by decide +kernel) (by decide +kernel) n491)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n875)
  · exact (sem_grid_rename reps p5_04312 p4_0132 (by decide +kernel) (by decide +kernel) n677)

def c1730 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1730 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1730 : Sem (PHP 5 4) (OrbitCatalog reps) t1730 c1730 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n165)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n876)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n491)

def c1731 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1731 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1731 : Sem (PHP 5 4) (OrbitCatalog reps) t1731 c1731 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n166)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n877)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n492)

def c1732 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1732 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1732 : Sem (PHP 5 4) (OrbitCatalog reps) t1732 c1732 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0132 (by decide +kernel) (by decide +kernel) n167)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n878)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n493)

def c1733 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1733 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1733 : Sem (PHP 5 4) (OrbitCatalog reps) t1733 c1733 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0132 (by decide +kernel) (by decide +kernel) n169)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n879)
  · exact (sem_grid_rename reps p5_01423 p4_0132 (by decide +kernel) (by decide +kernel) n494)

def c1734 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1734 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1734 : Sem (PHP 5 4) (OrbitCatalog reps) t1734 c1734 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_14023 p4_0132 (by decide +kernel) (by decide +kernel) n304)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n880)
  · exact (sem_grid_rename reps p5_03412 p4_0132 (by decide +kernel) (by decide +kernel) n677)

def c1735 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1735 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1735 : Sem (PHP 5 4) (OrbitCatalog reps) t1735 c1735 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_14023 p4_0132 (by decide +kernel) (by decide +kernel) n492)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n881)
  · exact (sem_grid_rename reps p5_03412 p4_0132 (by decide +kernel) (by decide +kernel) n744)

def c1736 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1736 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1736 : Sem (PHP 5 4) (OrbitCatalog reps) t1736 c1736 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04231 p4_2031 (by decide +kernel) (by decide +kernel) n481)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n882)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n845)

def c1737 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1737 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1737 : Sem (PHP 5 4) (OrbitCatalog reps) t1737 c1737 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_14032 p4_1032 (by decide +kernel) (by decide +kernel) n493)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n883)
  · exact (sem_grid_rename reps p5_02134 p4_0123 (by decide +kernel) (by decide +kernel) n847)

def c1738 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1738 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1738 : Sem (PHP 5 4) (OrbitCatalog reps) t1738 c1738 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12340 p4_3120 (by decide +kernel) (by decide +kernel) n680)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n884)
  · exact (sem_grid_rename reps p5_01243 p4_1023 (by decide +kernel) (by decide +kernel) n848)

def c1739 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1739 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1739 : Sem (PHP 5 4) (OrbitCatalog reps) t1739 c1739 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1740 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1740 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1740 : Sem (PHP 5 4) (OrbitCatalog reps) t1740 c1740 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1741 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1741 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1741 : Sem (PHP 5 4) (OrbitCatalog reps) t1741 c1741 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1742 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1742 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1742 : Sem (PHP 5 4) (OrbitCatalog reps) t1742 c1742 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1743 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,0),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1743 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1743 : Sem (PHP 5 4) (OrbitCatalog reps) t1743 c1743 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1744 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),false),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1744 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1744 : Sem (PHP 5 4) (OrbitCatalog reps) t1744 c1744 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1745 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1745 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1745 : Sem (PHP 5 4) (OrbitCatalog reps) t1745 c1745 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n164)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n885)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n852)

def c1746 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1746 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1746 : Sem (PHP 5 4) (OrbitCatalog reps) t1746 c1746 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n165)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n886)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n853)

def c1747 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1747 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1747 : Sem (PHP 5 4) (OrbitCatalog reps) t1747 c1747 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n166)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n887)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n854)

def c1748 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1748 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1748 : Sem (PHP 5 4) (OrbitCatalog reps) t1748 c1748 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n167)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n888)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n855)

def c1749 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1749 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1749 : Sem (PHP 5 4) (OrbitCatalog reps) t1749 c1749 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n168)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n889)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n856)

def c1750 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1750 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1750 : Sem (PHP 5 4) (OrbitCatalog reps) t1750 c1750 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n169)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n890)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n857)

def c1751 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1751 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1751 : Sem (PHP 5 4) (OrbitCatalog reps) t1751 c1751 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n170)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n891)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n858)

def c1752 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1752 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1752 : Sem (PHP 5 4) (OrbitCatalog reps) t1752 c1752 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0132 (by decide +kernel) (by decide +kernel) n303)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n892)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n859)

def c1753 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1753 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1753 : Sem (PHP 5 4) (OrbitCatalog reps) t1753 c1753 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0132 (by decide +kernel) (by decide +kernel) n304)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n893)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n860)

def c1754 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1754 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1754 : Sem (PHP 5 4) (OrbitCatalog reps) t1754 c1754 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0132 (by decide +kernel) (by decide +kernel) n305)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n894)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n861)

def c1755 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1755 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1755 : Sem (PHP 5 4) (OrbitCatalog reps) t1755 c1755 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0132 (by decide +kernel) (by decide +kernel) n368)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n895)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n862)

def c1756 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1756 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1756 : Sem (PHP 5 4) (OrbitCatalog reps) t1756 c1756 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0132 (by decide +kernel) (by decide +kernel) n491)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n896)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n863)

def c1757 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1757 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1757 : Sem (PHP 5 4) (OrbitCatalog reps) t1757 c1757 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0132 (by decide +kernel) (by decide +kernel) n492)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n897)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n864)

def c1758 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1758 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1758 : Sem (PHP 5 4) (OrbitCatalog reps) t1758 c1758 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0132 (by decide +kernel) (by decide +kernel) n493)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n898)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n865)

def c1759 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1759 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1759 : Sem (PHP 5 4) (OrbitCatalog reps) t1759 c1759 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_0132 (by decide +kernel) (by decide +kernel) n494)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n899)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n866)

def c1760 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1760 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1760 : Sem (PHP 5 4) (OrbitCatalog reps) t1760 c1760 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0132 (by decide +kernel) (by decide +kernel) n677)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n900)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n867)

def c1761 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1761 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1761 : Sem (PHP 5 4) (OrbitCatalog reps) t1761 c1761 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_34012 p4_0132 (by decide +kernel) (by decide +kernel) n744)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n901)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n868)

def c1762 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1762 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1762 : Sem (PHP 5 4) (OrbitCatalog reps) t1762 c1762 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0123 (by decide +kernel) (by decide +kernel) n847)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n902)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n869)

def c1763 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1763 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1763 : Sem (PHP 5 4) (OrbitCatalog reps) t1763 c1763 := by
  apply sem_subhit (M := {((2,0),false),((3,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1764 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1764 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1764 : Sem (PHP 5 4) (OrbitCatalog reps) t1764 c1764 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1765 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1765 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1765 : Sem (PHP 5 4) (OrbitCatalog reps) t1765 c1765 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1766 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1766 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1766 : Sem (PHP 5 4) (OrbitCatalog reps) t1766 c1766 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1767 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1767 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1767 : Sem (PHP 5 4) (OrbitCatalog reps) t1767 c1767 := by
  apply sem_subhit (M := {((1,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03142, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1768 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1768 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1768 : Sem (PHP 5 4) (OrbitCatalog reps) t1768 c1768 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1769 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1769 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1769 : Sem (PHP 5 4) (OrbitCatalog reps) t1769 c1769 := by
  apply sem_subhit (M := {((2,0),false),((3,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1770 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1770 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1770 : Sem (PHP 5 4) (OrbitCatalog reps) t1770 c1770 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1771 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1771 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1771 : Sem (PHP 5 4) (OrbitCatalog reps) t1771 c1771 := by
  apply sem_subhit (M := {((0,1),true),((2,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_13042, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1772 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1772 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1772 : Sem (PHP 5 4) (OrbitCatalog reps) t1772 c1772 := by
  apply sem_subhit (M := {((2,0),false),((3,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01342, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1773 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1773 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1773 : Sem (PHP 5 4) (OrbitCatalog reps) t1773 c1773 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,0),false),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03412, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1774 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1774 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1774 : Sem (PHP 5 4) (OrbitCatalog reps) t1774 c1774 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,0),false),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03412, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1775 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1775 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1775 : Sem (PHP 5 4) (OrbitCatalog reps) t1775 c1775 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1776 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1776 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1776 : Sem (PHP 5 4) (OrbitCatalog reps) t1776 c1776 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1777 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1777 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1777 : Sem (PHP 5 4) (OrbitCatalog reps) t1777 c1777 := by
  apply sem_subhit (M := {((0,2),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1778 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1778 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1778 : Sem (PHP 5 4) (OrbitCatalog reps) t1778 c1778 := by
  apply sem_subhit (M := {((0,2),true),((1,1),true),((1,2),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c1779 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),false),((2,1),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1779 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1779 : Sem (PHP 5 4) (OrbitCatalog reps) t1779 c1779 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34102, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1780 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1780 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1780 : Sem (PHP 5 4) (OrbitCatalog reps) t1780 c1780 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_04123 p4_1230 (by decide +kernel) (by decide +kernel) n165)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n908)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n903)

def c1781 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1781 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1781 : Sem (PHP 5 4) (OrbitCatalog reps) t1781 c1781 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0231 (by decide +kernel) (by decide +kernel) n167)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n909)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n904)

def c1782 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1782 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1782 : Sem (PHP 5 4) (OrbitCatalog reps) t1782 c1782 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n171)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n910)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n905)

def c1783 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1783 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1783 : Sem (PHP 5 4) (OrbitCatalog reps) t1783 c1783 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_43012 p4_1230 (by decide +kernel) (by decide +kernel) n304)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n911)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n906)

def c1784 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1784 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1784 : Sem (PHP 5 4) (OrbitCatalog reps) t1784 c1784 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_42013 p4_0231 (by decide +kernel) (by decide +kernel) n493)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n912)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n907)

def c1785 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1785 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1785 : Sem (PHP 5 4) (OrbitCatalog reps) t1785 c1785 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1786 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1786 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1786 : Sem (PHP 5 4) (OrbitCatalog reps) t1786 c1786 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1787 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),false),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1787 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1787 : Sem (PHP 5 4) (OrbitCatalog reps) t1787 c1787 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1788 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),false),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1788 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1788 : Sem (PHP 5 4) (OrbitCatalog reps) t1788 c1788 := by
  apply sem_subhit (M := {((1,0),false),((2,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_03241, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1789 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1789 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1789 : Sem (PHP 5 4) (OrbitCatalog reps) t1789 c1789 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,0),false),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23401, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1790 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1790 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1790 : Sem (PHP 5 4) (OrbitCatalog reps) t1790 c1790 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_1230 (by decide +kernel) (by decide +kernel) n166)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n914)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n913)

def c1791 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,3),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1791 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1791 : Sem (PHP 5 4) (OrbitCatalog reps) t1791 c1791 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23140, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1792 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1792 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1792 : Sem (PHP 5 4) (OrbitCatalog reps) t1792 c1792 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32014 p4_1320 (by decide +kernel) (by decide +kernel) n483)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n922)
  · exact (sem_grid_rename reps p5_34012 p4_0132 (by decide +kernel) (by decide +kernel) n848)

def c1793 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1793 : List (Fin 5 × Fin 4) := [(1,1)]

theorem n1793 : Sem (PHP 5 4) (OrbitCatalog reps) t1793 c1793 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1794 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1794 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1794 : Sem (PHP 5 4) (OrbitCatalog reps) t1794 c1794 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_32014 p4_0231 (by decide +kernel) (by decide +kernel) n171)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n923)
  · exact (sem_grid_rename reps p5_04231 p4_1032 (by decide +kernel) (by decide +kernel) n516)

def c1795 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1795 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1795 : Sem (PHP 5 4) (OrbitCatalog reps) t1795 c1795 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0231 (by decide +kernel) (by decide +kernel) n168)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n924)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n915)

def c1796 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1796 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1796 : Sem (PHP 5 4) (OrbitCatalog reps) t1796 c1796 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_03124 p4_0231 (by decide +kernel) (by decide +kernel) n169)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n925)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n916)

def c1797 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1797 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1797 : Sem (PHP 5 4) (OrbitCatalog reps) t1797 c1797 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23014 p4_0231 (by decide +kernel) (by decide +kernel) n171)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n926)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n917)

def c1798 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1798 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1798 : Sem (PHP 5 4) (OrbitCatalog reps) t1798 c1798 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n172)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n927)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n918)

def c1799 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1799 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1799 : Sem (PHP 5 4) (OrbitCatalog reps) t1799 c1799 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_42013 p4_0231 (by decide +kernel) (by decide +kernel) n305)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n928)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n919)

def c1800 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1800 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1800 : Sem (PHP 5 4) (OrbitCatalog reps) t1800 c1800 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_42013 p4_0231 (by decide +kernel) (by decide +kernel) n494)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n929)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n920)

def c1801 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1801 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1801 : Sem (PHP 5 4) (OrbitCatalog reps) t1801 c1801 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40231 p4_1032 (by decide +kernel) (by decide +kernel) n516)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n930)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n921)

def c1802 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),false),((1,1),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1802 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1802 : Sem (PHP 5 4) (OrbitCatalog reps) t1802 c1802 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,0),false),((4,1),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23401, p4_3021, by decide +kernel⟩
  · decide +kernel

def c1803 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1803 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1803 : Sem (PHP 5 4) (OrbitCatalog reps) t1803 c1803 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2130, by decide +kernel⟩
  · decide +kernel

def c1804 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1804 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1804 : Sem (PHP 5 4) (OrbitCatalog reps) t1804 c1804 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c1805 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1805 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1805 : Sem (PHP 5 4) (OrbitCatalog reps) t1805 c1805 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2130, by decide +kernel⟩
  · decide +kernel

def c1806 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1806 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1806 : Sem (PHP 5 4) (OrbitCatalog reps) t1806 c1806 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c1807 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,1),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1807 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1807 : Sem (PHP 5 4) (OrbitCatalog reps) t1807 c1807 := by
  apply sem_subhit (M := {((0,0),true),((1,1),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2130, by decide +kernel⟩
  · decide +kernel

def c1808 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,1),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1808 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1808 : Sem (PHP 5 4) (OrbitCatalog reps) t1808 c1808 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2130, by decide +kernel⟩
  · decide +kernel

def c1809 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,1),false),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1809 : List (Fin 5 × Fin 4) := [(1,2)]

theorem n1809 : Sem (PHP 5 4) (OrbitCatalog reps) t1809 c1809 := by
  apply sem_subhit (M := {((0,0),true),((0,2),true),((1,1),false),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34201, p4_3120, by decide +kernel⟩
  · decide +kernel

def c1810 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1810 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1810 : Sem (PHP 5 4) (OrbitCatalog reps) t1810 c1810 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_1230 (by decide +kernel) (by decide +kernel) n169)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n932)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n931)

def c1811 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1811 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1811 : Sem (PHP 5 4) (OrbitCatalog reps) t1811 c1811 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2103, by decide +kernel⟩
  · decide +kernel

def c1812 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1812 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1812 : Sem (PHP 5 4) (OrbitCatalog reps) t1812 c1812 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30124 p4_0231 (by decide +kernel) (by decide +kernel) n170)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n934)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n933)

def c1813 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,3),true)}

def t1813 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1813 : Sem (PHP 5 4) (OrbitCatalog reps) t1813 c1813 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2130, by decide +kernel⟩
  · decide +kernel

def c1814 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,0),false),((3,3),true),((4,1),true),((4,3),true)}

def t1814 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1814 : Sem (PHP 5 4) (OrbitCatalog reps) t1814 c1814 := by
  apply sem_subhit (M := {((2,1),true),((3,0),false),((4,1),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01243, p4_2031, by decide +kernel⟩
  · decide +kernel

def c1815 : Clause (Fin 5 × Fin 4) := {((2,1),false),((3,0),false),((3,3),true),((4,1),true),((4,3),true)}

def t1815 : List (Fin 5 × Fin 4) := [(2,2)]

theorem n1815 : Sem (PHP 5 4) (OrbitCatalog reps) t1815 c1815 := by
  apply sem_subhit (M := {((2,1),false),((3,0),false),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_01423, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1816 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,3),true)}

def t1816 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1816 : Sem (PHP 5 4) (OrbitCatalog reps) t1816 c1816 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_40123 p4_1230 (by decide +kernel) (by decide +kernel) n172)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n936)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n935)

def c1817 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,3),true)}

def t1817 : List (Fin 5 × Fin 4) := [(0,2)]

theorem n1817 : Sem (PHP 5 4) (OrbitCatalog reps) t1817 c1817 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((3,1),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_24130, p4_2013, by decide +kernel⟩
  · decide +kernel

def c1818 : Clause (Fin 5 × Fin 4) := {((4,0),true),((4,1),true),((4,3),true)}

def t1818 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1818 : Sem (PHP 5 4) (OrbitCatalog reps) t1818 c1818 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n173)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n938)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n306)

def c1819 : Clause (Fin 5 × Fin 4) := {((2,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1819 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1819 : Sem (PHP 5 4) (OrbitCatalog reps) t1819 c1819 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01324 p4_0132 (by decide +kernel) (by decide +kernel) n174)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n939)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n307)

def c1820 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1820 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1820 : Sem (PHP 5 4) (OrbitCatalog reps) t1820 c1820 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0132 (by decide +kernel) (by decide +kernel) n175)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n940)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n308)

def c1821 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((4,0),true),((4,1),true),((4,3),true)}

def t1821 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1821 : Sem (PHP 5 4) (OrbitCatalog reps) t1821 c1821 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0132 (by decide +kernel) (by decide +kernel) n176)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n941)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n309)

def c1822 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t1822 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1822 : Sem (PHP 5 4) (OrbitCatalog reps) t1822 c1822 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02314 p4_0132 (by decide +kernel) (by decide +kernel) n178)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n942)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n310)

def c1823 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((4,0),true),((4,1),true),((4,3),true)}

def t1823 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n1823 : Sem (PHP 5 4) (OrbitCatalog reps) t1823 c1823 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12304 p4_0132 (by decide +kernel) (by decide +kernel) n179)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n943)
  · exact (sem_grid_rename reps p5_01243 p4_0132 (by decide +kernel) (by decide +kernel) n311)

#print axioms n1823

end RUPResearch.KernelCoverage

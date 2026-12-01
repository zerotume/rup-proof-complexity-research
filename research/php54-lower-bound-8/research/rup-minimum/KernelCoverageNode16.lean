import KernelCoverageNode15

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c1952 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1952 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1952 : Sem (PHP 5 4) (OrbitCatalog reps) t1952 c1952 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_23401 p4_3120 (by decide +kernel) (by decide +kernel) n516)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1001)
  · exact (sem_grid_rename reps p5_01423 p4_2013 (by decide +kernel) (by decide +kernel) n998)

def c1953 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1953 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1953 : Sem (PHP 5 4) (OrbitCatalog reps) t1953 c1953 := by
  apply sem_subhit (M := {((1,1),false),((2,0),true),((2,3),true),((3,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_04321, p4_2103, by decide +kernel⟩
  · decide +kernel

def c1954 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1954 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1954 : Sem (PHP 5 4) (OrbitCatalog reps) t1954 c1954 := by
  apply sem_subhit (M := {((0,2),true),((1,1),false),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_0132, by decide +kernel⟩
  · decide +kernel

def c1955 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),false),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1955 : List (Fin 5 × Fin 4) := [(1,0)]

theorem n1955 : Sem (PHP 5 4) (OrbitCatalog reps) t1955 c1955 := by
  apply sem_subhit (M := {((0,2),true),((1,1),false),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_23041, p4_0132, by decide +kernel⟩
  · decide +kernel

def c1956 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1956 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1956 : Sem (PHP 5 4) (OrbitCatalog reps) t1956 c1956 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30412 p4_3120 (by decide +kernel) (by decide +kernel) n492)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1003)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1002)

def c1957 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1957 : List (Fin 5 × Fin 4) := [(0,0)]

theorem n1957 : Sem (PHP 5 4) (OrbitCatalog reps) t1957 c1957 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2103, by decide +kernel⟩
  · decide +kernel

def c1958 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1958 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1958 : Sem (PHP 5 4) (OrbitCatalog reps) t1958 c1958 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_30142 p4_1320 (by decide +kernel) (by decide +kernel) n494)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1005)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1004)

def c1959 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,2),true),((4,3),true)}

def t1959 : List (Fin 5 × Fin 4) := [(0,1)]

theorem n1959 : Sem (PHP 5 4) (OrbitCatalog reps) t1959 c1959 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1230, by decide +kernel⟩
  · decide +kernel

def c1960 : Clause (Fin 5 × Fin 4) := {((4,1),true),((4,2),true),((4,3),true)}

def t1960 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1960 : Sem (PHP 5 4) (OrbitCatalog reps) t1960 c1960 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n173)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1018)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1006)

def c1961 : Clause (Fin 5 × Fin 4) := {((3,1),true),((4,1),true),((4,2),true),((4,3),true)}

def t1961 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1961 : Sem (PHP 5 4) (OrbitCatalog reps) t1961 c1961 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n174)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1019)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1007)

def c1962 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((4,1),true),((4,2),true),((4,3),true)}

def t1962 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1962 : Sem (PHP 5 4) (OrbitCatalog reps) t1962 c1962 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n175)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1020)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1008)

def c1963 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((4,1),true),((4,2),true),((4,3),true)}

def t1963 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1963 : Sem (PHP 5 4) (OrbitCatalog reps) t1963 c1963 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n176)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1021)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1009)

def c1964 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((4,1),true),((4,2),true),((4,3),true)}

def t1964 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1964 : Sem (PHP 5 4) (OrbitCatalog reps) t1964 c1964 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n177)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1022)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1010)

def c1965 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1965 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1965 : Sem (PHP 5 4) (OrbitCatalog reps) t1965 c1965 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n178)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1023)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1011)

def c1966 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1966 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1966 : Sem (PHP 5 4) (OrbitCatalog reps) t1966 c1966 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n179)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1024)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1012)

def c1967 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1967 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1967 : Sem (PHP 5 4) (OrbitCatalog reps) t1967 c1967 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n180)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1025)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1013)

def c1968 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1968 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1968 : Sem (PHP 5 4) (OrbitCatalog reps) t1968 c1968 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n181)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1026)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1014)

def c1969 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1969 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1969 : Sem (PHP 5 4) (OrbitCatalog reps) t1969 c1969 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n182)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1027)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1015)

def c1970 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1970 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1970 : Sem (PHP 5 4) (OrbitCatalog reps) t1970 c1970 := by
  apply sem_subhit (M := {((2,1),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01234, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1971 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1971 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1971 : Sem (PHP 5 4) (OrbitCatalog reps) t1971 c1971 := by
  apply sem_subhit (M := {((1,1),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_02134, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1972 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1972 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1972 : Sem (PHP 5 4) (OrbitCatalog reps) t1972 c1972 := by
  apply sem_subhit (M := {((0,1),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_12034, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1973 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1973 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1973 : Sem (PHP 5 4) (OrbitCatalog reps) t1973 c1973 := by
  apply sem_subhit (M := {((1,1),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_02134, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1974 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1974 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1974 : Sem (PHP 5 4) (OrbitCatalog reps) t1974 c1974 := by
  apply sem_subhit (M := {((0,1),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_12034, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1975 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1975 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1975 : Sem (PHP 5 4) (OrbitCatalog reps) t1975 c1975 := by
  apply sem_subhit (M := {((2,1),true),((2,2),true),((3,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01324, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1976 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1976 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1976 : Sem (PHP 5 4) (OrbitCatalog reps) t1976 c1976 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1977 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1977 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1977 : Sem (PHP 5 4) (OrbitCatalog reps) t1977 c1977 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1978 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1978 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1978 : Sem (PHP 5 4) (OrbitCatalog reps) t1978 c1978 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1979 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1979 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1979 : Sem (PHP 5 4) (OrbitCatalog reps) t1979 c1979 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03214, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1980 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1980 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1980 : Sem (PHP 5 4) (OrbitCatalog reps) t1980 c1980 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1981 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,2),true),((4,1),true),((4,2),true),((4,3),true)}

def t1981 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1981 : Sem (PHP 5 4) (OrbitCatalog reps) t1981 c1981 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23104, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1982 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1982 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1982 : Sem (PHP 5 4) (OrbitCatalog reps) t1982 c1982 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n195)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1028)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1016)

def c1983 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1983 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1983 : Sem (PHP 5 4) (OrbitCatalog reps) t1983 c1983 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c1983 ((0,0),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,0),false),((4,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c1984 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1984 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1984 : Sem (PHP 5 4) (OrbitCatalog reps) t1984 c1984 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n196)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1029)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1017)

def c1985 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1985 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1985 : Sem (PHP 5 4) (OrbitCatalog reps) t1985 c1985 := by
  apply sem_redundant (l := ((3,3),true)) (by decide +kernel)
  exact php_redundant_trace c1985 ((3,3),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,3),true)),({((0,3),false),((2,3),false)},((0,3),false)),({((2,3),false),((3,3),false)},((3,3),false))] (by decide +kernel) (by decide +kernel)

def c1986 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1986 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1986 : Sem (PHP 5 4) (OrbitCatalog reps) t1986 c1986 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c1986 ((1,0),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true)),({((1,0),false),((4,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c1987 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1987 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1987 : Sem (PHP 5 4) (OrbitCatalog reps) t1987 c1987 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1988 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1988 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1988 : Sem (PHP 5 4) (OrbitCatalog reps) t1988 c1988 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1989 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1989 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1989 : Sem (PHP 5 4) (OrbitCatalog reps) t1989 c1989 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1990 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1990 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1990 : Sem (PHP 5 4) (OrbitCatalog reps) t1990 c1990 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1991 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1991 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1991 : Sem (PHP 5 4) (OrbitCatalog reps) t1991 c1991 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03214, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1992 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1992 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1992 : Sem (PHP 5 4) (OrbitCatalog reps) t1992 c1992 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03214, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1993 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1993 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1993 : Sem (PHP 5 4) (OrbitCatalog reps) t1993 c1993 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1994 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1994 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1994 : Sem (PHP 5 4) (OrbitCatalog reps) t1994 c1994 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23104, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1995 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1995 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1995 : Sem (PHP 5 4) (OrbitCatalog reps) t1995 c1995 := by
  apply sem_redundant (l := ((2,3),true)) (by decide +kernel)
  exact php_redundant_trace c1995 ((2,3),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((1,3),false),((2,3),false)},((2,3),false))] (by decide +kernel) (by decide +kernel)

def c1996 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1996 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1996 : Sem (PHP 5 4) (OrbitCatalog reps) t1996 c1996 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c1996 ((0,0),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((0,0),false),((4,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c1997 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1997 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1997 : Sem (PHP 5 4) (OrbitCatalog reps) t1997 c1997 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1998 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1998 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1998 : Sem (PHP 5 4) (OrbitCatalog reps) t1998 c1998 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23104, p4_0321, by decide +kernel⟩
  · decide +kernel

def c1999 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,3),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t1999 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n1999 : Sem (PHP 5 4) (OrbitCatalog reps) t1999 c1999 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c1999 ((1,3),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c2000 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2000 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2000 : Sem (PHP 5 4) (OrbitCatalog reps) t2000 c2000 := by
  apply sem_redundant (l := ((3,0),true)) (by decide +kernel)
  exact php_redundant_trace c2000 ((3,0),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true)),({((1,0),false),((4,0),false)},((1,0),false)),({((3,0),false),((4,0),false)},((3,0),false))] (by decide +kernel) (by decide +kernel)

def c2001 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2001 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2001 : Sem (PHP 5 4) (OrbitCatalog reps) t2001 c2001 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2002 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,0),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2002 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2002 : Sem (PHP 5 4) (OrbitCatalog reps) t2002 c2002 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2003 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2003 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2003 : Sem (PHP 5 4) (OrbitCatalog reps) t2003 c2003 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c2003 ((0,0),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true)),({((1,0),false),((4,0),false)},((1,0),false)),({((2,0),false),((4,0),false)},((2,0),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,3),true)),({((0,0),false),((4,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c2004 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2004 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2004 : Sem (PHP 5 4) (OrbitCatalog reps) t2004 c2004 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2005 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2005 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2005 : Sem (PHP 5 4) (OrbitCatalog reps) t2005 c2005 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c2005 ((2,0),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true)),({((1,0),false),((4,0),false)},((1,0),false)),({((2,0),false),((4,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c2006 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2006 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2006 : Sem (PHP 5 4) (OrbitCatalog reps) t2006 c2006 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2007 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2007 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2007 : Sem (PHP 5 4) (OrbitCatalog reps) t2007 c2007 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23104, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2008 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2008 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2008 : Sem (PHP 5 4) (OrbitCatalog reps) t2008 c2008 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c2008 ((1,3),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true)),({((1,0),false),((4,0),false)},((1,0),false)),({((0,0),false),((4,0),false)},((0,0),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c2009 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true),((3,0),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2009 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2009 : Sem (PHP 5 4) (OrbitCatalog reps) t2009 c2009 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c2009 ((1,0),true) [({((4,0),true),((4,1),true),((4,2),true),((4,3),true)},((4,0),true)),({((1,0),false),((4,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c2010 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2010 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2010 : Sem (PHP 5 4) (OrbitCatalog reps) t2010 c2010 := by
  apply sem_subhit (M := {((2,1),true),((2,2),true),((3,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01324, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2011 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2011 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2011 : Sem (PHP 5 4) (OrbitCatalog reps) t2011 c2011 := by
  apply sem_subhit (M := {((2,1),true),((2,2),true),((3,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01324, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2012 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2012 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2012 : Sem (PHP 5 4) (OrbitCatalog reps) t2012 c2012 := by
  apply sem_subhit (M := {((2,1),true),((2,2),true),((3,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01324, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2013 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2013 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2013 : Sem (PHP 5 4) (OrbitCatalog reps) t2013 c2013 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2014 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2014 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2014 : Sem (PHP 5 4) (OrbitCatalog reps) t2014 c2014 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2015 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2015 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2015 : Sem (PHP 5 4) (OrbitCatalog reps) t2015 c2015 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2016 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2016 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2016 : Sem (PHP 5 4) (OrbitCatalog reps) t2016 c2016 := by
  apply sem_subhit (M := {((1,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2017 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2017 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2017 : Sem (PHP 5 4) (OrbitCatalog reps) t2017 c2017 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2018 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2018 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2018 : Sem (PHP 5 4) (OrbitCatalog reps) t2018 c2018 := by
  apply sem_subhit (M := {((1,2),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_0312, by decide +kernel⟩
  · decide +kernel

def c2019 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2019 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2019 : Sem (PHP 5 4) (OrbitCatalog reps) t2019 c2019 := by
  apply sem_subhit (M := {((1,2),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_0312, by decide +kernel⟩
  · decide +kernel

def c2020 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2020 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2020 : Sem (PHP 5 4) (OrbitCatalog reps) t2020 c2020 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2021 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2021 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2021 : Sem (PHP 5 4) (OrbitCatalog reps) t2021 c2021 := by
  apply sem_subhit (M := {((0,1),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2022 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2022 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2022 : Sem (PHP 5 4) (OrbitCatalog reps) t2022 c2022 := by
  apply sem_subhit (M := {((0,2),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0312, by decide +kernel⟩
  · decide +kernel

def c2023 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2023 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2023 : Sem (PHP 5 4) (OrbitCatalog reps) t2023 c2023 := by
  apply sem_subhit (M := {((1,2),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03124, p4_0312, by decide +kernel⟩
  · decide +kernel

def c2024 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2024 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2024 : Sem (PHP 5 4) (OrbitCatalog reps) t2024 c2024 := by
  apply sem_subhit (M := {((0,2),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0312, by decide +kernel⟩
  · decide +kernel

def c2025 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2025 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2025 : Sem (PHP 5 4) (OrbitCatalog reps) t2025 c2025 := by
  apply sem_subhit (M := {((0,2),true),((2,1),true),((2,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_13024, p4_0312, by decide +kernel⟩
  · decide +kernel

def c2026 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2026 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2026 : Sem (PHP 5 4) (OrbitCatalog reps) t2026 c2026 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03214, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2027 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2027 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2027 : Sem (PHP 5 4) (OrbitCatalog reps) t2027 c2027 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03214, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2028 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2028 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2028 : Sem (PHP 5 4) (OrbitCatalog reps) t2028 c2028 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2029 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2029 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2029 : Sem (PHP 5 4) (OrbitCatalog reps) t2029 c2029 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2030 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2030 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2030 : Sem (PHP 5 4) (OrbitCatalog reps) t2030 c2030 := by
  apply sem_subhit (M := {((0,2),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0312, by decide +kernel⟩
  · decide +kernel

def c2031 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2031 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2031 : Sem (PHP 5 4) (OrbitCatalog reps) t2031 c2031 := by
  apply sem_subhit (M := {((0,2),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0312, by decide +kernel⟩
  · decide +kernel

def c2032 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2032 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2032 : Sem (PHP 5 4) (OrbitCatalog reps) t2032 c2032 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23104, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2033 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2033 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2033 : Sem (PHP 5 4) (OrbitCatalog reps) t2033 c2033 := by
  apply sem_subhit (M := {((0,2),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0312, by decide +kernel⟩
  · decide +kernel

def c2034 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2034 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2034 : Sem (PHP 5 4) (OrbitCatalog reps) t2034 c2034 := by
  apply sem_subhit (M := {((0,2),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0312, by decide +kernel⟩
  · decide +kernel

def c2035 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2035 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2035 : Sem (PHP 5 4) (OrbitCatalog reps) t2035 c2035 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23104, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2036 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2036 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2036 : Sem (PHP 5 4) (OrbitCatalog reps) t2036 c2036 := by
  apply sem_subhit (M := {((0,2),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0312, by decide +kernel⟩
  · decide +kernel

def c2037 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,1),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2037 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2037 : Sem (PHP 5 4) (OrbitCatalog reps) t2037 c2037 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23104, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2038 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2038 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2038 : Sem (PHP 5 4) (OrbitCatalog reps) t2038 c2038 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03214, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2039 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2039 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2039 : Sem (PHP 5 4) (OrbitCatalog reps) t2039 c2039 := by
  apply sem_subhit (M := {((1,1),true),((1,2),true),((2,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_03214, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2040 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2040 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2040 : Sem (PHP 5 4) (OrbitCatalog reps) t2040 c2040 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2041 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2041 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2041 : Sem (PHP 5 4) (OrbitCatalog reps) t2041 c2041 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23014, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2042 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2042 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2042 : Sem (PHP 5 4) (OrbitCatalog reps) t2042 c2042 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_23104, p4_0321, by decide +kernel⟩
  · decide +kernel

def c2043 : Clause (Fin 5 × Fin 4) := {((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}

def t2043 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2043 : Sem (PHP 5 4) (OrbitCatalog reps) t2043 c2043 := by
  apply sem_subhit (M := {((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)})
  · exact ⟨{((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_01234, p4_0123, by decide +kernel⟩
  · decide +kernel

def c2044 : Clause (Fin 5 × Fin 4) := {((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2044 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2044 : Sem (PHP 5 4) (OrbitCatalog reps) t2044 c2044 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n206)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1030)
  · exact (sem_grid_rename reps p5_01243 p4_3201 (by decide +kernel) (by decide +kernel) n955)

def c2045 : Clause (Fin 5 × Fin 4) := {((2,0),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2045 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2045 : Sem (PHP 5 4) (OrbitCatalog reps) t2045 c2045 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c2045 ((2,0),true) [({((2,1),false),((4,1),false)},((2,1),false)),({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((2,0),false),((3,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c2046 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2046 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2046 : Sem (PHP 5 4) (OrbitCatalog reps) t2046 c2046 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c2046 ((1,0),true) [({((2,1),false),((4,1),false)},((2,1),false)),({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((3,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c2047 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2047 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2047 : Sem (PHP 5 4) (OrbitCatalog reps) t2047 c2047 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c2047 ((0,0),true) [({((2,1),false),((4,1),false)},((2,1),false)),({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((0,0),false),((3,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c2048 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2048 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2048 : Sem (PHP 5 4) (OrbitCatalog reps) t2048 c2048 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2049 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2049 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2049 : Sem (PHP 5 4) (OrbitCatalog reps) t2049 c2049 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2050 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2050 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2050 : Sem (PHP 5 4) (OrbitCatalog reps) t2050 c2050 := by
  apply sem_subhit (M := {((2,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_01234, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2051 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2051 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2051 : Sem (PHP 5 4) (OrbitCatalog reps) t2051 c2051 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2052 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2052 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2052 : Sem (PHP 5 4) (OrbitCatalog reps) t2052 c2052 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2053 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2053 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2053 : Sem (PHP 5 4) (OrbitCatalog reps) t2053 c2053 := by
  apply sem_subhit (M := {((0,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2054 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2054 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2054 : Sem (PHP 5 4) (OrbitCatalog reps) t2054 c2054 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2055 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2055 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2055 : Sem (PHP 5 4) (OrbitCatalog reps) t2055 c2055 := by
  apply sem_subhit (M := {((1,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_02134, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2056 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2056 : List (Fin 5 × Fin 4) := [(3,0)]

theorem n2056 : Sem (PHP 5 4) (OrbitCatalog reps) t2056 c2056 := by
  apply sem_subhit (M := {((0,2),true),((3,2),true),((3,3),true),((4,1),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_12034, p4_0132, by decide +kernel⟩
  · decide +kernel

def c2057 : Clause (Fin 5 × Fin 4) := {((4,0),false),((4,1),false),((4,2),true),((4,3),true)}

def t2057 : List (Fin 5 × Fin 4) := [(3,2)]

theorem n2057 : Sem (PHP 5 4) (OrbitCatalog reps) t2057 c2057 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1031)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1036)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1032)

def c2058 : Clause (Fin 5 × Fin 4) := {((4,1),false),((4,2),true),((4,3),true)}

def t2058 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2058 : Sem (PHP 5 4) (OrbitCatalog reps) t2058 c2058 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n197)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1031)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n1018)

def c2059 : Clause (Fin 5 × Fin 4) := {((3,2),true),((4,1),false),((4,2),true),((4,3),true)}

def t2059 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2059 : Sem (PHP 5 4) (OrbitCatalog reps) t2059 c2059 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n198)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1032)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1019)

def c2060 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,2),true),((4,1),false),((4,2),true),((4,3),true)}

def t2060 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2060 : Sem (PHP 5 4) (OrbitCatalog reps) t2060 c2060 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n199)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1033)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1020)

def c2061 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,2),true),((4,1),false),((4,2),true),((4,3),true)}

def t2061 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2061 : Sem (PHP 5 4) (OrbitCatalog reps) t2061 c2061 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n200)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1034)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1021)

def c2062 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,2),true),((4,1),false),((4,2),true),((4,3),true)}

def t2062 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2062 : Sem (PHP 5 4) (OrbitCatalog reps) t2062 c2062 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n201)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1035)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n1022)

def c2063 : Clause (Fin 5 × Fin 4) := {((2,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2063 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2063 : Sem (PHP 5 4) (OrbitCatalog reps) t2063 c2063 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n202)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1037)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1023)

def c2064 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2064 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2064 : Sem (PHP 5 4) (OrbitCatalog reps) t2064 c2064 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c2064 ((1,1),true) [({((2,1),false),((4,1),false)},((2,1),false)),({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c2065 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2065 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2065 : Sem (PHP 5 4) (OrbitCatalog reps) t2065 c2065 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c2065 ((1,1),true) [({((2,1),false),((4,1),false)},((2,1),false)),({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c2066 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2066 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2066 : Sem (PHP 5 4) (OrbitCatalog reps) t2066 c2066 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n203)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1038)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1024)

def c2067 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2067 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2067 : Sem (PHP 5 4) (OrbitCatalog reps) t2067 c2067 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c2067 ((0,1),true) [({((2,1),false),((4,1),false)},((2,1),false)),({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c2068 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2068 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2068 : Sem (PHP 5 4) (OrbitCatalog reps) t2068 c2068 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n204)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1039)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1025)

def c2069 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,3),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2069 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2069 : Sem (PHP 5 4) (OrbitCatalog reps) t2069 c2069 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n205)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1040)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1026)

def c2070 : Clause (Fin 5 × Fin 4) := {((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2070 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2070 : Sem (PHP 5 4) (OrbitCatalog reps) t2070 c2070 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n206)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n1041)
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n1027)

def c2071 : Clause (Fin 5 × Fin 4) := {((2,1),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2071 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2071 : Sem (PHP 5 4) (OrbitCatalog reps) t2071 c2071 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c2071 ((2,1),true) [({((2,1),false),((4,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c2072 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,1),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2072 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2072 : Sem (PHP 5 4) (OrbitCatalog reps) t2072 c2072 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c2072 ((1,0),true) [({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((3,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c2073 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2073 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2073 : Sem (PHP 5 4) (OrbitCatalog reps) t2073 c2073 := by
  apply sem_redundant (l := ((1,1),true)) (by decide +kernel)
  exact php_redundant_trace c2073 ((1,1),true) [({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false))] (by decide +kernel) (by decide +kernel)

def c2074 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,1),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2074 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2074 : Sem (PHP 5 4) (OrbitCatalog reps) t2074 c2074 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c2074 ((0,0),true) [({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((2,0),false),((3,0),false)},((2,0),false)),({((0,0),false),((3,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c2075 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2075 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2075 : Sem (PHP 5 4) (OrbitCatalog reps) t2075 c2075 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c2075 ((0,1),true) [({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c2076 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2076 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2076 : Sem (PHP 5 4) (OrbitCatalog reps) t2076 c2076 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c2076 ((2,0),true) [({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((1,1),false),((4,1),false)},((1,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((2,0),false),((3,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c2077 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2077 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2077 : Sem (PHP 5 4) (OrbitCatalog reps) t2077 c2077 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c2077 ((0,0),true) [({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((0,0),false),((3,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c2078 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2078 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2078 : Sem (PHP 5 4) (OrbitCatalog reps) t2078 c2078 := by
  apply sem_redundant (l := ((1,0),true)) (by decide +kernel)
  exact php_redundant_trace c2078 ((1,0),true) [({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false)),({((3,0),true),((3,1),true),((3,2),true),((3,3),true)},((3,0),true)),({((0,0),false),((3,0),false)},((0,0),false)),({((3,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((3,0),false)},((1,0),false))] (by decide +kernel) (by decide +kernel)

def c2079 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((3,2),true),((3,3),true),((4,1),false),((4,2),true),((4,3),true)}

def t2079 : List (Fin 5 × Fin 4) := [(4,0)]

theorem n2079 : Sem (PHP 5 4) (OrbitCatalog reps) t2079 c2079 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c2079 ((0,1),true) [({((3,1),false),((4,1),false)},((3,1),false)),({((0,1),false),((4,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

#print axioms n2079

end RUPResearch.KernelCoverage

import KernelCoverageNode37

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def c4768 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true)}

def t4768 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4768 : Sem (PHP 5 4) (OrbitCatalog reps) t4768 c4768 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4585)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4630)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4623)

def c4769 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true)}

def t4769 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4769 : Sem (PHP 5 4) (OrbitCatalog reps) t4769 c4769 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4586)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4631)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4624)

def c4770 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((2,2),true)}

def t4770 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4770 : Sem (PHP 5 4) (OrbitCatalog reps) t4770 c4770 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4588)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4632)
  · exact (sem_grid_rename reps p5_02134 p4_2103 (by decide +kernel) (by decide +kernel) n4610)

def c4771 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((2,2),true)}

def t4771 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4771 : Sem (PHP 5 4) (OrbitCatalog reps) t4771 c4771 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4589)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4633)
  · exact (sem_grid_rename reps p5_02134 p4_2103 (by decide +kernel) (by decide +kernel) n4611)

def c4772 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),true)}

def t4772 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4772 : Sem (PHP 5 4) (OrbitCatalog reps) t4772 c4772 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4587)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4634)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4625)

def c4773 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,1),false),((2,2),true)}

def t4773 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4773 : Sem (PHP 5 4) (OrbitCatalog reps) t4773 c4773 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4588)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4635)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4626)

def c4774 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,1),false),((2,2),true)}

def t4774 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4774 : Sem (PHP 5 4) (OrbitCatalog reps) t4774 c4774 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4589)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4636)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4627)

def c4775 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),false)}

def t4775 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4775 : Sem (PHP 5 4) (OrbitCatalog reps) t4775 c4775 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4590)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4637)
  · exact (sem_grid_rename reps p5_20134 p4_2013 (by decide +kernel) (by decide +kernel) n4599)

def c4776 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,2),false)}

def t4776 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4776 : Sem (PHP 5 4) (OrbitCatalog reps) t4776 c4776 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4590)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4638)
  · exact (sem_grid_rename reps p5_02134 p4_2013 (by decide +kernel) (by decide +kernel) n4615)

def c4777 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,2),false)}

def t4777 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4777 : Sem (PHP 5 4) (OrbitCatalog reps) t4777 c4777 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4591)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n4638)
  · exact (sem_grid_rename reps p5_02134 p4_0213 (by decide +kernel) (by decide +kernel) n4600)

def c4778 : Clause (Fin 5 × Fin 4) := {((2,1),false),((2,2),false)}

def t4778 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4778 : Sem (PHP 5 4) (OrbitCatalog reps) t4778 c4778 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4591)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4639)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4634)

def c4779 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,3),true)}

def t4779 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4779 : Sem (PHP 5 4) (OrbitCatalog reps) t4779 c4779 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4592)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4641)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4640)

def c4780 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,3),true)}

def t4780 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4780 : Sem (PHP 5 4) (OrbitCatalog reps) t4780 c4780 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4593)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4642)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4641)

def c4781 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,3),true)}

def t4781 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4781 : Sem (PHP 5 4) (OrbitCatalog reps) t4781 c4781 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4594)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4644)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4640)

def c4782 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,3),true)}

def t4782 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4782 : Sem (PHP 5 4) (OrbitCatalog reps) t4782 c4782 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4595)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4645)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4643)

def c4783 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,2),true),((2,3),true)}

def t4783 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4783 : Sem (PHP 5 4) (OrbitCatalog reps) t4783 c4783 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4597)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4646)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4641)

def c4784 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),true),((2,3),true)}

def t4784 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4784 : Sem (PHP 5 4) (OrbitCatalog reps) t4784 c4784 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4593)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4646)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4644)

def c4785 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,3),true)}

def t4785 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4785 : Sem (PHP 5 4) (OrbitCatalog reps) t4785 c4785 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4594)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4650)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4647)

def c4786 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,3),true)}

def t4786 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4786 : Sem (PHP 5 4) (OrbitCatalog reps) t4786 c4786 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4595)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4651)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4648)

def c4787 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,3),true)}

def t4787 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4787 : Sem (PHP 5 4) (OrbitCatalog reps) t4787 c4787 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4596)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4652)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4649)

def c4788 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,3),true)}

def t4788 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4788 : Sem (PHP 5 4) (OrbitCatalog reps) t4788 c4788 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4598)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4653)
  · exact (sem_grid_rename reps p5_10234 p4_2103 (by decide +kernel) (by decide +kernel) n4645)

def c4789 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),true),((2,3),true)}

def t4789 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4789 : Sem (PHP 5 4) (OrbitCatalog reps) t4789 c4789 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4597)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4654)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4650)

def c4790 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((1,2),true),((2,3),true)}

def t4790 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4790 : Sem (PHP 5 4) (OrbitCatalog reps) t4790 c4790 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4598)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4655)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4651)

def c4791 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),false),((2,3),true)}

def t4791 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4791 : Sem (PHP 5 4) (OrbitCatalog reps) t4791 c4791 := by
  apply sem_subhit (M := {((0,1),false),((1,2),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4792 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),false),((2,3),true)}

def t4792 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4792 : Sem (PHP 5 4) (OrbitCatalog reps) t4792 c4792 := by
  apply sem_subhit (M := {((1,1),false),((1,2),false),((2,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4793 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,3),true),((2,3),true)}

def t4793 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4793 : Sem (PHP 5 4) (OrbitCatalog reps) t4793 c4793 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4601)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4657)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4656)

def c4794 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),true),((1,3),true),((2,3),true)}

def t4794 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4794 : Sem (PHP 5 4) (OrbitCatalog reps) t4794 c4794 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4602)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4658)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4657)

def c4795 : Clause (Fin 5 × Fin 4) := {((0,1),false),((0,2),false),((1,3),true),((2,3),true)}

def t4795 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4795 : Sem (PHP 5 4) (OrbitCatalog reps) t4795 c4795 := by
  apply sem_subhit (M := {((0,1),false),((0,2),false),((1,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_23410, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4796 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,3),true)}

def t4796 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4796 : Sem (PHP 5 4) (OrbitCatalog reps) t4796 c4796 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4604)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4660)
  · exact (sem_grid_rename reps p5_20134 p4_0312 (by decide +kernel) (by decide +kernel) n4643)

def c4797 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true)}

def t4797 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4797 : Sem (PHP 5 4) (OrbitCatalog reps) t4797 c4797 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4605)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4661)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4659)

def c4798 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4798 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4798 : Sem (PHP 5 4) (OrbitCatalog reps) t4798 c4798 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4662)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4664)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4663)

def c4799 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4799 : List (Fin 5 × Fin 4) := [(0,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4799 : Sem (PHP 5 4) (OrbitCatalog reps) t4799 c4799 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_1032 (by decide +kernel) (by decide +kernel) n4663)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4666)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4665)

def c4800 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,0),true),((2,3),true)}

def t4800 : List (Fin 5 × Fin 4) := [(1,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4800 : Sem (PHP 5 4) (OrbitCatalog reps) t4800 c4800 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4667)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4673)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4672)

def c4801 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),true),((2,3),true)}

def t4801 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4801 : Sem (PHP 5 4) (OrbitCatalog reps) t4801 c4801 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0321 (by decide +kernel) (by decide +kernel) n4594)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4674)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4662)

def c4802 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),true),((2,0),true),((2,3),true)}

def t4802 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4802 : Sem (PHP 5 4) (OrbitCatalog reps) t4802 c4802 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0321 (by decide +kernel) (by decide +kernel) n4595)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4675)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4663)

def c4803 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),true),((2,3),true)}

def t4803 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4803 : Sem (PHP 5 4) (OrbitCatalog reps) t4803 c4803 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0321 (by decide +kernel) (by decide +kernel) n4601)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4676)
  · exact (sem_grid_rename reps p5_02134 p4_1302 (by decide +kernel) (by decide +kernel) n4663)

def c4804 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),true),((2,0),true),((2,3),true)}

def t4804 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4804 : Sem (PHP 5 4) (OrbitCatalog reps) t4804 c4804 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0312 (by decide +kernel) (by decide +kernel) n4606)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4677)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4665)

def c4805 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,2),true),((2,0),true),((2,3),true)}

def t4805 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4805 : Sem (PHP 5 4) (OrbitCatalog reps) t4805 c4805 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_1302 (by decide +kernel) (by decide +kernel) n4663)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4678)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4667)

def c4806 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),true),((2,0),true),((2,3),true)}

def t4806 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4806 : Sem (PHP 5 4) (OrbitCatalog reps) t4806 c4806 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4604)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4679)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4668)

def c4807 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true)}

def t4807 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4807 : Sem (PHP 5 4) (OrbitCatalog reps) t4807 c4807 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4605)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4680)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4669)

def c4808 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true)}

def t4808 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4808 : Sem (PHP 5 4) (OrbitCatalog reps) t4808 c4808 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4606)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4681)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4670)

def c4809 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true)}

def t4809 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4809 : Sem (PHP 5 4) (OrbitCatalog reps) t4809 c4809 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4607)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4682)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4671)

def c4810 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,2),true),((2,0),true),((2,3),true)}

def t4810 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4810 : Sem (PHP 5 4) (OrbitCatalog reps) t4810 c4810 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4665)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4683)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4672)

def c4811 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),true),((2,3),true)}

def t4811 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4811 : Sem (PHP 5 4) (OrbitCatalog reps) t4811 c4811 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4608)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4684)
  · exact (sem_grid_rename reps p5_20134 p4_0312 (by decide +kernel) (by decide +kernel) n4644)

def c4812 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,0),true),((2,3),true)}

def t4812 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4812 : Sem (PHP 5 4) (OrbitCatalog reps) t4812 c4812 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4812 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,1),true)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4813 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),false),((2,0),true),((2,3),true)}

def t4813 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4813 : Sem (PHP 5 4) (OrbitCatalog reps) t4813 c4813 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4610)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4685)
  · exact (sem_grid_rename reps p5_20134 p4_0312 (by decide +kernel) (by decide +kernel) n4645)

def c4814 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),true),((2,3),true)}

def t4814 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4814 : Sem (PHP 5 4) (OrbitCatalog reps) t4814 c4814 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4608)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4686)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4674)

def c4815 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)}

def t4815 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4815 : Sem (PHP 5 4) (OrbitCatalog reps) t4815 c4815 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c4816 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,0),true),((2,3),true)}

def t4816 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4816 : Sem (PHP 5 4) (OrbitCatalog reps) t4816 c4816 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4816 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,1),true)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4817 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,2),false),((2,0),true),((2,3),true)}

def t4817 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4817 : Sem (PHP 5 4) (OrbitCatalog reps) t4817 c4817 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c4818 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,2),false),((2,0),true),((2,3),true)}

def t4818 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4818 : Sem (PHP 5 4) (OrbitCatalog reps) t4818 c4818 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c4818 ((0,1),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,1),true)),({((0,1),false),((2,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c4819 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,2),false),((2,0),true),((2,3),true)}

def t4819 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4819 : Sem (PHP 5 4) (OrbitCatalog reps) t4819 c4819 := by
  apply sem_subhit (M := {((0,2),false),((1,2),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4820 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,2),false),((2,0),true),((2,3),true)}

def t4820 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4820 : Sem (PHP 5 4) (OrbitCatalog reps) t4820 c4820 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4610)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4687)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4679)

def c4821 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,2),false),((2,0),true),((2,3),true)}

def t4821 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4821 : Sem (PHP 5 4) (OrbitCatalog reps) t4821 c4821 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c4822 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,2),false),((2,0),true),((2,3),true)}

def t4822 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4822 : Sem (PHP 5 4) (OrbitCatalog reps) t4822 c4822 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4822 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,1),true)),({((0,1),false),((2,1),false)},((0,1),false)),({((1,1),false),((2,1),false)},((1,1),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4823 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,2),false),((2,0),true),((2,3),true)}

def t4823 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4823 : Sem (PHP 5 4) (OrbitCatalog reps) t4823 c4823 := by
  apply sem_subhit (M := {((0,0),true),((1,2),false),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_1230, by decide +kernel⟩
  · decide +kernel

def c4824 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,0),true),((1,2),false),((2,0),true),((2,3),true)}

def t4824 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4824 : Sem (PHP 5 4) (OrbitCatalog reps) t4824 c4824 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c4824 ((0,1),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,1),true)),({((0,1),false),((2,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c4825 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,3),true),((2,0),true),((2,3),true)}

def t4825 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4825 : Sem (PHP 5 4) (OrbitCatalog reps) t4825 c4825 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0321 (by decide +kernel) (by decide +kernel) n4606)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4689)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4688)

def c4826 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,3),true),((2,0),true),((2,3),true)}

def t4826 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4826 : Sem (PHP 5 4) (OrbitCatalog reps) t4826 c4826 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((2,0),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_1203, by decide +kernel⟩
  · decide +kernel

def c4827 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t4827 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4827 : Sem (PHP 5 4) (OrbitCatalog reps) t4827 c4827 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0321 (by decide +kernel) (by decide +kernel) n4596)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4691)
  · exact (sem_grid_rename reps p5_20134 p4_1032 (by decide +kernel) (by decide +kernel) n4667)

def c4828 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),true),((1,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t4828 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4828 : Sem (PHP 5 4) (OrbitCatalog reps) t4828 c4828 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0321 (by decide +kernel) (by decide +kernel) n4607)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4692)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4690)

def c4829 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t4829 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4829 : Sem (PHP 5 4) (OrbitCatalog reps) t4829 c4829 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1230, by decide +kernel⟩
  · decide +kernel

def c4830 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,2),false),((1,0),true),((1,3),true),((2,0),true),((2,3),true)}

def t4830 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4830 : Sem (PHP 5 4) (OrbitCatalog reps) t4830 c4830 := by
  apply sem_subhit (M := {((0,2),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_1230, by decide +kernel⟩
  · decide +kernel

def c4831 : Clause (Fin 5 × Fin 4) := {((1,2),true),((2,0),false),((2,3),true)}

def t4831 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4831 : Sem (PHP 5 4) (OrbitCatalog reps) t4831 c4831 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_02134 p4_0321 (by decide +kernel) (by decide +kernel) n4597)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4693)
  · exact (sem_grid_rename reps p5_02134 p4_1032 (by decide +kernel) (by decide +kernel) n4674)

def c4832 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),true),((2,0),false),((2,3),true)}

def t4832 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4832 : Sem (PHP 5 4) (OrbitCatalog reps) t4832 c4832 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_12034 p4_0321 (by decide +kernel) (by decide +kernel) n4602)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4694)
  · exact (sem_grid_rename reps p5_02134 p4_1302 (by decide +kernel) (by decide +kernel) n4675)

def c4833 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),false),((2,3),true)}

def t4833 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4833 : Sem (PHP 5 4) (OrbitCatalog reps) t4833 c4833 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4615)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4695)
  · exact (sem_grid_rename reps p5_20134 p4_0312 (by decide +kernel) (by decide +kernel) n4646)

def c4834 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,0),false),((2,3),true)}

def t4834 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4834 : Sem (PHP 5 4) (OrbitCatalog reps) t4834 c4834 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4834 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,0),false),((2,0),false)},((0,0),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4835 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),false),((2,0),false),((2,3),true)}

def t4835 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4835 : Sem (PHP 5 4) (OrbitCatalog reps) t4835 c4835 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4693)
  · exact (sem_grid_rename reps p5_10234 p4_0213 (by decide +kernel) (by decide +kernel) n4696)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4694)

def c4836 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((1,2),false),((2,0),false),((2,3),true)}

def t4836 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4836 : Sem (PHP 5 4) (OrbitCatalog reps) t4836 c4836 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4836 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,0),false),((2,0),false)},((0,0),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4837 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,0),false),((2,3),true)}

def t4837 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4837 : Sem (PHP 5 4) (OrbitCatalog reps) t4837 c4837 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0312 (by decide +kernel) (by decide +kernel) n4615)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4697)
  · exact (sem_grid_rename reps p5_01234 p4_0213 (by decide +kernel) (by decide +kernel) n4693)

def c4838 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,2),false),((2,0),false),((2,3),true)}

def t4838 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4838 : Sem (PHP 5 4) (OrbitCatalog reps) t4838 c4838 := by
  apply sem_redundant (l := ((0,2),true)) (by decide +kernel)
  exact php_redundant_trace c4838 ((0,2),true) [({((1,2),false),((3,2),false)},((3,2),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((1,2),false),((2,2),false)},((2,2),false)),({((1,2),false),((4,2),false)},((4,2),false)),({((0,0),false),((2,0),false)},((0,0),false)),({((0,2),false),((1,2),false)},((0,2),false))] (by decide +kernel) (by decide +kernel)

def c4839 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,2),false),((2,0),false),((2,3),true)}

def t4839 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4839 : Sem (PHP 5 4) (OrbitCatalog reps) t4839 c4839 := by
  apply sem_subhit (M := {((0,2),false),((1,2),false)})
  · exact ⟨{((0,0),false),((1,0),false)}, by decide +kernel, p5_01234, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4840 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),false),((1,2),false),((2,0),false),((2,3),true)}

def t4840 : List (Fin 5 × Fin 4) := [(1,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4840 : Sem (PHP 5 4) (OrbitCatalog reps) t4840 c4840 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34012, p4_3021, by decide +kernel⟩
  · decide +kernel

def c4841 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,3),true),((2,0),false),((2,3),true)}

def t4841 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4841 : Sem (PHP 5 4) (OrbitCatalog reps) t4841 c4841 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0321 (by decide +kernel) (by decide +kernel) n4598)
  · exact (sem_grid_rename reps p5_20134 p4_1032 (by decide +kernel) (by decide +kernel) n4694)
  · exact (sem_grid_rename reps p5_20134 p4_1032 (by decide +kernel) (by decide +kernel) n4676)

def c4842 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,0),false),((2,3),true)}

def t4842 : List (Fin 5 × Fin 4) := [(0,1),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4842 : Sem (PHP 5 4) (OrbitCatalog reps) t4842 c4842 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34102, p4_1023, by decide +kernel⟩
  · decide +kernel

def c4843 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,2),false),((2,3),true)}

def t4843 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4843 : Sem (PHP 5 4) (OrbitCatalog reps) t4843 c4843 := by
  apply sem_subhit (M := {((0,1),false),((1,2),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34210, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4844 : Clause (Fin 5 × Fin 4) := {((1,1),false),((1,2),false),((2,3),true)}

def t4844 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4844 : Sem (PHP 5 4) (OrbitCatalog reps) t4844 c4844 := by
  apply sem_subhit (M := {((1,1),false),((1,2),false),((2,3),true)})
  · exact ⟨{((3,3),true),((4,1),false),((4,2),false)}, by decide +kernel, p5_03421, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4845 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true)}

def t4845 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4845 : Sem (PHP 5 4) (OrbitCatalog reps) t4845 c4845 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4617)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4699)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4698)

def c4846 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,0),true),((1,3),true),((2,1),true),((2,3),true)}

def t4846 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4846 : Sem (PHP 5 4) (OrbitCatalog reps) t4846 c4846 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4847 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,3),true),((2,1),true),((2,3),true)}

def t4847 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4847 : Sem (PHP 5 4) (OrbitCatalog reps) t4847 c4847 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2031, by decide +kernel⟩
  · decide +kernel

def c4848 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),false),((1,3),true),((2,1),true),((2,3),true)}

def t4848 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4848 : Sem (PHP 5 4) (OrbitCatalog reps) t4848 c4848 := by
  apply sem_subhit (M := {((0,1),false),((1,0),false),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34201, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4849 : Clause (Fin 5 × Fin 4) := {((2,0),true),((2,1),true),((2,3),true)}

def t4849 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4849 : Sem (PHP 5 4) (OrbitCatalog reps) t4849 c4849 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4618)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4701)
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n4647)

def c4850 : Clause (Fin 5 × Fin 4) := {((0,0),true),((2,0),true),((2,1),true),((2,3),true)}

def t4850 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4850 : Sem (PHP 5 4) (OrbitCatalog reps) t4850 c4850 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n4619)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4702)
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n4648)

def c4851 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((2,0),true),((2,1),true),((2,3),true)}

def t4851 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4851 : Sem (PHP 5 4) (OrbitCatalog reps) t4851 c4851 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n4622)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4703)
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n4649)

def c4852 : Clause (Fin 5 × Fin 4) := {((1,0),true),((2,0),true),((2,1),true),((2,3),true)}

def t4852 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4852 : Sem (PHP 5 4) (OrbitCatalog reps) t4852 c4852 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4619)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4704)
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n4668)

def c4853 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((2,0),true),((2,1),true),((2,3),true)}

def t4853 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4853 : Sem (PHP 5 4) (OrbitCatalog reps) t4853 c4853 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4620)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4705)
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n4669)

def c4854 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((2,0),true),((2,1),true),((2,3),true)}

def t4854 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4854 : Sem (PHP 5 4) (OrbitCatalog reps) t4854 c4854 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n4621)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4706)
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n4670)

def c4855 : Clause (Fin 5 × Fin 4) := {((1,0),false),((2,0),true),((2,1),true),((2,3),true)}

def t4855 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4855 : Sem (PHP 5 4) (OrbitCatalog reps) t4855 c4855 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4855 ((2,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4856 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((2,0),true),((2,1),true),((2,3),true)}

def t4856 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4856 : Sem (PHP 5 4) (OrbitCatalog reps) t4856 c4856 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2031, by decide +kernel⟩
  · decide +kernel

def c4857 : Clause (Fin 5 × Fin 4) := {((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,3),true)}

def t4857 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4857 : Sem (PHP 5 4) (OrbitCatalog reps) t4857 c4857 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4622)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4707)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4700)

def c4858 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,3),true)}

def t4858 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4858 : Sem (PHP 5 4) (OrbitCatalog reps) t4858 c4858 := by
  apply sem_subhit (M := {((0,0),true),((1,0),true),((1,1),true),((2,0),true),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_2310, by decide +kernel⟩
  · decide +kernel

def c4859 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,1),true),((2,0),true),((2,1),true),((2,3),true)}

def t4859 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4859 : Sem (PHP 5 4) (OrbitCatalog reps) t4859 c4859 := by
  apply sem_redundant (l := ((2,0),true)) (by decide +kernel)
  exact php_redundant_trace c4859 ((2,0),true) [({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false)),({((1,0),false),((2,0),false)},((2,0),false))] (by decide +kernel) (by decide +kernel)

def c4860 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),false),((1,1),true),((2,0),true),((2,1),true),((2,3),true)}

def t4860 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4860 : Sem (PHP 5 4) (OrbitCatalog reps) t4860 c4860 := by
  apply sem_subhit (M := {((0,1),true),((1,0),false),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_2031, by decide +kernel⟩
  · decide +kernel

def c4861 : Clause (Fin 5 × Fin 4) := {((0,0),true),((0,1),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)}

def t4861 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4861 : Sem (PHP 5 4) (OrbitCatalog reps) t4861 c4861 := by
  apply sem_redundant (l := ((1,3),true)) (by decide +kernel)
  exact php_redundant_trace c4861 ((1,3),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,2),true)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false)),({((0,0),true),((0,1),true),((0,2),true),((0,3),true)},((0,3),true)),({((0,3),false),((1,3),false)},((1,3),false))] (by decide +kernel) (by decide +kernel)

def c4862 : Clause (Fin 5 × Fin 4) := {((0,0),false),((0,1),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)}

def t4862 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4862 : Sem (PHP 5 4) (OrbitCatalog reps) t4862 c4862 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4863 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)}

def t4863 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4863 : Sem (PHP 5 4) (OrbitCatalog reps) t4863 c4863 := by
  apply sem_redundant (l := ((0,1),true)) (by decide +kernel)
  exact php_redundant_trace c4863 ((0,1),true) [({((2,0),true),((2,1),true),((2,2),true),((2,3),true)},((2,2),true)),({((2,2),false),((3,2),false)},((3,2),false)),({((0,2),false),((2,2),false)},((0,2),false)),({((2,2),false),((4,2),false)},((4,2),false)),({((1,2),false),((2,2),false)},((1,2),false)),({((1,0),true),((1,1),true),((1,2),true),((1,3),true)},((1,1),true)),({((0,1),false),((1,1),false)},((0,1),false))] (by decide +kernel) (by decide +kernel)

def c4864 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,0),true),((1,3),true),((2,0),true),((2,1),true),((2,3),true)}

def t4864 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4864 : Sem (PHP 5 4) (OrbitCatalog reps) t4864 c4864 := by
  apply sem_subhit (M := {((0,1),false),((1,0),true),((1,3),true),((2,0),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34210, p4_2130, by decide +kernel⟩
  · decide +kernel

def c4865 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),true),((2,3),true)}

def t4865 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4865 : Sem (PHP 5 4) (OrbitCatalog reps) t4865 c4865 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4625)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4708)
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n4650)

def c4866 : Clause (Fin 5 × Fin 4) := {((0,1),true),((2,0),false),((2,1),true),((2,3),true)}

def t4866 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4866 : Sem (PHP 5 4) (OrbitCatalog reps) t4866 c4866 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_10234 p4_0132 (by decide +kernel) (by decide +kernel) n4626)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4709)
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n4651)

def c4867 : Clause (Fin 5 × Fin 4) := {((0,2),true),((2,0),false),((2,1),true),((2,3),true)}

def t4867 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4867 : Sem (PHP 5 4) (OrbitCatalog reps) t4867 c4867 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0132 (by decide +kernel) (by decide +kernel) n4650)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4710)
  · exact (sem_grid_rename reps p5_12034 p4_0132 (by decide +kernel) (by decide +kernel) n4657)

def c4868 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,0),false),((2,1),true),((2,3),true)}

def t4868 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4868 : Sem (PHP 5 4) (OrbitCatalog reps) t4868 c4868 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4626)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4711)
  · exact (sem_grid_rename reps p5_02134 p4_1032 (by decide +kernel) (by decide +kernel) n4679)

def c4869 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,0),false),((2,1),true),((2,3),true)}

def t4869 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4869 : Sem (PHP 5 4) (OrbitCatalog reps) t4869 c4869 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4627)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4712)
  · exact (sem_grid_rename reps p5_02134 p4_1032 (by decide +kernel) (by decide +kernel) n4680)

def c4870 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),true),((2,0),false),((2,1),true),((2,3),true)}

def t4870 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4870 : Sem (PHP 5 4) (OrbitCatalog reps) t4870 c4870 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_20134 p4_0132 (by decide +kernel) (by decide +kernel) n4651)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4713)
  · exact (sem_grid_rename reps p5_12034 p4_1032 (by decide +kernel) (by decide +kernel) n4689)

def c4871 : Clause (Fin 5 × Fin 4) := {((1,1),false),((2,0),false),((2,1),true),((2,3),true)}

def t4871 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4871 : Sem (PHP 5 4) (OrbitCatalog reps) t4871 c4871 := by
  apply sem_redundant (l := ((2,1),true)) (by decide +kernel)
  exact php_redundant_trace c4871 ((2,1),true) [({((1,1),false),((3,1),false)},((3,1),false)),({((2,0),false),((4,0),false)},((4,0),false)),({((1,0),false),((2,0),false)},((1,0),false)),({((2,0),false),((3,0),false)},((3,0),false)),({((1,1),false),((2,1),false)},((2,1),false))] (by decide +kernel) (by decide +kernel)

def c4872 : Clause (Fin 5 × Fin 4) := {((0,2),true),((1,1),false),((2,0),false),((2,1),true),((2,3),true)}

def t4872 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4872 : Sem (PHP 5 4) (OrbitCatalog reps) t4872 c4872 := by
  apply sem_subhit (M := {((0,2),true),((1,1),false),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34012, p4_3012, by decide +kernel⟩
  · decide +kernel

def c4873 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,3),true),((2,0),false),((2,1),true),((2,3),true)}

def t4873 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4873 : Sem (PHP 5 4) (OrbitCatalog reps) t4873 c4873 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4628)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4714)
  · exact (sem_grid_rename reps p5_20134 p4_1032 (by decide +kernel) (by decide +kernel) n4681)

def c4874 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,3),true),((2,0),false),((2,1),true),((2,3),true)}

def t4874 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4874 : Sem (PHP 5 4) (OrbitCatalog reps) t4874 c4874 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34102, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4875 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,3),true),((2,0),false),((2,1),true),((2,3),true)}

def t4875 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4875 : Sem (PHP 5 4) (OrbitCatalog reps) t4875 c4875 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4629)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4715)
  · exact (sem_grid_rename reps p5_20134 p4_0132 (by decide +kernel) (by decide +kernel) n4652)

def c4876 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,3),true),((2,0),false),((2,1),true),((2,3),true)}

def t4876 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4876 : Sem (PHP 5 4) (OrbitCatalog reps) t4876 c4876 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,3),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34012, p4_2031, by decide +kernel⟩
  · decide +kernel

def c4877 : Clause (Fin 5 × Fin 4) := {((0,1),false),((1,1),true),((1,3),true),((2,0),false),((2,1),true),((2,3),true)}

def t4877 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4877 : Sem (PHP 5 4) (OrbitCatalog reps) t4877 c4877 := by
  apply sem_subhit (M := {((0,1),false),((1,3),true),((2,0),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34102, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4878 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,1),true),((2,3),true)}

def t4878 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4878 : Sem (PHP 5 4) (OrbitCatalog reps) t4878 c4878 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4608)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4708)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4701)

def c4879 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),false),((2,1),true),((2,3),true)}

def t4879 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4879 : Sem (PHP 5 4) (OrbitCatalog reps) t4879 c4879 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_0231, by decide +kernel⟩
  · decide +kernel

def c4880 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),false),((2,1),true),((2,3),true)}

def t4880 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4880 : Sem (PHP 5 4) (OrbitCatalog reps) t4880 c4880 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4610)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4711)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4704)

def c4881 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),false),((2,1),true),((2,3),true)}

def t4881 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4881 : Sem (PHP 5 4) (OrbitCatalog reps) t4881 c4881 := by
  apply sem_subhit (M := {((0,1),true),((1,2),false),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34021, p4_0231, by decide +kernel⟩
  · decide +kernel

def c4882 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),false),((1,3),true),((2,1),true),((2,3),true)}

def t4882 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4882 : Sem (PHP 5 4) (OrbitCatalog reps) t4882 c4882 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((2,1),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),false)}, by decide +kernel, p5_34120, p4_0213, by decide +kernel⟩
  · decide +kernel

def c4883 : Clause (Fin 5 × Fin 4) := {((1,0),false),((1,3),true),((2,1),false),((2,3),true)}

def t4883 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4883 : Sem (PHP 5 4) (OrbitCatalog reps) t4883 c4883 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4632)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4716)
  · exact (sem_grid_rename reps p5_20134 p4_0132 (by decide +kernel) (by decide +kernel) n4653)

def c4884 : Clause (Fin 5 × Fin 4) := {((0,0),true),((1,0),false),((1,3),true),((2,1),false),((2,3),true)}

def t4884 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4884 : Sem (PHP 5 4) (OrbitCatalog reps) t4884 c4884 := by
  apply sem_redundant (l := ((0,0),true)) (by decide +kernel)
  exact php_redundant_trace c4884 ((0,0),true) [({((2,1),false),((4,1),false)},((4,1),false)),({((1,0),false),((3,0),false)},((3,0),false)),({((0,0),false),((1,0),false)},((0,0),false))] (by decide +kernel) (by decide +kernel)

def c4885 : Clause (Fin 5 × Fin 4) := {((0,0),false),((1,0),false),((1,3),true),((2,1),false),((2,3),true)}

def t4885 : List (Fin 5 × Fin 4) := [(0,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4885 : Sem (PHP 5 4) (OrbitCatalog reps) t4885 c4885 := by
  apply sem_subhit (M := {((0,0),false),((1,3),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34120, p4_2013, by decide +kernel⟩
  · decide +kernel

def c4886 : Clause (Fin 5 × Fin 4) := {((2,0),false),((2,1),false),((2,3),true)}

def t4886 : List (Fin 5 × Fin 4) := [(1,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4886 : Sem (PHP 5 4) (OrbitCatalog reps) t4886 c4886 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_0132 (by decide +kernel) (by decide +kernel) n4634)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4717)
  · exact (sem_grid_rename reps p5_02134 p4_0132 (by decide +kernel) (by decide +kernel) n4654)

def c4887 : Clause (Fin 5 × Fin 4) := {((1,2),false),((2,1),false),((2,3),true)}

def t4887 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4887 : Sem (PHP 5 4) (OrbitCatalog reps) t4887 c4887 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4615)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4717)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4708)

def c4888 : Clause (Fin 5 × Fin 4) := {((0,2),false),((1,3),true),((2,1),false),((2,3),true)}

def t4888 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4888 : Sem (PHP 5 4) (OrbitCatalog reps) t4888 c4888 := by
  apply sem_subhit (M := {((0,2),false),((1,3),true),((2,1),false)})
  · exact ⟨{((2,3),true),((3,2),false),((4,1),false)}, by decide +kernel, p5_34102, p4_0123, by decide +kernel⟩
  · decide +kernel

def c4889 : Clause (Fin 5 × Fin 4) := {((2,1),true),((2,2),true),((2,3),true)}

def t4889 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4889 : Sem (PHP 5 4) (OrbitCatalog reps) t4889 c4889 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4618)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4723)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4718)

def c4890 : Clause (Fin 5 × Fin 4) := {((1,1),true),((2,1),true),((2,2),true),((2,3),true)}

def t4890 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4890 : Sem (PHP 5 4) (OrbitCatalog reps) t4890 c4890 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4619)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4724)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4719)

def c4891 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((2,1),true),((2,2),true),((2,3),true)}

def t4891 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4891 : Sem (PHP 5 4) (OrbitCatalog reps) t4891 c4891 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4620)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4725)
  · exact (sem_grid_rename reps p5_01234 p4_1023 (by decide +kernel) (by decide +kernel) n4720)

def c4892 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,2),true),((2,1),true),((2,2),true),((2,3),true)}

def t4892 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4892 : Sem (PHP 5 4) (OrbitCatalog reps) t4892 c4892 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4621)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4726)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4721)

def c4893 : Clause (Fin 5 × Fin 4) := {((1,1),true),((1,2),true),((2,1),true),((2,2),true),((2,3),true)}

def t4893 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4893 : Sem (PHP 5 4) (OrbitCatalog reps) t4893 c4893 := by
  apply sem_split
  · exact (sem_grid_rename reps p5_01234 p4_3012 (by decide +kernel) (by decide +kernel) n4622)
  · exact (sem_grid_rename reps p5_01234 p4_0123 (by decide +kernel) (by decide +kernel) n4727)
  · exact (sem_grid_rename reps p5_01234 p4_2013 (by decide +kernel) (by decide +kernel) n4722)

def c4894 : Clause (Fin 5 × Fin 4) := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((2,3),true)}

def t4894 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4894 : Sem (PHP 5 4) (OrbitCatalog reps) t4894 c4894 := by
  apply sem_subhit (M := {((0,1),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34012, p4_0321, by decide +kernel⟩
  · decide +kernel

def c4895 : Clause (Fin 5 × Fin 4) := {((0,1),true),((0,2),true),((1,1),true),((1,2),true),((2,1),true),((2,2),true),((2,3),true)}

def t4895 : List (Fin 5 × Fin 4) := [(2,0),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3)]

theorem n4895 : Sem (PHP 5 4) (OrbitCatalog reps) t4895 c4895 := by
  apply sem_subhit (M := {((0,1),true),((0,2),true),((1,1),true),((2,1),true),((2,2),true),((2,3),true)})
  · exact ⟨{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)}, by decide +kernel, p5_34102, p4_0321, by decide +kernel⟩
  · decide +kernel

#print axioms n4895

end RUPResearch.KernelCoverage

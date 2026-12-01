import KernelDominance6Node21

namespace RUPResearch.KernelDominance6

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.KernelPool RUPResearch.KernelCoverage

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def a8724152352 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,1),false),((4,0),false)}

def a8724152360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false),((4,0),false)}

def a8724152864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,1),false),((4,0),false)}

def a8724154400 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,1),false),((4,0),false)}

def a8724160544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,1),false),((4,0),false)}

def a8724283424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,1),false),((4,0),false)}

def a8724676640 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,1),false),((4,0),false)}

theorem r352 : RobS (insert first (PHP 5 4)) 2 (↑a8724152352 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a8724152352 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a8724152352 a8724152354 (by decide +kernel) (cube_mono a8724152354 a43084417190 (by decide +kernel) r142))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a8724152352 a8724152354 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152354 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8724152352 a8724152360 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152360 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8724152352 a8724152352 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152352 a8724152480 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152480 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8724152352 a8724152864 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152864 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8724152352 a8724154400 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724154400 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8724152352 a8724160544 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724160544 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152352 a8724185120 ((1,3),false) (by decide +kernel) (by decide +kernel) r60)
  · exact Or.inl (branch_weaken a8724152352 a8724283424 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724283424 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8724152352 a8724676640 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724676640 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8724152352 a8726249504 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a8726249504 a148614684704 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a148614684704) (by decide +kernel) (transport p5_34012 p4_0132 a551911719530 a148614684704 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152352 a8732540960 ((2,3),false) (by decide +kernel) (by decide +kernel) r36)
  · exact Or.inl (branch_weaken a8724152352 a8757706784 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706784 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a8724152352 a8724152352 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152352 a9261023264 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023264 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a8724152352 a10871636000 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a10871636000 a11425415714 (by decide +kernel) r152))
  · exact Or.inl (branch_weaken a8724152352 a8724152352 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a8724152352 a43083890720 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43083890720 a43084417190 (by decide +kernel) r142))
  · exact Or.inl (branch_weaken a8724152352 a146163105824 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105824 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a8724152352 a558479966240 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966240 a713099315240 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315240) (by decide +kernel) (transport p5_40123 p4_2031 a551911719530 a713099315240 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34393292832 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((3,0),false),((4,1),false)}

def a34393292834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((4,1),false)}

def a34393293344 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,0),false),((3,0),false),((4,1),false)}

def a34393294880 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,1),false),((3,0),false),((4,1),false)}

def a34393301024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((1,2),false),((3,0),false),((4,1),false)}

def a34393423904 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,0),false),((3,0),false),((4,1),false)}

def a34393817120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((2,1),false),((3,0),false),((4,1),false)}

theorem r353 : RobS (insert first (PHP 5 4)) 2 (↑a34393292832 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34393292832 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34393292832 a34393292834 (by decide +kernel) (cube_mono a34393292834 a34528037030 (by decide +kernel) r150))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34393292832 a34393292834 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292834 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34393292832 a34393292840 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292840 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34393292832 a34393292832 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292832 a34393292960 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292960 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34393292832 a34393293344 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393293344 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34393292832 a34393294880 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393294880 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34393292832 a34393301024 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393301024 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34393292832 a34393325600 ((1,3),false) (by decide +kernel) (by decide +kernel) r61)
  · exact Or.inl (branch_weaken a34393292832 a34393423904 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393423904 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34393292832 a34393817120 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393817120 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34393292832 a34395389984 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34395389984 a174384488480 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a174384488480) (by decide +kernel) (transport p5_34012 p4_1032 a551911719530 a174384488480 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34393292832 a34401681440 ((2,3),false) (by decide +kernel) (by decide +kernel) r37)
  · exact Or.inl (branch_weaken a34393292832 a34393292832 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292832 a34527510560 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510560 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a34393292832 a34930163744 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163744 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a34393292832 a36540776480 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a36540776480 a37145282600 (by decide +kernel) r145))
  · exact Or.inl (branch_weaken a34393292832 a42983227424 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a42983227424 a42983359145 (by decide +kernel) r143))
  · exact Or.inl (branch_weaken a34393292832 a34393292832 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34393292832 a171832246304 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246304 a725883159074 (by decide +kernel) r137))
  · exact Or.inl (branch_weaken a34393292832 a584149106720 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584149106720 a725883159074 (by decide +kernel) r137))

def a550292684802 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,3),false)}

def a550292684834 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false),((4,3),false)}

def a550292685314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,2),false),((4,3),false)}

def a550292692994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,2),false),((4,3),false)}

def a550292717570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,2),false),((4,3),false)}

def a550294781954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,2),false),((4,3),false)}

def a550301073410 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,2),false),((4,3),false)}

def a550326239234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false),((4,3),false)}

def a550426902530 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((3,2),false),((4,3),false)}

def a584652423170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,1),false),((4,3),false)}

theorem r354 : RobS (insert first (PHP 5 4)) 2 (↑a550292684802 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a550292684802 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a550292684802 a550292684810 (by decide +kernel) (cube_mono a550292684810 a552448589930 (by decide +kernel) r116))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a550292684802 a550292684802 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684802 a550292684810 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684810 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a550292684802 a550292684834 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684834 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a550292684802 a550292684930 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684930 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a550292684802 a550292685314 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292685314 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a550292684802 a550292686850 ((1,1),false) (by decide +kernel) (by decide +kernel) r76)
  · exact Or.inl (branch_weaken a550292684802 a550292692994 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292692994 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a550292684802 a550292717570 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292717570 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a550292684802 a550292815874 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292815874 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a550292684802 a550293209090 ((2,1),false) (by decide +kernel) (by decide +kernel) r53)
  · exact Or.inl (branch_weaken a550292684802 a550294781954 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550294781954 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a550292684802 a550301073410 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550301073410 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a550292684802 a550326239234 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239234 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684802 a550426902530 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902530 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684802 a550292684802 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a550292684802 a552440168450 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552440168450 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a550292684802 a558882619394 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619394 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684802 a584652423170 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652423170 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a550292684802 a687731638274 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687731638274 a687733743770 (by decide +kernel) r129))
  · exact Or.inl (branch_weaken a550292684802 a550292684802 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a9126805512 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,2),false),((4,0),false)}

def a9126805544 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false),((4,0),false)}

def a9126806024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,2),false),((4,0),false)}

def a9126807560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,2),false),((4,0),false)}

def a9126813704 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,2),false),((4,0),false)}

def a9126936584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,2),false),((4,0),false)}

def a9128902664 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,2),false),((4,0),false)}

theorem r355 : RobS (insert first (PHP 5 4)) 2 (↑a9126805512 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a9126805512 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a9126805512 a9126805514 (by decide +kernel) (cube_mono a9126805514 a146567864474 (by decide +kernel) r131))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a9126805512 a9126805514 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805514 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a9126805512 a9126805512 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805512 a9126805544 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805544 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9126805512 a9126805640 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805640 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a9126805512 a9126806024 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126806024 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9126805512 a9126807560 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126807560 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a9126805512 a9126813704 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126813704 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a9126805512 a9126838280 ((1,3),false) (by decide +kernel) (by decide +kernel) r62)
  · exact Or.inl (branch_weaken a9126805512 a9126936584 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126936584 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9126805512 a9127329800 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9127329800 a45735217160 (by decide +kernel) r83))
  · exact Or.inl (branch_weaken a9126805512 a9128902664 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a9128902664 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a9126805512 a9135194120 ((2,3),false) (by decide +kernel) (by decide +kernel) r38)
  · exact Or.inl (branch_weaken a9126805512 a9160359944 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359944 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a9126805512 a9261023240 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a9261023240 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a9126805512 a9126805512 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805512 a11274289160 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a11274289160 a11425415690 (by decide +kernel) r153))
  · exact Or.inl (branch_weaken a9126805512 a9126805512 ((4,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a9126805512 a43486543880 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486543880 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a9126805512 a146565758984 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a146565758984 a146567864474 (by decide +kernel) r131))
  · exact Or.inl (branch_weaken a9126805512 a558882619400 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a558882619400 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a34896609282 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,2),false),((4,1),false)}

def a34896609314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false),((4,1),false)}

def a34896609794 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,2),false),((4,1),false)}

def a34896611330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,2),false),((4,1),false)}

def a34896617474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,2),false),((4,1),false)}

def a34897133570 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,2),false),((4,1),false)}

def a34898706434 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,2),false),((4,1),false)}

def a34930163714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false),((4,1),false)}

theorem r356 : RobS (insert first (PHP 5 4)) 2 (↑a34896609282 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a34896609282 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a34896609282 a34896609290 (by decide +kernel) (cube_mono a34896609290 a172337668250 (by decide +kernel) r130))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a34896609282 a34896609282 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896609282 a34896609290 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609290 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34896609282 a34896609314 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609314 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a34896609282 a34896609410 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609410 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34896609282 a34896609794 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609794 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a34896609282 a34896611330 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896611330 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a34896609282 a34896617474 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896617474 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34896609282 a34896642050 ((1,3),false) (by decide +kernel) (by decide +kernel) r63)
  · exact Or.inl (branch_weaken a34896609282 a34896740354 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896740354 a45785154050 (by decide +kernel) r85))
  · exact Or.inl (branch_weaken a34896609282 a34897133570 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34897133570 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a34896609282 a34898706434 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a34898706434 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34896609282 a34904997890 ((2,3),false) (by decide +kernel) (by decide +kernel) r39)
  · exact Or.inl (branch_weaken a34896609282 a34930163714 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163714 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a34896609282 a35030827010 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a35030827010 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a34896609282 a34896609282 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896609282 a37044092930 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a37044092930 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a34896609282 a43486543874 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a43486543874 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a34896609282 a34896609282 ((4,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a34896609282 a172335562754 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a172335562754 a172337668250 (by decide +kernel) r130))
  · exact Or.inl (branch_weaken a34896609282 a584652423170 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a584652423170 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a137472507912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((3,0),false),((4,2),false)}

def a137472507914 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((4,2),false)}

def a137472508424 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,0),false),((3,0),false),((4,2),false)}

def a137472509960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,1),false),((3,0),false),((4,2),false)}

def a137472516104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((1,2),false),((3,0),false),((4,2),false)}

def a137472638984 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,0),false),((3,0),false),((4,2),false)}

def a137474605064 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((2,2),false),((3,0),false),((4,2),false)}

theorem r357 : RobS (insert first (PHP 5 4)) 2 (↑a137472507912 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137472507912 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137472507912 a137472507914 (by decide +kernel) (cube_mono a137472507914 a138011484314 (by decide +kernel) r149))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137472507912 a137472507914 ((0,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507914 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a137472507912 a137472507912 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507912 a137472507944 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472507944 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137472507912 a137472508040 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508040 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a137472507912 a137472508424 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508424 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137472507912 a137472509960 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472509960 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a137472507912 a137472516104 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472516104 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a137472507912 a137472540680 ((1,3),false) (by decide +kernel) (by decide +kernel) r64)
  · exact Or.inl (branch_weaken a137472507912 a137472638984 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472638984 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137472507912 a137473032200 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137473032200 a174584236040 (by decide +kernel) r80))
  · exact Or.inl (branch_weaken a137472507912 a137474605064 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137474605064 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a137472507912 a137480896520 ((2,3),false) (by decide +kernel) (by decide +kernel) r40)
  · exact Or.inl (branch_weaken a137472507912 a137472507912 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507912 a137606725640 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725640 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472507912 a138009378824 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378824 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a137472507912 a139619991560 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139619991560 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137472507912 a146062442504 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146062442504 a146062574249 (by decide +kernel) r140))
  · exact Or.inl (branch_weaken a137472507912 a171832246280 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171832246280 a725883159050 (by decide +kernel) r141))
  · exact Or.inl (branch_weaken a137472507912 a137472507912 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137472507912 a687228321800 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687228321800 a725883159050 (by decide +kernel) r141))

def a570425346 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,2),false)}

def a570425354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,0),false),((3,2),false)}

def a570425474 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,2),false)}

def a570425858 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false),((3,2),false)}

def a570427394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,2),false)}

def a570433538 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((3,2),false)}

def a570458114 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((3,2),false)}

def a570949634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,0),false),((3,2),false)}

def a578813954 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((3,2),false)}

theorem r358 : RobS (insert first (PHP 5 4)) 2 (↑a570425346 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a570425346 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a570425346 a570425354 (by decide +kernel) (cube_mono a570425354 a138011484314 (by decide +kernel) r149))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a570425346 a570425346 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425346 a570425354 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425354 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a570425346 a570425378 ((0,2),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a570425346 a570425474 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425474 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a570425346 a570425858 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425858 a9171436034 (by decide +kernel) r111))
  · exact Or.inl (branch_weaken a570425346 a570427394 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570427394 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a570425346 a570433538 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570433538 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a570425346 a570458114 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a570458114 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a570425346 a570556418 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570556418 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a570425346 a570949634 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a570949634 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a570425346 a572522498 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a572522498 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a570425346 a578813954 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a578813954 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a570425346 a570425346 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425346 a551542620290 ((3,1),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a570425346 a570425346 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a570425346 a37145282570 ((3,3),false) (by decide +kernel) (by decide +kernel) r148)
  · exact Or.inl (branch_weaken a570425346 a9160359938 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9160359938 a9160534274 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a9160491689 a9160534274 (by decide +kernel) (by decide +kernel) r154)))
  · exact Or.inl (branch_weaken a570425346 a34930163714 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34930163714 a37145282570 (by decide +kernel) r148))
  · exact Or.inl (branch_weaken a570425346 a138009378818 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138009378818 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a570425346 a550326239234 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550326239234 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a167772162 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false)}

def a167772194 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,0),false),((3,1),false)}

def a167772290 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false),((3,1),false)}

def a167772674 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,0),false),((3,1),false)}

def a167774210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,0),false),((3,1),false)}

def a167780354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,0),false),((3,1),false)}

def a167804930 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,0),false),((3,1),false)}

def a169869314 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,0),false),((3,1),false)}

def a176160770 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,0),false),((3,1),false)}

def a137606725634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,2),false)}

def a549923586050 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,0),false),((3,1),false),((4,3),false)}

theorem r359 : RobS (insert first (PHP 5 4)) 2 (↑a167772162 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a167772162 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a167772162 a167772170 (by decide +kernel) r29)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a167772162 a167772162 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a167772170 ((0,1),false) (by decide +kernel) (by decide +kernel) r29)
  · exact Or.inl (branch_weaken a167772162 a167772194 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772194 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a167772162 a167772290 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772290 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a167772162 a167772674 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772674 a8768782850 (by decide +kernel) r112))
  · exact Or.inl (branch_weaken a167772162 a167774210 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167774210 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a167772162 a167780354 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a167780354 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167804930 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a167804930 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167903234 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167903234 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a167772162 a168296450 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a168296450 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a167772162 a169869314 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a169869314 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a176160770 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a176160770 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a167772162 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a167772162 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a167772162 a551542620290 ((3,2),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772162 a140024750114 ((3,3),false) (by decide +kernel) (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24)))
  · exact Or.inl (branch_weaken a167772162 a8757706754 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8757706754 a8757881090 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8757838505 a8757881090 (by decide +kernel) (by decide +kernel) r155)))
  · exact Or.inl (branch_weaken a167772162 a34527510530 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34527510530 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a167772162 a137606725634 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725634 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a167772162 a549923586050 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586050 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a549890031618 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,3),false)}

def a549890031626 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,3),false)}

def a549890032130 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false),((4,3),false)}

def a549890033666 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((4,3),false)}

def a549890064386 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,3),false),((3,1),false),((4,3),false)}

def a549890555906 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((4,3),false)}

def a549898420226 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,3),false),((3,1),false),((4,3),false)}

def a687328985090 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,2),false),((4,3),false)}

theorem r360 : RobS (insert first (PHP 5 4)) 2 (↑a549890031618 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a549890031618 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a549890031618 a549890031626 (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) r117))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031618 a549890031626 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031626 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a549890031618 a549890031650 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031650 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a549890031618 a549890031746 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031746 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549890031618 a549890032130 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890032130 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a549890031618 a549890033666 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890033666 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549890031618 a549890039810 ((1,2),false) (by decide +kernel) (by decide +kernel) r75)
  · exact Or.inl (branch_weaken a549890031618 a549890064386 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890064386 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a549890031618 a549890162690 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890162690 a561181229570 (by decide +kernel) r81))
  · exact Or.inl (branch_weaken a549890031618 a549890555906 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890555906 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549890031618 a549892128770 ((2,2),false) (by decide +kernel) (by decide +kernel) r52)
  · exact Or.inl (branch_weaken a549890031618 a549898420226 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549898420226 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a549890031618 a549923586050 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a549923586050 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a549890031618 a550426902530 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a550426902530 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a552037515266 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a552037515266 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a549890031618 a558479966210 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a558479966210 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a584249769986 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a584249769986 a584250296486 (by decide +kernel) r136))
  · exact Or.inl (branch_weaken a549890031618 a687328985090 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985090 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a549890031618 a549890031618 ((4,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)

def a137573171202 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((3,1),false),((4,2),false)}

def a137573171210 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,1),false),((3,1),false),((4,2),false)}

def a137573171714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,0),false),((3,1),false),((4,2),false)}

def a137573173250 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,1),false),((3,1),false),((4,2),false)}

def a137573179394 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((1,2),false),((3,1),false),((4,2),false)}

def a137573695490 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,1),false),((3,1),false),((4,2),false)}

def a137575268354 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((2,2),false),((3,1),false),((4,2),false)}

theorem r361 : RobS (insert first (PHP 5 4)) 2 (↑a137573171202 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a137573171202 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a137573171202 a137573171210 (by decide +kernel) (cube_mono a137573171210 a138112147610 (by decide +kernel) r146))
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a137573171210 ((0,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171210 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a137573171202 a137573171234 ((0,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171234 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137573171202 a137573171330 ((0,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171330 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a137573171202 a137573171714 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171714 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a137573171202 a137573173250 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573173250 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137573171202 a137573179394 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573179394 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a137573171202 a137573203970 ((1,3),false) (by decide +kernel) (by decide +kernel) r65)
  · exact Or.inl (branch_weaken a137573171202 a137573302274 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573302274 a148864369154 (by decide +kernel) r84))
  · exact Or.inl (branch_weaken a137573171202 a137573695490 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573695490 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137573171202 a137575268354 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137575268354 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a137573171202 a137581559810 ((2,3),false) (by decide +kernel) (by decide +kernel) r41)
  · exact Or.inl (branch_weaken a137573171202 a137606725634 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a137606725634 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a138110042114 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a138110042114 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a137573171202 a139720654850 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a139720654850 a140024750114 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750114) (by decide +kernel) (transport p5_30124 p4_0132 a551911719530 a140024750114 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a146163105794 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a146163105794 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a137573171202 a171932909570 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a171932909570 a171933436070 (by decide +kernel) r138))
  · exact Or.inl (branch_weaken a137573171202 a137573171202 ((4,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a137573171202 a687328985090 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a687328985090 a713099315210 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,1),true)) (by decide +kernel) 1 (↑a713099315210) (by decide +kernel) (transport p5_40123 p4_0231 a551911719530 a713099315210 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a536871072 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((3,2),false)}

def a536871584 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,0),false),((3,2),false)}

def a536873120 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,1),false),((3,2),false)}

def a536879264 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,2),false),((3,2),false)}

def a536903840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((1,3),false),((3,2),false)}

def a537002144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,0),false),((3,2),false)}

def a537395360 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,1),false),((3,2),false)}

def a538968224 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,2),false),((3,2),false)}

def a545259680 : Finset (Literal (Fin 5 × Fin 4)) := {((0,2),false),((0,3),false),((2,3),false),((3,2),false)}

theorem r362 : RobS (insert first (PHP 5 4)) 2 (↑a536871072 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536871072 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536871072 a35031353510 (by decide +kernel) r147)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536871072 a35031353510 ((0,0),false) (by decide +kernel) (by decide +kernel) r147)
  · exact Or.inl (branch_weaken a536871072 a9160491689 ((0,1),false) (by decide +kernel) (by decide +kernel) r154)
  · exact Or.inl (branch_weaken a536871072 a536871072 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536871072 a536871072 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536871072 a536871584 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871584 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a536871072 a536873120 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873120 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a536871072 a536879264 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879264 a137985925280 (by decide +kernel) r156))
  · exact Or.inl (branch_weaken a536871072 a536903840 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903840 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a536871072 a537002144 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002144 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a536871072 a537395360 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395360 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a536871072 a538968224 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968224 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a536871072 a545259680 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259680 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536871072 a570425504 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425504 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a536871072 a671088800 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088800 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a536871072 a536871072 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536871072 a2684354720 ((3,3),false) (by decide +kernel) (by decide +kernel) r24)
  · exact Or.inl (branch_weaken a536871072 a9126805664 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805664 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a536871072 a34896609440 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609440 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a536871072 a137975824544 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824544 a137977961120 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977962650 a137977961120 (by decide +kernel) (by decide +kernel) r194)))
  · exact Or.inl (branch_weaken a536871072 a550292684960 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684960 a551542620320 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620320) (by decide +kernel) (transport p5_30124 p4_2013 a551911719530 a551542620320 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a134217864 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((3,1),false)}

def a134218376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,0),false),((3,1),false)}

def a134219912 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,1),false),((3,1),false)}

def a134226056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,2),false),((3,1),false)}

def a134250632 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((1,3),false),((3,1),false)}

def a134348936 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,0),false),((3,1),false)}

def a134742152 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,1),false),((3,1),false)}

def a136315016 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,2),false),((3,1),false)}

def a142606472 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,3),false),((2,3),false),((3,1),false)}

theorem r363 : RobS (insert first (PHP 5 4)) 2 (↑a134217864 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217864 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217864 a138112147610 (by decide +kernel) r146)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217864 a138112147610 ((0,0),false) (by decide +kernel) (by decide +kernel) r146)
  · exact Or.inl (branch_weaken a134217864 a134217864 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a8757838505 ((0,2),false) (by decide +kernel) (by decide +kernel) r155)
  · exact Or.inl (branch_weaken a134217864 a134217864 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a134218376 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218376 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a134217864 a134219912 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219912 a34504837256 (by decide +kernel) r179))
  · exact Or.inl (branch_weaken a134217864 a134226056 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134226056 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134217864 a134250632 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250632 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a134217864 a134348936 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348936 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134217864 a134742152 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742152 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a134217864 a136315016 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136315016 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134217864 a142606472 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606472 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217864 a167772296 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772296 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134217864 a134217864 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217864 a671088776 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088776 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134217864 a2281701512 ((3,3),false) (by decide +kernel) (by decide +kernel) r25)
  · exact Or.inl (branch_weaken a134217864 a8724152456 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152456 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134217864 a34493956232 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956232 a34494523016 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494515366 a34494523016 (by decide +kernel) (by decide +kernel) r197)))
  · exact Or.inl (branch_weaken a134217864 a137573171336 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171336 a138112147610 (by decide +kernel) r146))
  · exact Or.inl (branch_weaken a134217864 a549890031752 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031752 a551542620296 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620296) (by decide +kernel) (transport p5_30124 p4_1023 a551911719530 a551542620296 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a33554562 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((3,0),false)}

def a33555074 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,0),false),((3,0),false)}

def a33556610 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,1),false),((3,0),false)}

def a33562754 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,2),false),((3,0),false)}

def a33587330 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((1,3),false),((3,0),false)}

def a33685634 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,0),false),((3,0),false)}

def a34078850 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,1),false),((3,0),false)}

def a35651714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,2),false),((3,0),false)}

def a41943170 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,3),false),((2,3),false),((3,0),false)}

theorem r364 : RobS (insert first (PHP 5 4)) 2 (↑a33554562 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a33554562 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a33554562 a138011484314 (by decide +kernel) r149)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a33554562 a33554562 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a138011484314 ((0,1),false) (by decide +kernel) (by decide +kernel) r149)
  · exact Or.inl (branch_weaken a33554562 a34528037030 ((0,2),false) (by decide +kernel) (by decide +kernel) r150)
  · exact Or.inl (branch_weaken a33554562 a33554562 ((0,3),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a33555074 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33555074 a8634565250 (by decide +kernel) r181))
  · exact Or.inl (branch_weaken a33554562 a33556610 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a33556610 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a33554562 a33562754 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a33562754 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33554562 a33587330 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a33587330 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a33685634 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a33685634 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r198)))
  · exact Or.inl (branch_weaken a33554562 a34078850 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34078850 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a33554562 a35651714 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a35651714 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33554562 a41943170 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a41943170 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a33554562 a33554562 ((3,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a33554562 a167772290 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772290 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a33554562 a570425474 ((3,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425474 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33554562 a2181038210 ((3,3),false) (by decide +kernel) (by decide +kernel) r26)
  · exact Or.inl (branch_weaken a33554562 a8623489154 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8623489154 a8623663490 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a8623653545 a8623663490 (by decide +kernel) (by decide +kernel) r198)))
  · exact Or.inl (branch_weaken a33554562 a34393292930 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34393292930 a34528037030 (by decide +kernel) r150))
  · exact Or.inl (branch_weaken a33554562 a137472508034 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137472508034 a138011484314 (by decide +kernel) r149))
  · exact Or.inl (branch_weaken a33554562 a549789368450 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549789368450 a551542620290 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,3),true)) (by decide +kernel) 1 (↑a551542620290) (by decide +kernel) (transport p5_30124 p4_0123 a551911719530 a551542620290 (by decide +kernel) RUPResearch.KernelBase.r24))))

def a536870952 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,2),false)}

def a536871464 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((3,2),false)}

def a536873000 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,2),false)}

def a536879144 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,2),false)}

def a536903720 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,2),false)}

def a537002024 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,2),false)}

def a537395240 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,2),false)}

def a538968104 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,2),false)}

def a545259560 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,2),false)}

theorem r365 : RobS (insert first (PHP 5 4)) 2 (↑a536870952 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536870952 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870952 a552448589930 (by decide +kernel) r116)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870952 a552448589930 ((0,0),false) (by decide +kernel) (by decide +kernel) r116)
  · exact Or.inl (branch_weaken a536870952 a536870952 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870952 a536870952 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870952 a9160491689 ((0,3),false) (by decide +kernel) (by decide +kernel) r154)
  · exact Or.inl (branch_weaken a536870952 a536871464 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871464 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a536870952 a536873000 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536873000 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a536870952 a536879144 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879144 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a536870952 a536903720 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903720 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536870952 a537002024 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002024 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a536870952 a537395240 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395240 a137985925160 (by decide +kernel) r159))
  · exact Or.inl (branch_weaken a536870952 a538968104 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968104 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a536870952 a545259560 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259560 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536870952 a570425384 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a570425384 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a536870952 a671088680 ((3,1),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a536870952 a536870952 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870952 a2684354600 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354600 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536870952 a9126805544 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805544 a9160491689 (by decide +kernel) r154))
  · exact Or.inl (branch_weaken a536870952 a34896609320 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609320 a661963939880 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939880) (by decide +kernel) (transport p5_40123 p4_1032 a551911719530 a661963939880 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536870952 a137975824424 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824424 a137977961000 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977931930 a137977961000 (by decide +kernel) (by decide +kernel) r195)))
  · exact Or.inl (branch_weaken a536870952 a550292684840 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684840 a552448589930 (by decide +kernel) r116))

def a536870946 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((3,2),false)}

def a536871458 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,0),false),((3,2),false)}

def a536872994 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,1),false),((3,2),false)}

def a536879138 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,2),false),((3,2),false)}

def a536903714 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((1,3),false),((3,2),false)}

def a537002018 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,0),false),((3,2),false)}

def a537395234 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,1),false),((3,2),false)}

def a538968098 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,2),false),((3,2),false)}

def a545259554 : Finset (Literal (Fin 5 × Fin 4)) := {((0,0),false),((0,2),false),((2,3),false),((3,2),false)}

theorem r366 : RobS (insert first (PHP 5 4)) 2 (↑a536870946 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a536870946 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a536870946 a552448589930 (by decide +kernel) r116)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a536870946 a536870946 ((0,0),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870946 a552448589930 ((0,1),false) (by decide +kernel) (by decide +kernel) r116)
  · exact Or.inl (branch_weaken a536870946 a536870946 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870946 a35031353510 ((0,3),false) (by decide +kernel) (by decide +kernel) r147)
  · exact Or.inl (branch_weaken a536870946 a536871458 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a536871458 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536870946 a536872994 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a536872994 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536870946 a536879138 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a536879138 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a536870946 a536903714 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a536903714 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536870946 a537002018 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a537002018 a137985925154 (by decide +kernel) r162))
  · exact Or.inl (branch_weaken a536870946 a537395234 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a537395234 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a536870946 a538968098 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a538968098 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536870946 a545259554 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a545259554 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536870946 a570425378 ((3,0),false) (by decide +kernel) (by decide +kernel) r28)
  · exact Or.inl (branch_weaken a536870946 a671088674 ((3,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a671088674 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a536870946 a536870946 ((3,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a536870946 a2684354594 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2684354594 a552448589930 (by decide +kernel) r116))
  · exact Or.inl (branch_weaken a536870946 a9126805538 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a9126805538 a661963939874 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((4,2),true)) (by decide +kernel) 1 (↑a661963939874) (by decide +kernel) (transport p5_40123 p4_0132 a551911719530 a661963939874 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a536870946 a34896609314 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34896609314 a35031353510 (by decide +kernel) r147))
  · exact Or.inl (branch_weaken a536870946 a137975824418 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137975824418 a137977960994 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a137977930394 a137977960994 (by decide +kernel) (by decide +kernel) r196)))
  · exact Or.inl (branch_weaken a536870946 a550292684834 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a550292684834 a552448589930 (by decide +kernel) r116))

def a134217768 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((3,1),false)}

def a134218280 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,0),false),((3,1),false)}

def a134219816 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,1),false),((3,1),false)}

def a134225960 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,2),false),((3,1),false)}

def a134250536 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((1,3),false),((3,1),false)}

def a134348840 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,0),false),((3,1),false)}

def a134742056 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,1),false),((3,1),false)}

def a136314920 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,2),false),((3,1),false)}

def a142606376 : Finset (Literal (Fin 5 × Fin 4)) := {((0,1),false),((0,2),false),((2,3),false),((3,1),false)}

theorem r367 : RobS (insert first (PHP 5 4)) 2 (↑a134217768 : Set (Literal (Fin 5 × Fin 4))) := by
  have previous : RobS (insert first (PHP 5 4)) 1 (↑a134217768 : Set (Literal (Fin 5 × Fin 4))) := (cube_mono a134217768 a552045936746 (by decide +kernel) r117)
  refine rob_succ_vars previous ?_
  rintro ⟨p,h⟩
  fin_cases p <;> fin_cases h
  · exact Or.inl (branch_weaken a134217768 a552045936746 ((0,0),false) (by decide +kernel) (by decide +kernel) r117)
  · exact Or.inl (branch_weaken a134217768 a134217768 ((0,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a134217768 ((0,2),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a8757838505 ((0,3),false) (by decide +kernel) (by decide +kernel) r155)
  · exact Or.inl (branch_weaken a134217768 a134218280 ((1,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134218280 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a134217768 a134219816 ((1,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134219816 a34504837160 (by decide +kernel) r180))
  · exact Or.inl (branch_weaken a134217768 a134225960 ((1,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a134225960 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a134217768 a134250536 ((1,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a134250536 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134217768 a134348840 ((2,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a134348840 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134217768 a134742056 ((2,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a134742056 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a134217768 a136314920 ((2,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a136314920 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a142606376 ((2,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a142606376 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134217768 a167772200 ((3,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a167772200 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134217768 a134217768 ((3,1),false) (by intro l hl; exact hl) (by decide +kernel) previous)
  · exact Or.inl (branch_weaken a134217768 a671088680 ((3,2),false) (by decide +kernel) (by decide +kernel) r27)
  · exact Or.inl (branch_weaken a134217768 a2281701416 ((3,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a2281701416 a552045936746 (by decide +kernel) r117))
  · exact Or.inl (branch_weaken a134217768 a8724152360 ((4,0),false) (by decide +kernel) (by decide +kernel) (cube_mono a8724152360 a8757838505 (by decide +kernel) r155))
  · exact Or.inl (branch_weaken a134217768 a34493956136 ((4,1),false) (by decide +kernel) (by decide +kernel) (cube_mono a34493956136 a34494522920 (by decide +kernel) (learned_transport p5_10234 p4_0123 first a34494490790 a34494522920 (by decide +kernel) (by decide +kernel) r199)))
  · exact Or.inl (branch_weaken a134217768 a137573171240 ((4,2),false) (by decide +kernel) (by decide +kernel) (cube_mono a137573171240 a140024750120 (by decide +kernel) (rob_add_satisfied (C := first) (l := ((3,2),true)) (by decide +kernel) 1 (↑a140024750120) (by decide +kernel) (transport p5_30124 p4_1032 a551911719530 a140024750120 (by decide +kernel) RUPResearch.KernelBase.r24))))
  · exact Or.inl (branch_weaken a134217768 a549890031656 ((4,3),false) (by decide +kernel) (by decide +kernel) (cube_mono a549890031656 a552045936746 (by decide +kernel) r117))

#print axioms r367

end RUPResearch.KernelDominance6

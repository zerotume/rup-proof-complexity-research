import OrbitCatalog
import KernelUP
import KernelPoolGood4

namespace RUPResearch.KernelCoverage

open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_meta_9208

open RUPResearch.KernelCertificate RUPResearch.CatalogCoverage RUPResearch.KernelPool

set_option maxRecDepth 4096

set_option maxHeartbeats 2000000

def reps : Finset (Clause (Fin 5 × Fin 4)) := {{((4,1),false),((4,2),false),((4,3),false)},{((3,3),true),((4,1),false),((4,2),false)},{((3,3),false),((4,1),false),((4,2),false)},{((3,3),false),((4,0),true),((4,1),true),((4,2),true)},{((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),false)},{((2,3),true),((3,2),false),((4,1),false)},{((2,3),false),((3,2),false),((4,1),false)},{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},{((0,0),false),((1,0),false)}}

def p4_0123 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![0,1,2,3] i,
    invFun := fun i => ![0,1,2,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_0132 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![0,1,3,2] i,
    invFun := fun i => ![0,1,3,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_0213 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![0,2,1,3] i,
    invFun := fun i => ![0,2,1,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_0231 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![0,2,3,1] i,
    invFun := fun i => ![0,3,1,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_0312 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![0,3,1,2] i,
    invFun := fun i => ![0,2,3,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_0321 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![0,3,2,1] i,
    invFun := fun i => ![0,3,2,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_1023 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![1,0,2,3] i,
    invFun := fun i => ![1,0,2,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_1032 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![1,0,3,2] i,
    invFun := fun i => ![1,0,3,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_1203 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![1,2,0,3] i,
    invFun := fun i => ![2,0,1,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_1230 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![1,2,3,0] i,
    invFun := fun i => ![3,0,1,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_1302 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![1,3,0,2] i,
    invFun := fun i => ![2,0,3,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_1320 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![1,3,2,0] i,
    invFun := fun i => ![3,0,2,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_2013 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![2,0,1,3] i,
    invFun := fun i => ![1,2,0,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_2031 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![2,0,3,1] i,
    invFun := fun i => ![1,3,0,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_2103 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![2,1,0,3] i,
    invFun := fun i => ![2,1,0,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_2130 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![2,1,3,0] i,
    invFun := fun i => ![3,1,0,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_2301 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![2,3,0,1] i,
    invFun := fun i => ![2,3,0,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_2310 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![2,3,1,0] i,
    invFun := fun i => ![3,2,0,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_3012 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![3,0,1,2] i,
    invFun := fun i => ![1,2,3,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_3021 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![3,0,2,1] i,
    invFun := fun i => ![1,3,2,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_3102 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![3,1,0,2] i,
    invFun := fun i => ![2,1,3,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_3120 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![3,1,2,0] i,
    invFun := fun i => ![3,1,2,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_3201 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![3,2,0,1] i,
    invFun := fun i => ![2,3,1,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p4_3210 : Equiv.Perm (Fin 4) :=
  { toFun := fun i => ![3,2,1,0] i,
    invFun := fun i => ![3,2,1,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_01234 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,1,2,3,4] i,
    invFun := fun i => ![0,1,2,3,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_01243 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,1,2,4,3] i,
    invFun := fun i => ![0,1,2,4,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_01324 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,1,3,2,4] i,
    invFun := fun i => ![0,1,3,2,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_01342 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,1,3,4,2] i,
    invFun := fun i => ![0,1,4,2,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_01423 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,1,4,2,3] i,
    invFun := fun i => ![0,1,3,4,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_01432 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,1,4,3,2] i,
    invFun := fun i => ![0,1,4,3,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_02134 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,2,1,3,4] i,
    invFun := fun i => ![0,2,1,3,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_02143 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,2,1,4,3] i,
    invFun := fun i => ![0,2,1,4,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_02314 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,2,3,1,4] i,
    invFun := fun i => ![0,3,1,2,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_02341 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,2,3,4,1] i,
    invFun := fun i => ![0,4,1,2,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_02413 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,2,4,1,3] i,
    invFun := fun i => ![0,3,1,4,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_02431 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,2,4,3,1] i,
    invFun := fun i => ![0,4,1,3,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_03124 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,3,1,2,4] i,
    invFun := fun i => ![0,2,3,1,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_03142 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,3,1,4,2] i,
    invFun := fun i => ![0,2,4,1,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_03214 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,3,2,1,4] i,
    invFun := fun i => ![0,3,2,1,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_03241 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,3,2,4,1] i,
    invFun := fun i => ![0,4,2,1,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_03412 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,3,4,1,2] i,
    invFun := fun i => ![0,3,4,1,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_03421 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,3,4,2,1] i,
    invFun := fun i => ![0,4,3,1,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_04123 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,4,1,2,3] i,
    invFun := fun i => ![0,2,3,4,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_04132 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,4,1,3,2] i,
    invFun := fun i => ![0,2,4,3,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_04213 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,4,2,1,3] i,
    invFun := fun i => ![0,3,2,4,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_04231 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,4,2,3,1] i,
    invFun := fun i => ![0,4,2,3,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_04312 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,4,3,1,2] i,
    invFun := fun i => ![0,3,4,2,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_04321 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![0,4,3,2,1] i,
    invFun := fun i => ![0,4,3,2,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_10234 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,0,2,3,4] i,
    invFun := fun i => ![1,0,2,3,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_10243 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,0,2,4,3] i,
    invFun := fun i => ![1,0,2,4,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_10324 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,0,3,2,4] i,
    invFun := fun i => ![1,0,3,2,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_10342 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,0,3,4,2] i,
    invFun := fun i => ![1,0,4,2,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_10423 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,0,4,2,3] i,
    invFun := fun i => ![1,0,3,4,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_10432 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,0,4,3,2] i,
    invFun := fun i => ![1,0,4,3,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_12034 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,2,0,3,4] i,
    invFun := fun i => ![2,0,1,3,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_12043 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,2,0,4,3] i,
    invFun := fun i => ![2,0,1,4,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_12304 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,2,3,0,4] i,
    invFun := fun i => ![3,0,1,2,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_12340 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,2,3,4,0] i,
    invFun := fun i => ![4,0,1,2,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_12403 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,2,4,0,3] i,
    invFun := fun i => ![3,0,1,4,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_12430 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,2,4,3,0] i,
    invFun := fun i => ![4,0,1,3,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_13024 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,3,0,2,4] i,
    invFun := fun i => ![2,0,3,1,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_13042 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,3,0,4,2] i,
    invFun := fun i => ![2,0,4,1,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_13204 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,3,2,0,4] i,
    invFun := fun i => ![3,0,2,1,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_13240 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,3,2,4,0] i,
    invFun := fun i => ![4,0,2,1,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_13402 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,3,4,0,2] i,
    invFun := fun i => ![3,0,4,1,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_13420 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,3,4,2,0] i,
    invFun := fun i => ![4,0,3,1,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_14023 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,4,0,2,3] i,
    invFun := fun i => ![2,0,3,4,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_14032 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,4,0,3,2] i,
    invFun := fun i => ![2,0,4,3,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_14203 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,4,2,0,3] i,
    invFun := fun i => ![3,0,2,4,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_14230 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,4,2,3,0] i,
    invFun := fun i => ![4,0,2,3,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_14302 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,4,3,0,2] i,
    invFun := fun i => ![3,0,4,2,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_14320 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![1,4,3,2,0] i,
    invFun := fun i => ![4,0,3,2,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_20134 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,0,1,3,4] i,
    invFun := fun i => ![1,2,0,3,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_20143 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,0,1,4,3] i,
    invFun := fun i => ![1,2,0,4,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_20314 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,0,3,1,4] i,
    invFun := fun i => ![1,3,0,2,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_20341 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,0,3,4,1] i,
    invFun := fun i => ![1,4,0,2,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_20413 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,0,4,1,3] i,
    invFun := fun i => ![1,3,0,4,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_20431 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,0,4,3,1] i,
    invFun := fun i => ![1,4,0,3,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_21034 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,1,0,3,4] i,
    invFun := fun i => ![2,1,0,3,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_21043 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,1,0,4,3] i,
    invFun := fun i => ![2,1,0,4,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_21304 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,1,3,0,4] i,
    invFun := fun i => ![3,1,0,2,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_21340 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,1,3,4,0] i,
    invFun := fun i => ![4,1,0,2,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_21403 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,1,4,0,3] i,
    invFun := fun i => ![3,1,0,4,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_21430 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,1,4,3,0] i,
    invFun := fun i => ![4,1,0,3,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_23014 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,3,0,1,4] i,
    invFun := fun i => ![2,3,0,1,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_23041 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,3,0,4,1] i,
    invFun := fun i => ![2,4,0,1,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_23104 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,3,1,0,4] i,
    invFun := fun i => ![3,2,0,1,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_23140 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,3,1,4,0] i,
    invFun := fun i => ![4,2,0,1,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_23401 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,3,4,0,1] i,
    invFun := fun i => ![3,4,0,1,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_23410 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,3,4,1,0] i,
    invFun := fun i => ![4,3,0,1,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_24013 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,4,0,1,3] i,
    invFun := fun i => ![2,3,0,4,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_24031 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,4,0,3,1] i,
    invFun := fun i => ![2,4,0,3,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_24103 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,4,1,0,3] i,
    invFun := fun i => ![3,2,0,4,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_24130 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,4,1,3,0] i,
    invFun := fun i => ![4,2,0,3,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_24301 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,4,3,0,1] i,
    invFun := fun i => ![3,4,0,2,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_24310 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![2,4,3,1,0] i,
    invFun := fun i => ![4,3,0,2,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_30124 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,0,1,2,4] i,
    invFun := fun i => ![1,2,3,0,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_30142 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,0,1,4,2] i,
    invFun := fun i => ![1,2,4,0,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_30214 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,0,2,1,4] i,
    invFun := fun i => ![1,3,2,0,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_30241 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,0,2,4,1] i,
    invFun := fun i => ![1,4,2,0,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_30412 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,0,4,1,2] i,
    invFun := fun i => ![1,3,4,0,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_30421 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,0,4,2,1] i,
    invFun := fun i => ![1,4,3,0,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_31024 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,1,0,2,4] i,
    invFun := fun i => ![2,1,3,0,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_31042 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,1,0,4,2] i,
    invFun := fun i => ![2,1,4,0,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_31204 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,1,2,0,4] i,
    invFun := fun i => ![3,1,2,0,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_31240 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,1,2,4,0] i,
    invFun := fun i => ![4,1,2,0,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_31402 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,1,4,0,2] i,
    invFun := fun i => ![3,1,4,0,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_31420 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,1,4,2,0] i,
    invFun := fun i => ![4,1,3,0,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_32014 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,2,0,1,4] i,
    invFun := fun i => ![2,3,1,0,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_32041 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,2,0,4,1] i,
    invFun := fun i => ![2,4,1,0,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_32104 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,2,1,0,4] i,
    invFun := fun i => ![3,2,1,0,4] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_32140 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,2,1,4,0] i,
    invFun := fun i => ![4,2,1,0,3] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_32401 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,2,4,0,1] i,
    invFun := fun i => ![3,4,1,0,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_32410 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,2,4,1,0] i,
    invFun := fun i => ![4,3,1,0,2] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_34012 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,4,0,1,2] i,
    invFun := fun i => ![2,3,4,0,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_34021 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,4,0,2,1] i,
    invFun := fun i => ![2,4,3,0,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_34102 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,4,1,0,2] i,
    invFun := fun i => ![3,2,4,0,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_34120 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,4,1,2,0] i,
    invFun := fun i => ![4,2,3,0,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_34201 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,4,2,0,1] i,
    invFun := fun i => ![3,4,2,0,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_34210 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![3,4,2,1,0] i,
    invFun := fun i => ![4,3,2,0,1] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_40123 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,0,1,2,3] i,
    invFun := fun i => ![1,2,3,4,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_40132 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,0,1,3,2] i,
    invFun := fun i => ![1,2,4,3,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_40213 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,0,2,1,3] i,
    invFun := fun i => ![1,3,2,4,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_40231 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,0,2,3,1] i,
    invFun := fun i => ![1,4,2,3,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_40312 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,0,3,1,2] i,
    invFun := fun i => ![1,3,4,2,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_40321 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,0,3,2,1] i,
    invFun := fun i => ![1,4,3,2,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_41023 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,1,0,2,3] i,
    invFun := fun i => ![2,1,3,4,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_41032 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,1,0,3,2] i,
    invFun := fun i => ![2,1,4,3,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_41203 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,1,2,0,3] i,
    invFun := fun i => ![3,1,2,4,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_41230 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,1,2,3,0] i,
    invFun := fun i => ![4,1,2,3,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_41302 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,1,3,0,2] i,
    invFun := fun i => ![3,1,4,2,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_41320 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,1,3,2,0] i,
    invFun := fun i => ![4,1,3,2,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_42013 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,2,0,1,3] i,
    invFun := fun i => ![2,3,1,4,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_42031 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,2,0,3,1] i,
    invFun := fun i => ![2,4,1,3,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_42103 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,2,1,0,3] i,
    invFun := fun i => ![3,2,1,4,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_42130 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,2,1,3,0] i,
    invFun := fun i => ![4,2,1,3,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_42301 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,2,3,0,1] i,
    invFun := fun i => ![3,4,1,2,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_42310 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,2,3,1,0] i,
    invFun := fun i => ![4,3,1,2,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_43012 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,3,0,1,2] i,
    invFun := fun i => ![2,3,4,1,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_43021 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,3,0,2,1] i,
    invFun := fun i => ![2,4,3,1,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_43102 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,3,1,0,2] i,
    invFun := fun i => ![3,2,4,1,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_43120 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,3,1,2,0] i,
    invFun := fun i => ![4,2,3,1,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_43201 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,3,2,0,1] i,
    invFun := fun i => ![3,4,2,1,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

def p5_43210 : Equiv.Perm (Fin 5) :=
  { toFun := fun i => ![4,3,2,1,0] i,
    invFun := fun i => ![4,3,2,1,0] i,
    left_inv := by decide +kernel, right_inv := by decide +kernel }

end RUPResearch.KernelCoverage

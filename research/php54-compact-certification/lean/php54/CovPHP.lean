import PHPFast
import MaskCores
import CovGeneric

/-!
PHP(5,4) instance of the generic coverage verifier (independent study, Claude,
2026-12-03). PHP-specific; contains no certificate data.

* `reps`: verbatim copy of the release catalog representatives (KernelCoverageData).
* Symmetries: grid permutations `(ep, eh) ∈ S5 × S4`, given by index into two tables of
  permutation codes (3 bits per pigeon image, 2 bits per hole image). Table entries
  are checked to be permutations once (`decide`), in the generated file.
* `GLm54`: the 45 PHP clauses as masks (rows, then collisions `i < r`, hole `j`).
* Leaf test: the trusted PHP witness check `rob0F` on the negated clause, with an
  untrusted unit-propagation proposer (`passF`).
-/

namespace PEqualNP.Outside.L_pcx_726

open PEqualNP.ProofComplexity PEqualNP.Search

section CovPHP

/-- Verbatim copy of the release definition (KernelCoverageData). -/
def reps : Finset (Clause (Fin 5 × Fin 4)) := {{((4,1),false),((4,2),false),((4,3),false)},{((3,3),true),((4,1),false),((4,2),false)},{((3,3),false),((4,1),false),((4,2),false)},{((3,3),false),((4,0),true),((4,1),true),((4,2),true)},{((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),false)},{((2,3),true),((3,2),false),((4,1),false)},{((2,3),false),((3,2),false),((4,1),false)},{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},{((0,0),false),((1,0),false)}}

/-- Masks of `reps`, in the same order. -/
def catM54 : List (ℕ × ℕ) :=
  [(0,917504),(32768,393216),(0,425984),(458752,32768),(974848,0),(968704,0),(51200,131072),
   (2048,147456),(0,149504),(15,0),(0,17)]

def collLL : List (List (Literal (Fin 5 × Fin 4))) :=
  (List.finRange 5).flatMap fun i => (List.finRange 5).flatMap fun r =>
    if i < r then (List.finRange 4).map fun j => [((i, j), false), ((r, j), false)] else []

def GLL : List (List (Literal (Fin 5 × Fin 4))) := rowLL ++ collLL

def GLm54 : List (ℕ × ℕ) :=
  [(15,0),(240,0),(3840,0),(61440,0),(983040,0),(0,17),(0,34),(0,68),(0,136),(0,257),(0,514),
   (0,1028),(0,2056),(0,4097),(0,8194),(0,16388),(0,32776),(0,65537),(0,131074),(0,262148),
   (0,524296),(0,272),(0,544),(0,1088),(0,2176),(0,4112),(0,8224),(0,16448),(0,32896),
   (0,65552),(0,131104),(0,262208),(0,524416),(0,4352),(0,8704),(0,17408),(0,34816),(0,65792),
   (0,131584),(0,263168),(0,526336),(0,69632),(0,139264),(0,278528),(0,557056)]

theorem GLm54_eq : GLm54 = GLL.map (fun d => (mP iv54 d, mN iv54 d)) := by decide +kernel

theorem GLL_php : ∀ d ∈ GLL, d.toFinset ∈ PHP 5 4 := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact rowLL_php d h
  · simp only [collLL, List.mem_flatMap, List.mem_finRange, true_and] at h
    obtain ⟨i, r, hr⟩ := h
    split at hr
    · rename_i hir
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
      refine Or.inr ⟨i, r, j, ne_of_lt hir, ?_⟩
      simp
    · simp at hr

/-- Field `p` of a pigeon code: `4·fp(p)` (5 bits per pigeon). Field `h` of a hole code:
`fh(h)` (2 bits per hole). -/
def fpc (pc p : ℕ) : ℕ := Nat.land (Nat.shiftRight pc (5 * p)) 31
def fhc (hc h : ℕ) : ℕ := Nat.land (Nat.shiftRight hc (2 * h)) 3

/-- Bit targets of the grid permutation: bit `4p+h` goes to `4·fp(p) + fh(h)`. -/
def tgtOf (pc hc : ℕ) : List ℕ :=
  [Nat.add (fpc pc 0) (fhc hc 0), Nat.add (fpc pc 0) (fhc hc 1), Nat.add (fpc pc 0) (fhc hc 2), Nat.add (fpc pc 0) (fhc hc 3),
   Nat.add (fpc pc 1) (fhc hc 0), Nat.add (fpc pc 1) (fhc hc 1), Nat.add (fpc pc 1) (fhc hc 2), Nat.add (fpc pc 1) (fhc hc 3),
   Nat.add (fpc pc 2) (fhc hc 0), Nat.add (fpc pc 2) (fhc hc 1), Nat.add (fpc pc 2) (fhc hc 2), Nat.add (fpc pc 2) (fhc hc 3),
   Nat.add (fpc pc 3) (fhc hc 0), Nat.add (fpc pc 3) (fhc hc 1), Nat.add (fpc pc 3) (fhc hc 2), Nat.add (fpc pc 3) (fhc hc 3),
   Nat.add (fpc pc 4) (fhc hc 0), Nat.add (fpc pc 4) (fhc hc 1), Nat.add (fpc pc 4) (fhc hc 2), Nat.add (fpc pc 4) (fhc hc 3)]

theorem tgtOf_getD (pc hc : ℕ) (p : Fin 5) (h : Fin 4) :
    (tgtOf pc hc).getD (iv54 (p, h)) 0 = fpc pc p + fhc hc h := by
  fin_cases p <;> fin_cases h <;> rfl

def sym54 (PT HT : List ℕ) (c : ℕ) : Option (List ℕ) :=
  match nth? PT (Nat.mod c 120) with
  | none => none
  | some pc =>
    match nth? HT (Nat.div c 120) with
    | none => none
    | some hc => some (tgtOf pc hc)

/-- Trusted leaf test: a verified PHP witness for the negated clause. -/
def leafB54 (A : ℕ × ℕ) : Bool := rob0F (A.2, A.1) (passF 2 (A.2, A.1))

def spec54 (PT HT : List ℕ) (TR : ℕ) (tbl : List (List ℕ)) : CovSpec :=
  (20, 2880, TR, 16, sym54 PT HT, catM54, GLm54, leafB54, tbl)

theorem iv54_lt (v : Fin 5 × Fin 4) : iv54 v < 20 := by
  have := v.1.isLt; have := v.2.isLt; simp only [iv54]; omega

theorem iv54_surj : ∀ i < 20, ∃ v : Fin 5 × Fin 4, iv54 v = i := by
  intro i hi
  exact ⟨(⟨i / 4, by omega⟩, ⟨i % 4, by omega⟩), by simp only [iv54]; omega⟩

theorem perm_of_code {k : ℕ} (f : ℕ → ℕ) (h1 : ∀ i : Fin k, f i < k)
    (h2 : ∀ i j : Fin k, f i = f j → i = j) :
    ∃ e : Equiv.Perm (Fin k), ∀ i : Fin k, (e i).val = f i := by
  let g : Fin k → Fin k := fun i => ⟨f i, h1 i⟩
  have inj : Function.Injective g := fun i j e => h2 i j (congrArg Fin.val e)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), fun i => rfl⟩

theorem mem_orbit_self {M : Clause (Fin 5 × Fin 4)} (h : M ∈ reps) :
    M ∈ RUPResearch.CatalogCoverage.OrbitCatalog reps := by
  refine ⟨M, h, Equiv.refl _, Equiv.refl _, ?_⟩
  ext l
  rw [mem_clause_iff]
  simp

theorem ok54 (PT HT : List ℕ) (TR : ℕ) (tbl : List (List ℕ))
    (hPT : ∀ pc ∈ PT, (∀ i : Fin 5, fpc pc i % 4 = 0 ∧ fpc pc i / 4 < 5) ∧
      ∀ i j : Fin 5, fpc pc i = fpc pc j → i = j)
    (hHT : ∀ hc ∈ HT, (∀ i : Fin 4, fhc hc i < 4) ∧ ∀ i j : Fin 4, fhc hc i = fhc hc j → i = j) :
    CovOK (spec54 PT HT TR tbl) (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps)
      iv54 vars54 := by
  unfold CovOK
  refine ⟨mem_vars54, iv54_inj, iv54_lt, iv54_surj, ?_, ?_, ?_, ?_⟩
  · intro c tgt h
    simp only [CovSpec.sym, spec54, sym54] at h
    split at h
    · cases h
    · rename_i pc hpc
      split at h
      · cases h
      · rename_i hc hhc
        cases h
        have hP := hPT pc (nth?_mem hpc)
        obtain ⟨ep, hep⟩ := perm_of_code (fun i => fpc pc i / 4) (fun i => (hP.1 i).2)
          (fun i j e => hP.2 i j (by have := (hP.1 i).1; have := (hP.1 j).1; omega))
        obtain ⟨eh, heh⟩ := perm_of_code (fhc hc) (hHT hc (nth?_mem hhc)).1 (hHT hc (nth?_mem hhc)).2
        refine ⟨rfl, Equiv.prodCongr ep eh,
          L_meta_9208.Renaming.formula_php ep eh, fun M hM => ⟨?_, ?_⟩, ?_⟩
        · exact RUPResearch.CatalogCoverage.orbit_map reps ep eh hM
        · rw [Equiv.prodCongr_symm]
          exact RUPResearch.CatalogCoverage.orbit_map reps ep.symm eh.symm hM
        · rintro ⟨p, q⟩
          rw [tgtOf_getD]
          simp only [iv54, Equiv.prodCongr_apply, Prod.map_apply, hep, heh]
          have := (hP.1 p).1
          omega
  · have h : ∀ m ∈ catM54, decC iv54 vars54 m ∈ reps := by decide +kernel
    intro m hm
    exact mem_orbit_self (h m hm)
  · intro c hc
    simp only [CovSpec.GLm, spec54] at hc
    rw [GLm54_eq] at hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    refine ⟨d.toFinset, GLL_php d hd, fun l => ?_⟩
    rw [denP_masks iv54 iv54_inj d]
    simp
  · intro A h
    simp only [CovSpec.leafB, spec54, leafB54] at h
    apply not_rup_of_rob0
    rw [← denP_swap iv54 mem_vars54 A]
    exact rob0F_sound _ _ h

end CovPHP

end PEqualNP.Outside.L_pcx_726

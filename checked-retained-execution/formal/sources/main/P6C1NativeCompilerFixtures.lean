import P6C1NativeCompiler

/-! Executable finite regressions: the original F1 row lookup feeds an
AND/NOT circuit with fan-out, including a gate that reads the same
earlier producer twice. The truth tables are independently spelled out
and checked in Nat and at working precision 2. -/
namespace Paper6.C1.Regression

open F5R60 F5R61
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option Elab.async false

def vertices : Listing (Fin 2) where
  elems := [0,1]
  once := by decide
  all := by decide

def emptyListing : Listing Empty where
  elems := []
  once := by simp
  all := by intro a; exact nomatch a

def topology : RequestGraph (Fin 2) Empty Empty where
  left := Empty.elim
  right := Empty.elim
  first := Empty.elim
  second := Empty.elim
  third := Empty.elim
  available := fun _ => false
  edgeActive := Empty.elim
  tripleActive := Empty.elim

def bits (x y : Bool) : Fin 2 → Bool :=
  Fin.cases x (fun _ => y)

def bothInputs : BoolCircuit (Fin 2) 2 :=
  .snoc (.snoc .nil (.input 0)) (.input 1)

def sharedDag : BoolCircuit (Fin 2) 6 :=
  let c := bothInputs.snoc (.conj 0 1)
  let d := c.snoc (.neg 2)
  let e := d.snoc (.conj 2 2)
  e.snoc (.neg 3)

def literalOrder : Fin 2 × Bool ≃ Fin 4 where
  toFun q := if q.1 = 0 then (if q.2 then 1 else 0) else if q.2 then 3 else 2
  invFun k := if k=0 then (0,false) else if k=1 then (0,true) else if k=2 then (1,false) else (1,true)
  left_inv := by decide +revert
  right_inv := by decide +revert

def natRun (x y : Bool) (i : Fin 6) : ℕ × ℕ :=
  runPreloaded sharedDag literalOrder
    (fun key => (originalF1Table topology vertices emptyListing emptyListing).rail
      (bits x y) key.1 key.2) i

def modRun (x y : Bool) (i : Fin 6) : ZMod 2 × ZMod 2 :=
  runPreloaded sharedDag literalOrder
    (fun key => (originalF1Table topology vertices emptyListing emptyListing).rail
      (bits x y) key.1 key.2) i

theorem physical_shared_dag_four_input_rows :
    natRun false false 2 = (0,1) ∧ natRun false true 2 = (0,1) ∧
    natRun true false 2 = (0,1) ∧ natRun true true 2 = (1,0) ∧
    natRun false false 3 = (1,0) ∧ natRun false true 3 = (1,0) ∧
    natRun true false 3 = (1,0) ∧ natRun true true 3 = (0,1) ∧
    natRun false false 4 = (0,1) ∧ natRun true true 4 = (1,0) ∧
    natRun false false 5 = (0,1) ∧ natRun true true 5 = (1,0) := by
  decide

theorem physical_shared_dag_one_bit_words :
    modRun false false 5 = (0,1) ∧ modRun false true 5 = (0,1) ∧
    modRun true false 5 = (0,1) ∧ modRun true true 5 = (1,0) := by
  decide

theorem physical_shared_dag_charges :
    (rawKeyStream literalOrder).toArray.size = 4 ∧
    (compile sharedDag).slots = 6 ∧ mulCount (compile sharedDag).code = 4 ∧
    addCount (compile sharedDag).code = 2 := by
  decide

#print axioms physical_shared_dag_four_input_rows
#print axioms physical_shared_dag_one_bit_words
#print axioms physical_shared_dag_charges

end Paper6.C1.Regression


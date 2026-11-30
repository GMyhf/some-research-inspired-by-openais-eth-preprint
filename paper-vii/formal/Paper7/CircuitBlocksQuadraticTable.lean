import Paper7.CircuitBlocksPlacedMixed

/-! Build a Boolean gate table from every coefficient of a supplied
quadratic form. The table includes zeros and has a quadratic record
bound, independent of which coefficients vanish. -/

namespace Paper7.CircuitBlocks.Control
open SharedCircuit TruthCNF TruthComposition QuadraticVerifier QuadraticVerifier.SelectedIndex
open scoped BigOperators

def input (i : I) : Circuit I := ⟨1,.push .empty (.input i),0⟩

def charValue (c : Circuit I) (x : I→Bool) := bitEquiv (c.eval x)

theorem xor_bit (a b : Bool) : bitEquiv (a.xor b)=bitEquiv a+bitEquiv b := by decide +revert
theorem and_bit (a b : Bool) : bitEquiv (a && b)=bitEquiv a*bitEquiv b := by decide +revert

def scaleCircuit (e : F) (q : Circuit I) := combine (·&&·) (constant (bitEquiv.symm e)) q

theorem scale_value (e : F) (q : Circuit I) (x : I→Bool) :
    charValue (scaleCircuit e q) x=e*charValue q x := by
  rw [charValue,scaleCircuit,combine_eval,and_bit]
  change bitEquiv (bitEquiv.symm e)*_=_
  rw [Equiv.apply_symm_apply]
  rfl

def xorMany : List (Circuit I)→Circuit I
  | [] => constant false
  | q::qs => combine Bool.xor q (xorMany qs)

theorem xor_eval (t : List (Circuit I)) (x : I→Bool) :
    charValue (xorMany t) x=(t.map (fun q => charValue q x)).sum := by
  induction t with
  | nil => rfl
  | cons q qs ih =>
    rw [xorMany,charValue,combine_eval,xor_bit]
    exact congrArg (fun a => charValue q x+a) ih

theorem xor_length (t : List (Circuit I)) :
    (xorMany t).length=(t.map Circuit.length).sum+t.length+1 := by
  induction t with
  | nil => rfl
  | cons q qs ih => simp [xorMany,combine_length,ih]; omega

def table (q : Poly n) : Circuit (Fin n) :=
  let lin (i : Fin n) := scaleCircuit (q.l i) (input i)
  let row (i : Fin n) := xorMany (List.ofFn (fun j => scaleCircuit (q.q i j) (combine (·&&·) (input j) (input i))))
  combine Bool.xor (combine Bool.xor (constant (bitEquiv.symm q.c)) (xorMany (List.ofFn lin)))
    (xorMany (List.ofFn row))

theorem table_value (q : Poly n) (x : Fin n→Bool) :
    charValue (table q) x=q.eval (fun i => bitEquiv (x i)) := by
  have add (a b : Circuit (Fin n)) : charValue (combine Bool.xor a b) x=charValue a x+charValue b x :=
    congrArg bitEquiv (combine_eval _ _ _ _)|>.trans (xor_bit ..)
  have mul (i j : Fin n) : charValue (combine (·&&·) (input j) (input i)) x=bitEquiv (x j)*bitEquiv (x i) :=
    congrArg bitEquiv (combine_eval _ _ _ _)|>.trans (and_bit ..)
  simp only [table,add,xor_eval,List.map_ofFn,List.sum_ofFn,Function.comp_apply,scale_value,mul,
    Poly.eval,dot,bil,Finset.sum_mul,mul_assoc]
  change bitEquiv (bitEquiv.symm q.c)+_+_=_
  rw [Equiv.apply_symm_apply]
  rfl

theorem table_length (q : Poly n) : (table q).length=6*n^2+6*n+5 := by
  simp [table,combine_length,xor_length,scaleCircuit,List.map_ofFn,List.sum_ofFn,input,constant]
  ring

def point (v : Fin b→Bool) : Circuit (Fin b) :=
  all (List.ofFn (fun i => combine (·==·) (input i) (constant (v i))))

theorem point_exact (v x : Fin b→Bool) :
    ((point v).eval x=true ↔ x=v) ∧ (point v).length=4*b+1 := by
  constructor
  · simp only [point,all_eval,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,
      combine_eval]
    change (∀i,(x i==v i)=true) ↔ _
    simp [funext_iff]
  · simp [point,all_length,List.map_ofFn,List.sum_ofFn,combine_length,input,constant]
    omega

end Paper7.CircuitBlocks.Control
#print axioms Paper7.CircuitBlocks.Control.table_value
#print axioms Paper7.CircuitBlocks.Control.table_length
#print axioms Paper7.CircuitBlocks.Control.point_exact

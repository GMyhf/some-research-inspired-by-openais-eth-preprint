import Paper7.NormalBarrierSparseWalshCIWork
import Paper7.NormalBarrierSparseWalshCIProgram

/-! Materialized binary dot products implement the hash and its
transpose. The original topological circuit is evaluated gate by
gate with a materialized table of prior results. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier TraceSlices QuotientRecovery BinaryBasis Condenser CircuitEncoding SharedCircuit Finset
open scoped BigOperators

def dotLoop (x y : X n) : List (Fin n)→Job F
  | []=>(0,1)
  | i::xs=>let u:=dotLoop x y xs;(x i*y i+u.1,u.2+4)

theorem dot_loop (x y : X n) (xs : List (Fin n)) :
    dotLoop x y xs=((xs.map (fun i=>x i*y i)).sum,1+4*xs.length) := by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>simp only [dotLoop,ih,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one];congr 1

def dotJob (x y : X n) := dotLoop x y (List.ofFn (fun i:Fin n=>i))

theorem dotted (x y : X n) : dotJob x y=(dot x y,1+4*n) := by
  rw [dotJob,dot_loop,List.map_ofFn,List.sum_ofFn,List.length_ofFn];rfl

def lanes (f : Fin r→Job F) : Job (X r) :=
  let table:=Vector.ofFn f
  (fun i=>(table[i.val]'i.isLt).1,1+∑i:Fin r,((table[i.val]'i.isLt).2+2))

theorem lanes_at (f : Fin r→Job F) (i : Fin r) : (lanes f).1 i=(f i).1 := by simp [lanes]

theorem lanes_cost (f : Fin r→Job F) (C : ℕ) (fc : ∀i,(f i).2≤C) : (lanes f).2≤1+r*(C+2) := by
  unfold lanes;simp only [Vector.getElem_ofFn]
  have bd:=sum_le_sum (s:=univ) (fun i _=>Nat.add_le_add_right (fc i) 2)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using Nat.add_le_add_left bd 1

def hashJob (M : Blocks w m d) (x : X w) :=
  lanes (fun j:Fin (m*d)=>dotJob (fun i=>bitColumn M i j) x)
def transposeJob (M : Blocks w m d) (x : X (m*d)) :=
  lanes (fun i:Fin w=>dotJob x (bitColumn M i))

theorem hash_exact (M : Blocks w m d) (x : X w) : (hashJob M x).1=matrix M x := by
  funext j
  rw [hashJob,lanes_at,dotted]
  change dot (fun i=>bitColumn M i j) x=dot (entry (BinaryBasis.packed (fun i=>bitColumn M i j))) x
  exact congrArg (fun v=>dot v x) (funext (entry_packed _)).symm

theorem transpose_value (M : Blocks w m d) (x : X (m*d)) : (transposeJob M x).1=backward M x := by
  funext i;rw [transposeJob,lanes_at,dotted];rfl

theorem hash_price (M : Blocks w m d) (x : X w) : (hashJob M x).2≤1+(m*d)*(1+4*w+2) :=
  lanes_cost _ _ (fun _=>by rw [dotted])
theorem transpose_price (M : Blocks w m d) (x : X (m*d)) : (transposeJob M x).2≤1+w*(1+4*(m*d)+2) :=
  lanes_cost _ _ (fun _=>by rw [dotted])

def gates (x : I→Bool) : {n : ℕ}→Program (Op I) n→Job (Vector Bool n)
  | _,.empty=>(Vector.replicate 0 false,1)
  | _,.push p g=>
    let last:=gates x p
    let old:=fun i=>last.1[i.val]'i.isLt
    let bit:=Op.value x g old
    (Vector.ofFn (Fin.cases bit old),last.2+last.1.size+g.parents.length+4)

theorem gate_table (x : I→Bool) (p : Program (Op I) n) :
    (∀i:Fin n,(gates x p).1[i.val]'i.isLt=p.run (Op.value x) i) ∧ (gates x p).2≤(n+2)^2*4 := by
  induction p with
  | empty=>exact ⟨fun i=>i.elim0,by change 1≤(0+2)^2*4;decide⟩
  | @push n p g ih=>
    let old:=fun i:Fin n=>(gates x p).1[i.val]'i.isLt
    have eq:old=p.run (Op.value x):=funext ih.1
    refine ⟨?_,?_⟩
    · intro i;simp only [gates,Vector.getElem_ofFn];change Fin.cases (motive:=fun _=>Bool) (Op.value x g old) old i=_
      rw [eq];rfl
    · have cap:=ih.2;have fan:=g.fanin
      simp only [gates,Vector.size];nlinarith only [cap,fan,Nat.zero_le n]

def evaluate (c : Circuit (Fin w)) (x : Fin w→Bool) : Job Bool :=
  let inputs:=Vector.ofFn x
  let readInput:=fun i:Fin w=>inputs[i.val]'i.isLt
  let hist:=gates readInput c.table
  (Sum.elim readInput (fun i=>hist.1[i.val]'i.isLt) c.output,hist.2+w+2)

theorem evaluated (c : Circuit (Fin w)) (x : Fin w→Bool) :
    (evaluate c x).1=c.eval x ∧ (evaluate c x).2≤(c.gates+2)^2*4+w+2 := by
  simp only [evaluate,Vector.getElem_ofFn]
  have eq:=funext (gate_table x c.table).1
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add_right (gate_table x c.table).2 w) 2⟩
  change Sum.elim x (fun i:Fin c.gates=>(gates x c.table).1[i.val]'i.isLt) c.output=_
  rw [eq];rfl

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.hash_exact
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.evaluated

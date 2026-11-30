import Paper7.CircuitOracleGateFile

/-! Whole original oracle DAG execution as an adaptive query tree.
Every arbitrary Boolean operation and ordered gate-argument list is
evaluated on the same predecessor table as the direct source run. -/

namespace Paper7.CircuitLanguages.Relativized
open Hidden

namespace Depth
def bound : Tree A O→ℕ
  | .done _ => 0
  | .call _ f => max (bound (f false)) (bound (f true))+1

theorem side (f : Bool→Tree A O) (b : Bool) : bound (f b)≤max (bound (f false)) (bound (f true)) := by
  cases b
  · exact Nat.le_max_left ..
  · exact Nat.le_max_right ..

theorem reads (p : Tree A O) (f : A→Bool) : Tree.reads f p≤bound p := by
  induction p with
  | done => rfl
  | call a k ih => exact Nat.succ_le_succ ((ih (f a)).trans (side k _))

theorem bind (p : Tree A O) (f : O→Tree A R) (c : ℕ) (small : ∀v,bound (f v)≤c) :
    bound (p.bind f)≤bound p+c := by
  induction p with
  | done v => simpa [Tree.bind,bound] using small v
  | call a k ih =>
    change max _ _+1≤max _ _+1+c
    rw [Nat.add_right_comm _ 1 c]
    exact Nat.succ_le_succ (max_le ((ih false).trans (Nat.add_le_add_right (side k false) c))
      ((ih true).trans (Nat.add_le_add_right (side k true) c)))

theorem multiply (p : Tree A O) (look : A→Tree B Bool) (c : ℕ) (small : ∀a,bound (look a)≤c) :
    bound (TreeSub.replace p look)≤bound p*c := by
  induction p with
  | done => simp [TreeSub.replace,bound]
  | call a k ih =>
    change bound ((look a).bind _)≤(max _ _+1)*c
    rw [Nat.succ_mul,Nat.add_comm]
    exact (bind _ _ _ (fun b => (ih b).trans (Nat.mul_le_mul_right c (side k b)))).trans
      (Nat.add_le_add_right (small a) _)

end Depth
namespace Gates
open SharedCircuit

def evalTable (x : Fin w→Bool) : {n : ℕ}→Program (Op w) n→Tree Word (Fin n→Bool)
  | _,.empty => .done Fin.elim0
  | _,.push p g => (evalTable x p).bind (fun prev => match g with
    | .ordinary op => .done (Fin.cons (op.value x prev) prev)
    | .ask ports => .call (ports.map (line x prev)) (fun b => .done (Fin.cons b prev)))

theorem table_value (A : Word→Bool) (x : Fin w→Bool) (p : Program (Op w) n) :
    Tree.value A (evalTable x p)=p.run (Op.value A x) := by
  induction p with
  | empty => rfl
  | push p g ih => rw [evalTable,(Tree.bind_exact ..).1,ih]; cases g <;> rfl

theorem table_depth (x : Fin w→Bool) (p : Program (Op w) n) : Depth.bound (evalTable x p)≤n := by
  induction p with
  | empty => rfl
  | push p g ih =>
    rw [evalTable]
    exact (Depth.bind _ _ 1 (fun _ => by cases g <;> simp [Depth.bound])).trans (Nat.succ_le_succ ih)

def evaluate (c : Circuit w) (x : Fin w→Bool) : Tree Word Bool :=
  (evalTable x c.table).bind (fun prev => .done (Sum.elim x prev c.output))

theorem evaluated (A : Word→Bool) (c : Circuit w) (x : Fin w→Bool) :
    Tree.value A (evaluate c x)=c.value A x := by
  rw [evaluate,(Tree.bind_exact ..).1,table_value]
  rfl

theorem cost (c : Circuit w) (x : Fin w→Bool) : Depth.bound (evaluate c x)≤c.gates := by
  have z := Depth.bind (evalTable x c.table) (fun prev => .done (Sum.elim x prev c.output)) 0 (fun _ => le_rfl)
  exact z.trans (by simpa using table_depth x c.table)

def total (c : Circuit w) : List (Fin (2^w))→Tree Word ℕ
  | [] => .done 0
  | i::is => (evaluate c ((ExposedDigit.bitWord w).symm i)).bind (fun b =>
    (total c is).bind (fun r => .done (b.toNat+r)))

theorem sum_value (A : Word→Bool) (c : Circuit w) (is : List (Fin (2^w))) :
    Tree.value A (total c is)=(is.map (fun i => (c.value A ((ExposedDigit.bitWord w).symm i)).toNat)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [total,(Tree.bind_exact ..).1,Tree.value,evaluated,ih,List.map_cons,List.sum_cons]

theorem sum_depth (c : Circuit w) (is : List (Fin (2^w))) : Depth.bound (total c is) ≤ is.length*c.gates := by
  induction is with
  | nil => simp [total,Depth.bound]
  | cons i is ih =>
    rw [total,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply (Depth.bind _ _ _ ?_).trans (Nat.add_le_add_right (cost c _) _)
    intro b
    exact (Depth.bind _ _ 0 (fun _ => le_rfl)).trans (by simpa using ih)

end Gates
end Paper7.CircuitLanguages.Relativized
#print axioms Paper7.CircuitLanguages.Relativized.Depth.multiply
#print axioms Paper7.CircuitLanguages.Relativized.Gates.sum_depth

import Paper7.GlobalParityGateBlocks
import Paper7.GlobalParityRootRecords

/-! The root-clock program prints its source variables in their original
order. The two final NANDs for each tested digit count all rows belonging
to the still-open suffix of the original conjunction. -/
namespace Paper7.GlobalParityRootSchedule
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks
open GlobalParityWeightedPositions GlobalParityGateBlocks GlobalParityClockSchedule GlobalParityTruthRecords
open GlobalParityRootRecords
def tail_ (j:ℕ):List (Row I):=[nand (4*j+1) 0,nand 0 0]
theorem closed (f:Fin k→I):
    records (List.ofFn f)=loop_ k (fun j=>[.input (f j),nand 0 0])++[.constant true]++loop_ k (fun j=>tail_ j.val):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [List.ofFn_succ,records,front,back (fun j=>tail_ j.val),ih,List.length_ofFn]
    simp only [Fin.coe_castSucc,Fin.val_last,List.append_assoc];rfl
def heads (b k:Term d):Code d:=.each k (lines [.input (b.up.plus (idx _)),.bin (fun x y=>!(x && y)) (.constant 0) (.constant 0)])
def tails (k:Term d):Code d:=.each k (lines [.bin (fun x y=>!(x && y)) (((literal_ 4).times (idx _)).plus (.constant 1)) (.constant 0),
    .bin (fun x y=>!(x && y)) (.constant 0) (.constant 0)])
def root (b k:Term d):Code d:=.append (.append (heads b k) (line (.constant true))) (tails k)
theorem original (b k:Term d) (v:Fin d→ℕ):
    (root b k).denote val_ v=records (List.ofFn (fun j:Fin (k.eval v)=>b.eval v+j.val)):=by
  rw [closed]
  have h:(heads b k).denote val_ v=loop_ (k.eval v) (fun j=>[Row.input (b.eval v+j.val),nand 0 0]):=by
    apply each_ v rfl;intro j;rw [rows]
    change [Row.input (b.up.eval (extend v j.val)+(idx d).eval (extend v j.val)),nand 0 0]=_
    rw [Term.lifted,idx_val]
  have t:(tails k).denote val_ v=loop_ (k.eval v) (fun j=>tail_ (I:=ℕ) j.val):=by
    apply each_ v rfl;intro j;rw [rows]
    change [nand (((literal_ 4).times (idx d)).eval (extend v j.val)+1) 0,nand 0 0]=_
    rw [Term.times_value,idx_val];rfl
  change ((heads b k).denote val_ v++[_])++(tails k).denote val_ v=_
  rw [h,t];rfl
#print axioms original
end Paper7.GlobalParityRootSchedule


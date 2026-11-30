import Paper7.GlobalParityDimensionPlan
import Paper7.GlobalParityPaddedCount

/-! A public row program for every selected or forced padded arc. Its only
nonconstant input reads are literal old matrix cells at row*d+column. -/
namespace Paper7.GlobalParityPaddedRows
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open DNNF.Explicit.PinnedFile
def succ_ (x:Term k):=x.plus (.constant 1)
def lt_ (x y:Term k) (a b:ReadPlan k):ReadPlan k:=.atLE (succ_ x) y a b
def eq_ (x y:Term k) (a b:ReadPlan k):ReadPlan k:=.when_ (.eq x y) a b
theorem lt_bits (x y:Term k) (a b:ReadPlan k) (v:Fin k→ℕ) (m:ℤ→Bool):
    (lt_ x y a b).bits v m=if x.eval v<y.eval v then a.bits v m else b.bits v m:=at_le .. 
theorem eq_bits (x y:Term k) (a b:ReadPlan k) (v:Fin k→ℕ) (m:ℤ→Bool):
    (eq_ x y a b).bits v m=if x.eval v=y.eval v then a.bits v m else b.bits v m:=by
  classical
  change (ReadPlan.when_ _ _ _).bits _ _=_
  rw [selected];by_cases h:x.eval v=y.eval v
  · rw [if_pos h,if_pos (show (Test.eq x y).holds v from h)]
  · rw [if_neg h,if_neg (show ¬(Test.eq x y).holds v from h)]
def row (d P i j z o:Term k):ReadPlan k:=
  let row0:=i.times d;let no:=ReadPlan.cell z;let yes:=ReadPlan.cell o
  let from0:=ReadPlan.cell row0
  lt_ i d
    (eq_ j (.constant 0) (eq_ P d from0 no)
      (lt_ j d (.cell (row0.plus j)) (eq_ j d from0 no)))
    (lt_ (succ_ i) P (eq_ j (succ_ i) yes no)
      (eq_ (succ_ i) P (eq_ j (.constant 0) yes no) no))
theorem read_ (d P i j z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (k_:ℕ) (len:P.eval v=d.eval v+k_)
    (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (row d P i j z o).bits v m=[GlobalParityPaddingGraph.bit (d.eval v) k_ (fun x y=>m (x*d.eval v+y:ℕ)) (i.eval v) (j.eval v)]:=by
  classical
  simp only [row,lt_bits,eq_bits,cell_bit,Term.times_value,GlobalParityPaddingGraph.bit,lo,hi]
  simp only [Term.plus,Term.eval,Bin.eval,succ_,len,Nat.add_zero,Term.times_value]
  split_ifs <;> simp_all;omega
def array (d P z o:Term k):ReadPlan k:=
  grid P (row d.up.up P.up.up index.up index z.up.up o.up.up)
def dense (n:ℕ) (g:ℕ→ℕ→Bool):=(List.range n).flatMap (fun i=>(List.range n).map (g i))
theorem grid_ (d P z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (k_:ℕ) (cap:P.eval v=d.eval v+k_)
    (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (array d P z o).bits v m=dense (P.eval v) (GlobalParityPaddingGraph.bit (d.eval v) k_ (fun x y=>m (x*d.eval v+y:ℕ))):=by
  let g:=GlobalParityPaddingGraph.bit (d.eval v) k_ (fun x y=>m (x*d.eval v+y:ℕ))
  calc
    _=(List.range (P.eval v)).flatMap (fun x=>(List.range (P.eval v)).flatMap (fun y=>[g x y])):=by
      apply grid_bits;intro i _ j _
      let u:=extend (extend v i) j
      have z:=read_ d.up.up P.up.up index.up index z.up.up o.up.up u m k_
        (by simpa only [u,Term.lifted] using cap) (by simpa only [u,Term.lifted] using lo) (by simpa only [u,Term.lifted] using hi)
      simpa only [u,g,Term.lifted,index_value] using z
    _=_:=by unfold dense;apply List.flatMap_congr;intro x _;exact singletons .. 
#print axioms read_
#print axioms grid_
end Paper7.GlobalParityPaddedRows

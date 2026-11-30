import Paper7.AlgebraPermissionCoordinatePrinter
import Paper7.AlgebraPermissionCoordinateInput

/-! A single fixed printing and executing multitape machine computes
any selected coordinate of the rectangular finite-word convolution
from the full raw input bits. Its constants precede every dimension. -/
namespace Paper7.PermissionCoordinateMachine
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
  PermissionCoordinateGrid PermissionCoordinateInput PermissionCoordinateSweep PermissionCoordinateBlocks
open scoped BigOperators

def work {w:ℕ} (q k:ℕ) (x y:ℕ→ℕ→Word w) (c:ℕ→ℕ→ℕ→Word w) (u:Key):Three (Word w):=
  (x u.1 u.2.1,y (q-u.1) u.2.2,c u.2.1 u.2.2 k)
def value {w:ℕ} (e q k:ℕ) (x y:ℕ→ℕ→Word w) (c:ℕ→ℕ→ℕ→Word w):Word w:=
  ∑r∈Finset.range (q+1),∑i∈Finset.range e,∑j∈Finset.range e,(x r i*y (q-r) j)*c i j k

theorem list_sum {S:Type} [AddCommMonoid S] (f:ℕ→S) (n:ℕ):((List.range n).map f).sum=∑i∈Finset.range n,f i:=by
  induction n with
  | zero=>simp
  | succ n ih=>simp only [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih,List.map_cons,
                            List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem flat_sum {I S:Type} [AddCommMonoid S] (f:ℕ→List I) (z:I→S) (n:ℕ):
    (((List.range n).flatMap f).map z).sum=∑i∈Finset.range n,((f i).map z).sum:=by
  induction n with
  | zero=>simp
  | succ n ih=>simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.map_append,List.sum_append,
                            Finset.sum_range_succ,ih]

theorem eval_sum {w:ℕ} (e q k:ℕ) (x y:ℕ→ℕ→Word w) (c:ℕ→ℕ→ℕ→Word w):
    ((grid e q).map (term (work q k x y c))).sum=value e q k x y c:=by
  unfold grid value;rw [flat_sum]
  apply Finset.sum_congr rfl;intro r _;unfold slice;rw [flat_sum]
  apply Finset.sum_congr rfl;intro i _;unfold row;rw [List.map_map,list_sum];rfl

abbrev answer (w ell e q:ℕ):=spot w (bank w ell e) ((q+1)*(e*e))

theorem actual (w ell e q k:ℕ) (hq:q<ell) (hk:k<e) (x y:ℕ→ℕ→Word w) (c:ℕ→ℕ→ℕ→Word w):
    let m:=memory (data_ w ell e x y c)
    let out:=rows 0 m (code_ w ell e q k)
    (∀j:ℕ,j<bank w ell e → out j=m j) ∧ view out (answer w ell e q) w=encode w (value e q k x y c):=by
  let m:=memory (data_ w ell e x y c)
  have data:=source w ell e x y c
  have valid:∀u∈grid e q,ready m (bank w ell e) (addr w ell e q k) (work q k x y c) u:=by
    intro u hu;obtain ⟨rr,ii,jj⟩:=PermissionCoordinateGrid.bounds hu
    obtain ⟨a,b,d⟩:=positions w ell e q k hq hk u hu
    exact ⟨a,b,d,data.2.1 _ _ (rr.trans_lt hq) ii,data.2.2.1 _ _ ((Nat.sub_le _ _).trans_lt hq) jj,data.2.2.2 _ _ _ ii jj hk⟩
  have read_:=evaluate w (bank w ell e) m (addr w ell e q k) (work q k x y c) (grid e q) valid
  rw [grid_len,eval_sum] at read_;exact read_

theorem uniform:
    ∃C h:ℕ,∀(v:Fin 5→ℕ) (N:ℕ), (∀i,v i≤N) → v 3<v 1 → v 4<v 2 →
    ∀(x y:ℕ→ℕ→Word (v 0)) (c:ℕ→ℕ→ℕ→Word (v 0)),∃t,t≤C*(N+1)^h ∧
      let F:=PermissionCoordinatePrinter.executor
      let raw:=data_ (v 0) (v 1) (v 2) x y c
      let R:=run F.machine (F.boot v (memory raw)) t
      let out:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (5+F.recordPrinter.scratch)).slot 3) z 0
      raw.length=bank (v 0) (v 1) (v 2) ∧
      (∀j:ℕ,j<raw.length → out j=memory raw j) ∧
      view out (answer (v 0) (v 1) (v 2) (v 3)) (v 0)=encode (v 0) (value (v 2) (v 3) (v 4) x y c) ∧
      F.machine.table[code (read R)]=none:=by
  let F:=PermissionCoordinatePrinter.executor
  obtain ⟨C,h,hw⟩:=F.physical;refine ⟨C,h,?_⟩
  intro v N bound hq hk x y c;let raw:=data_ (v 0) (v 1) (v 2) x y c
  obtain ⟨t,ht,mem,halt⟩:=hw v N bound (memory raw)
  have pr:F.rows v=code_ (v 0) (v 1) (v 2) (v 3) (v 4):=PermissionCoordinatePrinter.actual v
  rw [pr] at mem
  have val:=actual _ _ _ _ _ hq hk x y c
  have len:= (source (v 0) (v 1) (v 2) x y c).1
  refine ⟨t,ht,len,fun j hj=>(mem j).trans (val.1 j (by rwa [←len])),?_,halt⟩
  rw [funext mem];exact val.2

#print axioms actual
#print axioms uniform
end Paper7.PermissionCoordinateMachine

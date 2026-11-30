import Paper7.NativeDfsControlSlice
import Paper7.NativeBinaryView
import Paper7.CircuitLanguageTapeLayout

/-! Recover the returned bits and their occupancy separately. A
trailing zero on a standard binary file is therefore observable. -/
namespace Paper7.NativeDfsControl.Slice
open WordSimulation.MultiTape UniformTableau BooleanTree CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages.Preparation ReductionLanguages NativeBinary

def laneStart (q:ℕ) (a R:Term h) (i:Fin k) (j:Fin B):Term h:=
  laneTerm q a (window (.constant 0) R) (.inr (i,j)) R

theorem lane_start (a R:Term h) (i:Fin k) (j:Fin B) (v:Fin h→ℕ) (m:ℤ→Bool) (S:Config q k B)
    (data:content (a.eval v) ((window (.constant 0) R).eval v) m (-(R.eval v:ℤ)) S) (x:ℕ) (hx:x≤R.eval v):
    m ((laneStart q a R i j).eval v+x:ℕ)=S.tape i x j:=by
  let W:=(window (.constant 0) R).eval v
  have dim:W=2*R.eval v+0+1:=window_value _ _ _
  have within:R.eval v+x<W:=by omega
  let ix:Fin W:=⟨R.eval v+x,within⟩
  have hit:=data (.inr (.inr (i,j),ix))
  change m (laneLoc q (a.eval v) W (.inr (i,j)) ix.val)=S.tape i (-(R.eval v:ℤ)+(ix.val:ℤ)) j at hit
  have address:(laneStart q a R i j).eval v+x=laneLoc q (a.eval v) W (.inr (i,j)) ix.val:=by
    rw [laneStart,lane_value];dsimp only [laneLoc,ix,W];omega
  rw [address,hit];congr 1;dsimp only [ix];omega

def extract (q:ℕ) (a R d n:Term h) (o:Fin k):Family h:=
  .seq (copyTemplate n (laneStart q a R o (0:Fin 2)) d)
    (copyTemplate n (laneStart q a R o (1:Fin 2)) (d.plus n))

theorem extracted (a R d n:Term h) (o:Fin k) (v:Fin h→ℕ) (m:ℤ→Bool) (S:Config q k 2)
    (data:content (a.eval v) ((window (.constant 0) R).eval v) m (-(R.eval v:ℤ)) S)
    (nx:n.eval v≤R.eval v+1) (space:d.eval v+2*n.eval v≤a.eval v):
    let out:=rows 0 m ((extract q a R d n o).rows v)
    (∀j:Fin (n.eval v),out (d.eval v+j.val:ℕ)=S.tape o j.val 0 ∧
      out (d.eval v+n.eval v+j.val:ℕ)=S.tape o j.val 1) ∧
    ∀j:ℕ,j<d.eval v ∨ d.eval v+2*n.eval v≤j → out j=m j:=by
  let N:=n.eval v;let D:=d.eval v;let A:=a.eval v
  let p:=fun j:Fin 2=>(laneStart q a R o j).eval v
  have large (j:Fin 2):A≤p j:=by
    dsimp only [p,laneStart];rw [lane_value];exact Nat.le_add_right .. 
  have disj0:D+N≤p 0:=by have:=large 0;omega
  have disj1:D+N+N≤p 1:=by have:=large 1;omega
  let mid:=rows 0 m (copyRows N (p 0) D);let out:=rows 0 mid (copyRows N (p 1) (D+N))
  have read_ (j:Fin 2):view m (p j) N=List.ofFn (fun z:Fin N=>S.tape o z.val j):=by
    rw [view_ofFn];apply congrArg List.ofFn;funext z;apply lane_start a R o j v m S data;have:=z.isLt;omega
  have there:view mid (p 1) N=view m (p 1) N:=by
    apply view_congr;intro z _;apply copy_other;right;have:=large 1;omega
  have first_:view mid D N=List.ofFn (fun z:Fin N=>S.tape o z.val 0):=(copy_value N (p 0) D m (Or.inr disj0)).trans (read_ 0)
  have second_:view out (D+N) N=List.ofFn (fun z:Fin N=>S.tape o z.val 1):=
    (copy_value N (p 1) (D+N) mid (Or.inr disj1)).trans (there.trans (read_ 1))
  dsimp only;simp only [extract,Family.rows,rows_append,copy_template,Term.plus,Term.eval,Bin.eval]
  refine ⟨fun i=>⟨?_,view_field out (D+N) N _ second_ i⟩,?_⟩
  · have left_:D+i.val<D+N:=Nat.add_lt_add_left i.isLt D
    exact (copy_other N (p 1) (D+N) (D+i.val) mid (Or.inl left_)).trans (view_field mid D N _ first_ i)
  · intro i hi
    exact (copy_other N (p 1) (D+N) i mid (by omega)).trans (copy_other N (p 0) D i m (by omega))
end Paper7.NativeDfsControl.Slice
#print axioms Paper7.NativeDfsControl.Slice.extracted

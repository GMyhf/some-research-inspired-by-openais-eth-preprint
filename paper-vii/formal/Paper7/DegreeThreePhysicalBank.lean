import Paper7.AlgebraBridgeOrdinaryFirstTrue
import Paper7.MainUniformSumDispatch

/-! Rectangular one-hot function tables. The fixed ordinary reader scans
the actual indicated row for its unique set bit, and the writer emits
every cell from an actual row-address calculation. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PhysicalBank
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary
attribute [local irreducible] Computes Prints
def cells {m n:ℕ} (f:Fin m→Fin n) (k:Fin (m*n)):Bool:=
  let p:=finProdFinEquiv.symm k
  decide (f p.1=p.2)
def raw {m n:ℕ} (f:Fin m→Fin n):Word:=table (cells f)

variable {α:Type} {s:α→Word} {m n:α→ℕ} (f:∀x,Fin (m x)→Fin (n x))
theorem read_cell (file:Computes s (fun x=>raw (f x))) (dim:N s n)
    (i:(x:α)→Fin (m x)) (j:(x:α)→Fin (n x))
    (row:N s (fun x=>(i x).val)) (col:N s (fun x=>(j x).val)):
    Computes s (fun x=>[decide (f x (i x)=j x)]):=by
  have at_:N s (fun x=>(finProdFinEquiv (i x,j x)).val):=plus col (mul dim row)
  apply (table_read (fun x=>m x*n x) (fun x=>cells (f x)) (fun x=>finProdFinEquiv (i x,j x)) at_ file).congr
  intro x;simp [cells]

theorem read (file:Computes s (fun x=>raw (f x))) (dim:N s n)
    (i:(x:α)→Fin (m x)) (row:N s (fun x=>(i x).val)):
    N s (fun x=>(f x (i x)).val):=by
  let q:=fun x=>(⟨⟨n x,Nat.zero_lt_of_lt (f x (i x)).isLt,fun j=>decide (f x (i x)=j)⟩,
    ⟨f x (i x),by simp⟩⟩:FirstTrue)
  let u:=key s (n:=n)
  have root:=SumDispatch.source s n
  let g:=fun z:Item n=>f z.1
  have bit:Computes u (fun z=>[decide (f z.1 (i z.1)=z.2)]):=
    read_cell g (root.then_ (file.reindex Sigma.fst)) (root.then_ (dim.reindex Sigma.fst))
      (fun z=>i z.1) Sigma.snd (root.then_ (row.reindex Sigma.fst)) (ordinal s n)
  have scan:Computes s (FirstTrue.raw∘q):=dim.both (table_write s n _ dim bit)
  apply (scan.then_ (FirstTrue.original.reindex q)).congr;intro x
  apply congrArg (fun j:Fin (n x)=>tally j.val)
  exact FirstTrue.forced _ _ (fun j h=>(of_decide_eq_true h).symm)

theorem write (rows:N s m) (cols:N s n)
    (address:N (key s (n:=m)) (fun z=>(f z.1 z.2).val)):
    Computes s (fun x=>raw (f x)):=by
  let size_:=fun x=>m x*n x
  let q:=fun z:Item size_=>finProdFinEquiv.symm z.2
  let row:=fun z:Item size_=>(⟨z.1,(q z).1⟩:Item m)
  let u:=key s (n:=size_)
  have root:=SumDispatch.source s size_
  have cap:=root.then_ (cols.reindex Sigma.fst)
  have pos (z:Item size_):0<n z.1:=Nat.zero_lt_of_lt (q z).2.isLt
  have r:N u (fun z=>(q z).1.val):=quot (ordinal s size_) cap pos
  have c:N u (fun z=>(q z).2.val):=rem_ (ordinal s size_) cap pos
  have current:N u (fun z=>(f z.1 (q z).1).val):=(root.both r).then_ (address.reindex row)
  apply table_write s size_ (fun x=>cells (f x)) (mul rows cols)
  apply (equals current c).congr;intro z;simp only [cells,q,Fin.val_inj]

end Paper7.DegreeThreeHamiltonian.PhysicalBank
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalBank.read
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalBank.write

import Paper7.DegreeThreeExactTable
import Paper7.MainUniformSumDispatch

/-! A fixed number of repeated exact-one clauses makes every subsequent
Hamiltonian permutation instance large. The machine reads the original
one-hot table at the repeated row's real column and prints every output
byte. Restricting models leaves the assignment itself unchanged. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.RepeatedRows
open DegreeThreeHamiltonian NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open MainUniform.SumDispatch PermissionBridgeOrdinary
open scoped Classical
variable {n m:ℕ}

def previous (extra:ℕ) (pos:0<m) (i:Fin (m+extra)):Fin m:=⟨i.val%m,Nat.mod_lt _ pos⟩
def repeat_ (T:ExactTable n m) (extra:ℕ) (pos:0<m):ExactTable n (m+extra):=
  ⟨fun i j=>T.owner (previous extra pos i) j⟩
theorem back (extra:ℕ) (pos:0<m) (c:Fin m):previous extra pos (Fin.castAdd extra c)=c:=
  Fin.ext (Nat.mod_eq_of_lt c.isLt)

theorem assignments (T:ExactTable n m) (extra:ℕ) (pos:0<m) (x:Fin n→Bool):
    (repeat_ T extra pos).Holds x ↔ T.Holds x:=by
  constructor
  · intro h c
    have eq:=h (Fin.castAdd extra c)
    change (∑j:Fin 3,(x (T.owner (previous extra pos (Fin.castAdd extra c)) j)).toNat)=1 at eq
    rw [back] at eq
    exact eq
  · intro h i
    exact h (previous extra pos i)

def sameModels (T:ExactTable n m) (extra:ℕ) (pos:0<m):(repeat_ T extra pos).Models≃T.Models:=
  Equiv.subtypeEquivRight (assignments T extra pos)

theorem live (T:ExactTable n m) (extra:ℕ) (pos:0<m) (used:T.Live):(repeat_ T extra pos).Live:=by
  intro v
  obtain ⟨c,j,h⟩:=used v
  refine ⟨Fin.castAdd extra c,j,?_⟩
  change T.owner (previous extra pos (Fin.castAdd extra c)) j=v
  rwa [back]

variable {α:Type} {s:α→Word} {N M:α→ℕ} (T:∀x,ExactTable (N x) (M x))

theorem written (extra:ℕ) (pos:∀x,0<M x) (source:Computes s (fun x=>(T x).raw)):
    Computes s (fun x=>(repeat_ (T x) extra (pos x)).raw):=by
  let rows:=fun x=>M x+extra
  let size:=fun x=>rows x*3*N x
  let idx:=fun z:Item size=>finProdFinEquiv.symm z.2
  let line:=fun z:Item size=>finProdFinEquiv.symm (idx z).1
  let c:=fun z:Item size=>(line z).1
  let j:=fun z:Item size=>(line z).2
  let v:=fun z:Item size=>(idx z).2
  let src:=key s (n:=size)
  have sizes:MainUniform.Numbers.N s rows:=plus source.second.first (const s extra)
  have vars:MainUniform.Numbers.N s N:=source.first
  have orig:Computes src (s∘Sigma.fst):=SumDispatch.source s size
  have cap:MainUniform.Numbers.N src (fun z:Item size=>N z.1):=orig.then_ (vars.reindex Sigma.fst)
  have positive (z:Item size):0<N z.1:=Nat.zero_lt_of_lt ((T z.1).owner ⟨0,pos z.1⟩ 0).isLt
  have number:MainUniform.Numbers.N src (fun z:Item size=>z.2.val):=ordinal s size
  have rowSlot:MainUniform.Numbers.N src (fun z:Item size=>(idx z).1.val):=quot number cap positive
  have slot:MainUniform.Numbers.N src (fun z:Item size=>(j z).val):=rem_ rowSlot (const src 3) (fun _=>by decide)
  have row:MainUniform.Numbers.N src (fun z:Item size=>(c z).val):=quot rowSlot (const src 3) (fun _=>by decide)
  have column:MainUniform.Numbers.N src (fun z:Item size=>(v z).val):=rem_ number cap positive
  have old:Computes src (fun z:Item size=>(T z.1).raw):=orig.then_ (source.reindex Sigma.fst)
  let oldRow:=fun z:Item size=>previous extra (pos z.1) (c z)
  have oldIx:MainUniform.Numbers.N src (fun z:Item size=>(oldRow z).val):=rem_ row old.second.first (fun z=>pos z.1)
  have yes:=ExactTable.reads_owner (fun z:Item size=>T z.1) old oldRow j v oldIx slot column
  exact vars.both (sizes.both (table_write s size (fun x=>(repeat_ (T x) extra (pos x)).cells)
    (mul (mul sizes (const s 3)) vars) yes))
end Paper7.OrdinaryMenuDiagonal.RepeatedRows
#print axioms Paper7.OrdinaryMenuDiagonal.RepeatedRows.sameModels
#print axioms Paper7.OrdinaryMenuDiagonal.RepeatedRows.live
#print axioms Paper7.OrdinaryMenuDiagonal.RepeatedRows.written

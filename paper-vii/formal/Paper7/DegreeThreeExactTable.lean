import Paper7.AlgebraBridgeOrdinaryTables

/-! The shared positive exact-one interface. Each of the three slots has
its own explicit owner address. A repeated address is a repeated term
of its clause. Every slot carries the one-hot bank of all n addresses. -/
namespace Paper7.DegreeThreeHamiltonian
open NativeDfsControl NativeDfsControl.Files MainUniform.Numbers PermissionBridgeOrdinary
open scoped BigOperators Classical

structure ExactTable (n m:ℕ) where
  owner:Fin m→Fin 3→Fin n

namespace ExactTable
variable {n m:ℕ}
def Holds (T:ExactTable n m) (x:Fin n→Bool):Prop:=
  ∀c,(∑j:Fin 3,(x (T.owner c j)).toNat)=1
abbrev Models (T:ExactTable n m):={x:Fin n→Bool//T.Holds x}
def Live (T:ExactTable n m):Prop:=∀v,∃c j,T.owner c j=v

def address (c:Fin m) (j:Fin 3) (v:Fin n):Fin ((m*3)*n):=finProdFinEquiv (finProdFinEquiv (c,j),v)

def cells (T:ExactTable n m) (i:Fin ((m*3)*n)):Bool:=
  let k:=finProdFinEquiv.symm i
  let q:=finProdFinEquiv.symm k.1
  decide (T.owner q.1 q.2=k.2)

def raw (T:ExactTable n m):Word:=pair (tally n) (pair (tally m) (table T.cells))

theorem at_address (T:ExactTable n m) (c:Fin m) (j:Fin 3) (v:Fin n):
    T.cells (address c j v)=decide (T.owner c j=v):=by simp [cells,address]

theorem address_value (c:Fin m) (j:Fin 3) (v:Fin n):
    (address c j v).val=v.val+n*(j.val+3*c.val):=rfl

theorem bytes (T:ExactTable n m):T.raw.length=2*n+2*m+(m*3)*n+2:=by
  simp [raw,NativeDfsLeaf.Product.pair_size,tally,table_size];omega

variable {α:Type} {s:α→Word} {N M:α→ℕ} (T:∀x,ExactTable (N x) (M x))
theorem reads_owner (original_:Computes s (fun x=>(T x).raw))
    (c:(x:α)→Fin (M x)) (j:α→Fin 3) (v:(x:α)→Fin (N x))
    (ci:MainUniform.Numbers.N s (fun x=>(c x).val)) (ji:MainUniform.Numbers.N s (fun x=>(j x).val)) (vi:MainUniform.Numbers.N s (fun x=>(v x).val)):
    Computes s (fun x=>[decide ((T x).owner (c x) (j x)=v x)]):=by
  have dim:MainUniform.Numbers.N s N:=original_.first
  have slot:=plus ji (mul (const s 3) ci)
  have ix:=plus vi (mul dim slot)
  apply (table_read (fun x=>(M x*3)*N x) (fun x=>(T x).cells)
    (fun x=>address (c x) (j x) (v x)) ix original_.second.second).congr
  intro x;rw [at_address]

end ExactTable
end Paper7.DegreeThreeHamiltonian
#print axioms Paper7.DegreeThreeHamiltonian.ExactTable.reads_owner

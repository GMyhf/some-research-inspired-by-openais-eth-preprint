import Paper7.QuadraticVerifierPhysicalPolicySweep
import Paper7.QuadraticVerifierPhysicalGateEvaluator

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF SelectedPolicy CircuitEncoding NativeBinary CircuitLanguages.Preparation

structure Record where
  bin : Bool
  un : Bool
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  l : ℕ
  r : ℕ

def record : Gate (Fin w) n→Record
  | .input i=>⟨false,true,false,true,false,false,i.val,0⟩
  | .constant b=>⟨false,false,b,false,false,false,0,0⟩
  | .binary f i j=>⟨true,false,f false false,f false true,f true false,f true true,w+i.val,w+j.val⟩

def info : {n : ℕ}→Program (Gate (Fin w)) n→Fin n→Record
  | _,.empty,i=>i.elim0
  | _,.push p g,i=>Fin.cases (record g) (info p) i

def Record.header (r : Record):List Bool:=[r.bin,r.un,r.a,r.b,r.c,r.d]
def Record.spell (r : Record) (B : ℕ):List Bool:=r.header++(Code.field B r.l++Code.field B r.r)
def Record.nl (r : Record):Bool:=r.bin && ((r.a ^^ r.b) ^^ (r.c ^^ r.d))
def Record.edge (r : Record) (w i j : ℕ):Bool:=decide (i<j) && r.bin && (decide (r.l=w+(j-(i+1))) || decide (r.r=w+(j-(i+1))))

theorem spelling (p : Program (Gate (Fin w)) n) (B : ℕ) (i : Fin n):
    page B (table p (fun _=>none)) i=(info p i).spell B:=by
  induction p with
  | empty=>exact i.elim0
  | push p g ih=>cases i using Fin.cases with
    | zero=>cases g <;>simp [page,table,override,operator,Code.put,info,record,Record.spell,Record.header,Code.address]
    | succ j=>exact ih j

theorem parity (f : Bool→Bool→Bool):((f false false ^^ f false true) ^^ (f true false ^^ f true true))=SelectedDegrees.nonlinear f:=by
  unfold SelectedDegrees.nonlinear SelectedDegrees.cross SelectedDegrees.left SelectedDegrees.right SelectedDegrees.base
  cases f false false <;>cases f false true <;>cases f true false <;>cases f true true <;>decide

theorem nonlinear (p : Program (Gate (Fin w)) n) (i : Fin n):(info p i).nl=flags p i.val:=by
  induction p with
  | empty=>exact i.elim0
  | push p g ih=>cases i using Fin.cases with
    | zero=>cases g with
      | input _=>rfl
      | constant _=>rfl
      | binary f _ _=>exact parity f
    | succ j=>exact ih j

theorem adjacent (p : Program (Gate (Fin w)) n) (i j : Fin n):(info p i).edge w i.val j.val=links p i.val j.val:=by
  induction p with
  | empty=>exact i.elim0
  | @push n p g ih=>cases i using Fin.cases with
    | zero=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>
        change (record g).edge w 0 (j.val+1)=(if h:j.val<n then feeds g ⟨j.val,h⟩ else false)
        rw [dif_pos j.isLt]
        cases g with
        | input i=>simp [Record.edge,record,feeds]
        | constant b=>simp [Record.edge,record,feeds]
        | binary _ i k=>
          change (decide (0<j.val+1) && true && (decide (w+i.val=w+(j.val+1-1)) || decide (w+k.val=w+(j.val+1-1))))=decide (j=i ∨ j=k)
          have pos:0<j.val+1:=by omega
          rw [decide_eq_true pos]
          change (decide (w+i.val=w+(j.val+1-1)) || decide (w+k.val=w+(j.val+1-1)))=_
          apply Bool.eq_iff_iff.mpr
          simp only [Nat.add_sub_cancel_right,Nat.add_right_inj,Bool.or_eq_true,decide_eq_true_eq,Fin.ext_iff]
          exact or_congr eq_comm eq_comm
    | succ i=>cases j using Fin.cases with
      | zero=>simp only [Record.edge,Fin.val_succ,Fin.val_zero,Nat.not_lt_zero,decide_false,Bool.false_and,links]
      | succ j=>
        have old:=ih i j
        simpa only [info,Fin.cases_succ,Fin.val_succ,Record.edge,Nat.add_lt_add_iff_right,Nat.add_sub_add_right,links] using old

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.adjacent


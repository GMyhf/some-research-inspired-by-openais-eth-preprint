import Paper7.AlgebraPermissionHardFileCounter
import Paper7.AlgebraPermissionFileScale

/-! Run every gate of the public file counter by sequential scans of
the binary input and the actual list of earlier gate results. All
cell visits, the Boolean operations, register insertion and final
output lookup are included in the stated cost. -/
namespace Paper7.PermissionMeteredFile
open SharedCircuit TruthCNF TruthComposition PermissionHardFileCounter PermissionIndexedFile PermissionFilePins
open scoped Classical
structure Result (A:Type) where
  val:A
  ticks:ℕ

def seek:List Bool→ℕ→Result Bool
  | [],_=>⟨false,1⟩
  | b::_,0=>⟨b,1⟩
  | _::t,n+1=>let v:=seek t n;⟨v.val,v.ticks+1⟩

theorem read (L:List Bool)(i:ℕ):(seek L i).val=(L[i]?).getD false ∧ (seek L i).ticks≤L.length+1:=by
  induction L generalizing i with
  | nil=>cases i <;> simp [seek]
  | cons h t ih=>cases i with
    | zero=>simp [seek]
    | succ i=>have p:=ih i;simp only [seek,List.getElem?_cons_succ,List.length_cons];exact ⟨p.1,by omega⟩

variable {w:ℕ}
def gate {n:ℕ}(file regs:List Bool):Gate (Fin w) n→Result Bool
  | .input i=>seek file i.val
  | .constant b=>⟨b,1⟩
  | .binary op i j=>
    let a:=seek regs i.val;let b:=seek regs j.val;⟨op a.val b.val,a.ticks+b.ticks+1⟩

def run (file:List Bool):{n:ℕ}→Program (Gate (Fin w)) n→Result (List Bool)
  | _,.empty=>⟨[],0⟩
  | _,.push p g=>let prior:=run file p;let z:=gate file prior.val g;⟨z.val::prior.val,prior.ticks+z.ticks+1⟩

theorem size (file:List Bool){n:ℕ}(p:Program (Gate (Fin w)) n):(run file p).val.length=n:=by
  induction p with | empty=>rfl | push p g ih=>simp only [run,List.length_cons,ih]

theorem value (file:List Bool){n:ℕ}(p:Program (Gate (Fin w)) n)(i:Fin n):
    (run file p).val[i.val]?=some (p.run (Gate.value (fun j=>(file[j.val]?).getD false)) i):=by
  induction p with
  | empty=>exact i.elim0
  | push p g ih=>
    refine Fin.cases ?_ (fun j=>ih j) i
    change some (gate file (run file p).val g).val=_
    cases g with
    | constant=>rfl
    | input j=>exact congrArg some (read file j.val).1
    | binary op j k=>
      change some (op (seek _ j.val).val (seek _ k.val).val)=_
      rw [(read _ _).1,(read _ _).1,ih j,ih k];rfl

theorem gate_fee {n:ℕ}(file regs:List Bool)(g:Gate (Fin w) n):(gate file regs g).ticks≤file.length+2*regs.length+3:=by
  cases g with
  | constant b=>change 1≤_;omega
  | input i=>exact (read file i.val).2.trans (by omega)
  | binary op i j=>have a:=(read regs i.val).2;have b:=(read regs j.val).2;change _+_+1≤_;omega

theorem fee (file:List Bool){n:ℕ}(p:Program (Gate (Fin w)) n):(run file p).ticks≤n*(file.length+2*n+4):=by
  induction p with
  | empty=>simp [run]
  | @push n p g ih=>
    have next:=gate_fee file (run file p).val g;rw [size] at next
    change _+_+1≤_;nlinarith only [ih,next]

def execute (c:Circuit (Fin w))(file:List Bool):Result Bool:=
  let r:=run file c.body;let o:=seek r.val c.output.val;⟨o.val,r.ticks+o.ticks⟩

theorem finished (c:Circuit (Fin w))(file:List Bool):
    (execute c file).val=c.eval (fun j=>(file[j.val]?).getD false) ∧
    (execute c file).ticks≤c.length*(file.length+2*c.length+4)+c.length+1:=by
  have out:=read (run file c.body).val c.output.val
  have val:=value file c.body c.output
  have costs:=fee file c.body;rw [size] at out
  exact ⟨out.1.trans (by rw [val];rfl),by change _+_≤_;omega⟩

noncomputable section
variable {N K:ℕ}(root:Fin N)(copy:Fin K)
theorem original (z:CopyCuts.Edge N→Bool):
    let f:=file (PhysicalCells.F root (signs copy z))
    let q:=execute (circuit root copy) f
    q.val.toNat=Fintype.card (OrdinaryPermissions.model (PhysicalCells.F root (signs copy z))) ∧
    q.ticks≤(40*(N+1)^3)*(f.length+2*(40*(N+1)^3)+4)+(40*(N+1)^3)+1:=by
  let c:=circuit root copy;let f:=file (PhysicalCells.F root (signs copy z));let S:=40*(N+1)^3
  obtain ⟨num,lim⟩:=PermissionHardFileCounter.original root copy z
  obtain ⟨out,cost⟩:=finished c f
  refine ⟨(congrArg Bool.toNat out).trans num,?_⟩
  have cap:c.length≤S:=lim
  have ar:=Nat.mul_le_mul cap (show f.length+2*c.length+4≤f.length+2*S+4 by omega)
  change (execute c f).ticks≤S*(f.length+2*S+4)+S+1;omega

#print axioms finished
#print axioms original
end
end Paper7.PermissionMeteredFile

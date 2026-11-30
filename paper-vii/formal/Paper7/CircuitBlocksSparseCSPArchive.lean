import Paper7.CircuitBlocksSparseCSPRequests
import Paper7.CircuitLanguageExplicitVerifier

/-! A shipped list of Boolean circuits, one per original predicate.
Fixed-size directory rows contain the untouched C1 circuit file followed by
zero padding. The ordinary reader selects and extracts the exact file. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP.Listed
open Boundary Boundary.Deployment NativeBinary NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation CircuitEncoding
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
attribute [local irreducible] Files.Prints

structure Instance where
  x : Shape
  circuits : (j:Fin x.v)→Circuit (Fin (x.scope j).length)

def Instance.word (p:Instance) (i:Fin p.x.v):=ExplicitFile.word (p.circuits i)
def Instance.maximum (p:Instance):=Finset.univ.sup (fun i=>(p.word i).length)
def Instance.width (p:Instance):=2*p.maximum+1
def Instance.row (p:Instance) (i:Fin p.x.v):=pair (p.word i) (List.replicate (2*(p.maximum-(p.word i).length)) false)

theorem row_length (p:Instance) (i:Fin p.x.v) : (p.row i).length=p.width := by
  have h:(p.word i).length≤p.maximum:=Finset.le_sup (f:=fun j=>(p.word j).length) (Finset.mem_univ i)
  rw [Instance.row,NativeDfsLeaf.Product.pair_size,List.length_replicate,Instance.width];omega

def Instance.bit (p:Instance) (u:Fin (p.x.v*p.width)) : Bool :=
  let j:=finProdFinEquiv.symm u
  (p.row j.1)[j.2.val]?.getD false
def Instance.data (p:Instance):=List.ofFn p.bit
def Instance.archive (p:Instance):=pair (tally p.width) p.data

theorem read_row (p:Instance) (j:Fin p.x.v) : view (memory p.data) (j.val*p.width) p.width=p.row j := by
  rw [view_ofFn]
  trans List.ofFn (fun i:Fin p.width=>(p.row j).get ⟨i.val,(row_length p j).symm ▸ i.isLt⟩)
  · apply congrArg List.ofFn;funext i
    let e:=Ordinal.linear j i
    have raw:memory p.data e.val=p.bit e := by
      have z:=memory_at p.data ⟨e.val,by simp [Instance.data]⟩
      simpa only [Instance.data,List.get_eq_getElem,List.getElem_ofFn] using z
    have pair_:finProdFinEquiv.symm e=(j,i) := finProdFinEquiv.symm_apply_apply _
    rw [←Ordinal.linear_value j i,raw]
    change (p.row (finProdFinEquiv.symm e).1)[(finProdFinEquiv.symm e).2.val]?.getD false=_
    rw [pair_]
    have small : i.val<(p.row j).length := by rw [row_length];exact i.isLt
    rw [List.getElem?_eq_getElem small];rfl
  · exact List.ext_getElem (by rw [List.length_ofFn,row_length]) (by intro i _ _;rw [List.getElem_ofFn,List.get_eq_getElem])

def Instance.problem (p:Instance):Problem:=⟨p.x,p.archive,fun j xs=>(p.circuits j).eval (bits xs)⟩

structure Call where
  p : Instance
  j : Fin p.x.v
  ys : Fin (p.x.scope j).length→Bool

def Call.args (a:Call):=List.ofFn a.ys
def Call.raw (a:Call):=a.p.problem.call a.j a.args
def Call.circuit (a:Call):=a.p.word a.j

theorem physical_row : Prints Call.raw (fun a=>a.p.row a.j) := by
  let src:=Call.raw
  let env:=fun a:Call=>![a.j.val,a.p.width]
  have ns (i:Fin 2):Prints src (fun a=>tally (env a i)):=by
    fin_cases i
    · exact (copy src).second.first
    · exact (copy src).first.first
  have stream:Prints src (fun a=>a.p.data):=(copy src).first.second
  have input:=frame src (by decide:2≤252) env _ ns stream
  let w:Term 2:=.var 1;let j:Term 2:=.var 0
  obtain ⟨D,o,f,K,k,clock,emit⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 2) (by decide) (j.times w) w
  apply input.raw clock
  intro a
  have z:=emit (env a) a.p.data
  rw [Term.times_value] at z
  exact z.trans (read_row a.p a.j)

theorem circuit_file : Prints Call.raw Call.circuit := physical_row.first

theorem request_file : Prints Call.raw (fun a=>pair a.circuit a.args) := circuit_file.both (copy Call.raw).second.second

end Paper7.CircuitBlocks.SparseCSP.Listed
#print axioms Paper7.CircuitBlocks.SparseCSP.Listed.circuit_file

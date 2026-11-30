import Paper7.NativeDfsFileOperations
import Paper7.QuadraticVerifierPhysicalMaskIncrement
import Paper7.AlgebraPermissionExposedSliceFile
/-! The mask is a real fixed-width little-endian word. Its measured
length supplies the incrementer, including an immediate overflow
at length zero; the number of masks is never an input field. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.MaskFile
open NativeBinary NativeDfsControl.Files NativeDfsControl.Parts NativeDfsNetwork.Directory.Creation.Assemble
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def mask (E v:ℕ):List Bool:=BitStream.low E v []
theorem size (E v:ℕ):(mask E v).length=E:=by rw [mask,low_digits,List.length_ofFn]
def R:Term 1:=.var 0
def edge:Term 1:=R.plus (.constant 1)
def kernel:Family 1:=advanceMask R (.constant 1) edge

theorem value (E h:ℕ) (small:h<2^E):
    let v:=fun _:Fin 1=>E;let bits:=false::mask E h;let m:=memory bits
    view (rows 0 m (kernel.rows v)) 0 (E+1)=(decide (h+1=2^E))::mask E (h+1):=by
  let v:=fun _:Fin 1=>E;let bits:=false::mask E h;let m:=memory bits
  have source_:view m 1 E=mask E h:=by
    obtain ⟨_,tail⟩:=view_split m 0 [false] (mask E h) (memory_view bits)
    simpa only [size] using tail
  have eq:Mask m (E+1) 1 (character E h):=by
    intro i;refine ⟨by have:=i.isLt;omega,?_⟩
    exact ((bit_view m 1 E h).mp source_ i).trans (character_bit E h i).symm
  obtain ⟨flag,mask_,_⟩:=incremented R (.constant 1) edge v m E h rfl small (by decide:0<1) (by change 1+E≤E+1;omega) eq
  let out:=rows 0 m (kernel.rows v)
  have suff:view out 1 E=mask E (h+1):=(bit_view ..).mpr (fun i=>(mask_ i).2.trans (character_bit ..))
  change out 0::view out 1 E=_
  rw [show out 0=decide (h+1=2^E) from flag,suff]

structure Cursor where
  E:ℕ
  n:ℕ
  live:n<2^E

theorem advanced:Prints (fun a:Cursor=>mask a.E a.n) (fun a=>decide (a.n+1=2^a.E)::mask a.E (a.n+1)):=by
  let old:=fun a:Cursor=>mask a.E a.n;let dims:=fun (a:Cursor) (_:Fin 1)=>a.E
  have measure:Prints old (fun a=>tally a.E):=(copy old).length_.congr (fun a=>congrArg tally (size a.E a.n))
  have request:=NativeDfsControl.Files.frame old (by decide:1≤252) dims (fun a=>false::old a) (fun _=>measure) ((copy old).tag false)
  obtain ⟨D,o,f,A,e,clk,res⟩:=PermissionExposedSliceFile.ordinary kernel (by decide:1≤252) (.constant 0) edge
  apply request.raw clk;intro a
  exact (res (dims a) (false::old a)).trans (value a.E a.n a.live)

theorem takeBit {α:Type u} (b:α→Bool) (xs:α→List Bool):Prints (fun i=>b i::xs i) (fun i=>[b i]):=by
  apply primitive _ _ ((source.take (.constant 1)).copy_);intro i
  let x:=b i::xs i;let n:=x.length
  have h:=((original x).split (xs:=[b i]) (ys:=xs i) (.constant 1) rfl).1
  exact (h.raise (Nat.le_succ _)).copied (n+1) (by have:=h.room;omega)

theorem choose {α:Type u} {a yes no:α→List Bool} {b:α→Bool} (flag:Prints a (fun i=>[b i])) (take:Prints a yes) (leave:Prints a no):
    Prints a (fun i=>if b i then yes i else no i):=by
  let bits:=fun q:Bool=>if q then ([]:List Bool) else [true]
  have cnt:=flag.then_ (substitute _ bits)
  apply (cnt.ifEmpty take leave).congr;intro i;cases b i <;> simp [bits]

end Paper7.NativeDfsLeaf.MaskFile
#print axioms Paper7.NativeDfsLeaf.MaskFile.advanced

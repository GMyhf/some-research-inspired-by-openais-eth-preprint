import Paper7.WordClassPhysicalExecution
import Paper7.WordClassMutableExecution
import Paper7.WordClassFamilies
import Paper7.NativeDfsPrintedCharge

noncomputable section
namespace Paper7.WordClass.Uniform
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Physical
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

/-- The mutable one-bit notation has the same native register semantics.
The general notation also stores the two cache controllers, bounded-word
opcodes, literal values, port names, initial banks and a step clock. -/
inductive Syntax : ℕ→Type where
  | general (n:ℕ) (d:ProgramFile) (T:ℕ) : Syntax n
  | mutable (a:Mutable.Assembly) : Syntax a.n

namespace Syntax
def native : {n:ℕ}→Syntax n→ProgramFile
  | _,.general _ d _=>d | _,.mutable a=>Mutable.program a
def clock : {n:ℕ}→Syntax n→ℕ
  | _,.general _ _ t=>t | _,.mutable _=>1
def tag : {n:ℕ}→Syntax n→Bool
  | _,.general ..=>false | _,.mutable _=>true
def body : {n:ℕ}→Syntax n→W
  | _,.general n d t=>executable d n t | _,.mutable a=>Mutable.file a
def file (c:Syntax n):W:=c.tag::c.body
end Syntax

structure Run where
  n : ℕ
  c : Syntax n
  x : Bits n
namespace Run
def source (v:Run):=Files.pair v.c.file (List.ofFn v.x)
def out (v:Run):=List.ofFn (result v.c.native v.x v.c.clock)
def general (z:Trace):Run:=⟨z.n,.general z.n z.d z.T,z.x⟩
def mutable (z:Mutable.Job):Run:=⟨z.a.n,.mutable z.a,z.x⟩

theorem execute : Prints source out := by
  let marker:=fun z:Run=>z.c.tag
  let main:=fun z:Run=>z.c.body
  let data:=copy source
  have mark:=data.first.then_ (NativeDfsLeaf.MaskFile.takeBit marker main)
  have packed:=(data.first.then_ (dropOne marker main)).both data.second
  have l:Prints (source∘general) (out∘general):=(packed.reindex general).then_ Trace.execute
  have r:Prints (source∘mutable) (out∘mutable):=(packed.reindex mutable).then_ Mutable.Job.realized
  apply partition source out marker mark general mutable l r
  rintro ⟨n,c,x⟩
  cases c with
  | general n d t=>exact Or.inl ⟨⟨n,d,t,x⟩,rfl,rfl⟩
  | mutable a=>exact Or.inr ⟨⟨a,x⟩,rfl,rfl⟩
end Run

abbrev ValidInput (on:Promise):= {p:Input // on p.1 p.2}
def ordinary (q:ℕ→ℕ) (on:Promise) (f:FunctionFamily q) : Prop :=
  Prints (fun p:ValidInput on=>Fields.bits p.1) (fun p=>List.ofFn (f p.1.1 p.1.2))
def words (q:ℕ→ℕ) (on:Promise) (f:FunctionFamily q) : Prop :=
  ∃c:(n:ℕ)→Syntax n,∃shape:∀n,(c n).native.outputs.length=q n,
    Prints tally (fun n=>(c n).file) ∧
    PolyBound (fun n=>n+q n+bytes (c n).native+(c n).clock) ∧
    ∀n x,on n x→∀j:Fin (q n),result (c n).native x (c n).clock (j.cast (shape n).symm)=f n x j

theorem forward {q:ℕ→ℕ} {on:Promise} {f:FunctionFamily q} (w:words q on f) : ordinary q on f := by
  obtain ⟨c,shape,ctor,_,value⟩:=w
  let s:=fun p:ValidInput on=>Fields.bits p.1
  let z:=fun p:ValidInput on=>(⟨p.1.1,c p.1.1,p.1.2⟩:Run)
  have size:Num s (fun p=>p.1.1):=(copy s).length_.congr (fun p=>by simp [s,Fields.bits])
  have file:=size.then_ (ctor.reindex (fun p:ValidInput on=>p.1.1))
  have sim:Prints s (Run.out∘z):=(file.both (copy s)).then_ (Run.execute.reindex z)
  apply sim.congr
  intro p
  apply List.ext_getElem
  · simp [Run.out,z,shape]
  · intro j h h'
    have fit:j<q p.1.1:=by simpa only [List.length_ofFn] using h'
    simp only [Run.out,z,List.getElem_ofFn,Function.comp_apply]
    exact value p.1.1 p.1.2 p.property ⟨j,fit⟩

end Paper7.WordClass.Uniform
#print axioms Paper7.WordClass.Uniform.Run.execute
#print axioms Paper7.WordClass.Uniform.forward

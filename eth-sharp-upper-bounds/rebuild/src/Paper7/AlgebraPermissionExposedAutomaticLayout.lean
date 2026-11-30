import Paper7.AlgebraPermissionExposedAllocatedCore
import Paper7.AlgebraPermissionExposedSourceFlags

/-! A fixed machine, quantified before the original signed formula,
recovers its occurrence count, computes its logarithmic schedule and
builds the entire nonreflected allocation. Only the four original
header-and-length numbers and the actual signed file enter the machine. -/
set_option maxHeartbeats 1600000
namespace Paper7.PermissionExposedAutomaticLayout
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedRawLayoutFile
  PermissionExposedBucketEndpoint PermissionExposedPackingBits PermissionExposedFirstFit
  PermissionExposedSourceFlags PermissionExposedMeasuredLayout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages ReductionLanguages
open scoped Classical Matrix

def h:Term 5:=Preparation.ResidueSlices.index 4
def selected:Family 5:=PermissionExposedAllocatedCore.family B.up M.up L.up limit.up X.up h
def program:Family 4:=.seq cursor (PermissionExposedOccurrenceCounter.select_ B M L selected)
def dim {n:ℕ} (F:CNF (Fin n)):Fin 4→ℕ:=![width n F.length,F.length,(PermissionIndexedFile.write F).length,n]
def address {n:ℕ} (F:CNF (Fin n)):ℕ:=(baseT limit.up (highT X.up M.up h)).eval (extend (dim F) (total F))
def source {n:ℕ} (F:CNF (Fin n)):Input:=RawFamily.binarySource (by decide:4≤252) (dim F) (PermissionIndexedFile.write F)

theorem evaluated {n:ℕ} (F:CNF (Fin n)) (small:∀x,Fintype.card (Fiber F x)≤3) (three:∀c∈F,c.length≤3):
    let q:=bins_ F;let r:=slots_ F;let base:=address F;let k:=total F;let es:=endpoint (q:=bins_ F) F
    let out:=rows 0 (NativeBinary.memory (PermissionIndexedFile.write F)) (program.rows (dim F))
    (∀i<k,∀h<q+2,∀c:Fin q,∀t<r,out (base+place (2*k*q) q r i h c.val t:ℕ)=values r es i h c.val t) ∧
      (∀i<k,∀c:Fin q,∀a:Bool,out (base+data 0 q i a.toNat c.val:ℕ)=decide (c=PermissionExposedFirstFit.owner (es i) a)):=by
  let v:=dim F;let z:=extend v (total F)
  let m:=NativeBinary.memory (PermissionIndexedFile.write F);let raw:=rows 0 m (cursor.rows v)
  have known:=from_source F three v ⟨rfl,rfl,rfl,rfl⟩
  have bv:B.up.eval z=width n F.length:=Term.lifted ..
  have mv:M.up.eval z=F.length:=Term.lifted ..
  have lv:L.up.eval z=(PermissionIndexedFile.write F).length:=Term.lifted ..
  have xv:X.up.eval z=n:=Term.lifted ..
  have nv:limit.up.eval z=limit.eval v:=Term.lifted ..
  have hv:h.eval z=total F:=by simp only [z,h,Preparation.ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have room:=limit_value v
  change limit.eval v=(PermissionIndexedFile.write F).length+(F.length+1)*((PermissionIndexedFile.write F).length+1)+(4*width n F.length+n+10) at room
  have result_:=PermissionExposedAllocatedCore.computed F small three raw known B.up M.up L.up limit.up X.up h z bv mv lv xv hv
    (by rw [lv,nv,room];omega) (by rw [lv,bv,nv,room];omega) (by rw [nv,room];omega)
  have hit:=PermissionExposedOccurrenceCounter.picked F B M L selected v rfl rfl rfl
  rw [measured] at hit
  dsimp only
  change _ ∧ _
  simp only [program,Family.rows,rows_append,show dim F=v from rfl,hit]
  exact result_

theorem input_length {n:ℕ} (F:CNF (Fin n)):(source F).1=(width n F.length+F.length+2*(PermissionIndexedFile.write F).length+n+1)*8:=by
  simp [source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,dim];ring

theorem ordinary:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    Preparation.PrintsWithin D out f (fun l=>A*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),(∀x,Fintype.card (Fiber F x)≤3)→(∀c∈F,c.length≤3)→
      let q:=bins_ F;let r:=slots_ F;let base:=address F;let k:=total F;let es:=endpoint (q:=bins_ F) F
      let src:=source F;let mem:=RawFamily.ram src (f src)
      (∀i<k,∀h<q+2,∀c:Fin q,∀t<r,mem (base+place (2*k*q) q r i h c.val t)=values r es i h c.val t) ∧
      (∀i<k,∀c:Fin q,∀a:Bool,mem (base+data 0 q i a.toNat c.val)=decide (c=PermissionExposedFirstFit.owner (es i) a)):=by
  obtain ⟨D,out,f,A,e,print_,run⟩:=RawFamily.all_files program (by decide)
  refine ⟨D,out,f,A,e,print_,?_⟩;intro n F small three
  have actual:=evaluated F small three
  constructor
  · intro i hi g hg c t ht;exact (run (dim F) (PermissionIndexedFile.write F) _).trans (actual.1 i hi g hg c t ht)
  · intro i hi c a;exact (run (dim F) (PermissionIndexedFile.write F) _).trans (actual.2 i hi c a)

#print axioms evaluated
#print axioms ordinary
end Paper7.PermissionExposedAutomaticLayout

import Paper7.CircuitBlocksSparseCSPArchive
import Paper7.CircuitBlocksSparseCSPOriginal

/-! A fixed ordinary evaluator for the supplied circuits implements the general
local-time contract without any cited circuit-simulation or input-reader axiom. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP.Listed
open Boundary Boundary.Deployment NativeBinary NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
attribute [local irreducible] Files.Prints FileCall.Returns ExplicitFile.verifierProgram
set_option maxHeartbeats 1400000

def Call.file (a:Call):=pair a.circuit a.args
def Call.answer (a:Call):=(a.p.circuits a.j).eval a.ys

theorem check_value (a:Call) : FamilyDecision.answer (ExplicitFile.verifierProgram true) (Fields.word a.file)=a.answer := by
  apply Bool.eq_iff_iff.mpr
  have input:=ShortWitness.pair_data a.circuit a.ys
  change Fields.word a.file=_ at input
  rw [←ExplicitFile.observed,input]
  exact ExplicitFile.exact (a.p.circuits a.j) a.ys

theorem counted_file : Prints Call.raw (fun a=>[a.answer]) := by
  let ns:=fun a:Call=>![a.file.length]
  have packet:Prints Call.raw Call.file:=request_file
  have lengths (i:Fin 1):Prints Call.raw (fun a=>tally (ns a i)):=by fin_cases i;exact packet.length_
  have framed:=frame Call.raw (by decide:1≤252) ns Call.file lengths packet
  obtain ⟨D,o,f,A,e,clock,run⟩:=PermissionExposedSliceFile.ordinary (ExplicitFile.verifierProgram true) (by decide) (.constant 0) (.constant 1)
  apply framed.raw clock
  intro a
  have printed:=run (ns a) a.file
  apply printed.trans
  have bit:=check_value a
  change [rows 0 (memory a.file) ((ExplicitFile.verifierProgram true).rows (ns a)) 0]=[a.answer]
  apply congrArg (fun b:Bool=>[b])
  change rows 0 (Streaming.sym false (Fields.bits (Fields.word a.file))) ((ExplicitFile.verifierProgram true).rows (fun _=>(Fields.word a.file).1)) 0=_ at bit
  rw [Fields.bits_word] at bit
  convert bit using 3
  ext i;fin_cases i;rfl

theorem raw_length (a:Call) : a.raw.length≤8*(a.p.problem.size+1) := by
  let p:=a.p.problem
  let x:=p.x.partition
  have g:=gate_count x
  have sw:x.S≤x.original.length:=by simp only [Partition.original,Boundary.Emit.bare,Boundary.Source.sourceFile,List.length_append,Partition.S];omega
  have src:p.source.length=2*x.original.length+p.archive.length+1:=NativeDfsLeaf.Product.pair_size ..
  have gj:a.j.val<x.g:=by have h:=a.j.isLt;change a.j.val<a.p.x.I+(a.p.x.v+1);omega
  have occurs:a.p.x.I≤x.g:=by change a.p.x.I≤a.p.x.I+(a.p.x.v+1);omega
  have scope:(a.p.x.scope a.j).length≤a.p.x.I:=by
    simp only [Shape.scope,List.length_map,Shape.occurrences]
    exact (List.length_filter_le ..).trans List.length_finRange.le
  have length_:a.args.length=(a.p.x.scope a.j).length:=List.length_ofFn
  have inner:(pair (tally a.j.val) a.args).length=2*a.j.val+a.args.length+1:=by simp only [NativeDfsLeaf.Product.pair_size,Files.tally,List.length_replicate]
  have outer:a.raw.length=2*p.archive.length+(pair (tally a.j.val) a.args).length+1:=NativeDfsLeaf.Product.pair_size ..
  change a.raw.length≤8*(p.source.length+p.x.w+1)
  omega

theorem local_circuits : ∃L:Decider,∃l:Fin L.k,∃A e:ℕ,∀p:Instance,
    let P:=A*(p.problem.size+1)^e
    Evaluates p.problem L l P P := by
  obtain ⟨L,l,B,b,calls⟩:=counted_file.returns
  refine ⟨L,l,B*9^b,b,?_⟩
  intro p
  dsimp only
  intro j xs len
  let y:Fin (p.x.scope j).length→Bool:=bits xs
  let a:Call:=⟨p,j,y⟩
  have input_:List.ofFn y=xs:=by
    apply List.ext_getElem (by rw [List.length_ofFn,len];rfl)
    intro i _ h
    simp only [List.getElem_ofFn,y,bits,List.getElem?_eq_getElem h,Option.getD_some]
  obtain ⟨t,ht,got⟩:=calls a
  have small:a.raw.length+1≤9*(p.problem.size+1):=by have x:=raw_length a;change a.raw.length≤8*(p.problem.size+1) at x;omega
  have price:B*(a.raw.length+1)^b≤(B*9^b)*(p.problem.size+1)^b:=by
    rw [Nat.mul_assoc,←Nat.mul_pow];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
  have limit:=ht.trans price
  refine ⟨t,limit,?_⟩
  have ran:=space_mono got limit
  change FileCall.Returns L l (Fields.word (p.problem.call j (List.ofFn y))) (Fields.word [(p.circuits j).eval y]) t _ at ran
  rw [input_] at ran
  exact ran

end Paper7.CircuitBlocks.SparseCSP.Listed
#print axioms Paper7.CircuitBlocks.SparseCSP.Listed.local_circuits

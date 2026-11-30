import Paper7.DNNFOriginalRecordMachine
import Paper7.WordMultiTapeCompiledExecution

/-! The original variable-length projected file is now produced by one
fixed ordinary machine. Its two finite input files are the original bits
and their public address-record description. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.Physical
open Guarded StreamCode

theorem printed (xs : List Fetch) (mem : ℤ→Bool) (out : List Bool) (live : ∀x∈xs,x.instr≠.plain .halt)
    (verified : Flat.Printed (ops xs) mem out) :
    ∃t,t≤6*(ops xs).length+9 ∧
      let R:=run machine (Physical.start xs mem) t
      R.head 4=out.length ∧ (∀j : Fin out.length,R.tape 4 j.val 0=out.get j) ∧ machine.table[code (read R)]=none := by
  have useful : ∀i∈ops xs,i≠.plain .halt:=fun i h e=>op_live xs live (e ▸ h)
  let f:=Guarded.tape (ops xs)
  let s:=Guarded.eval (ops xs) (Interpreter.fresh mem)
  have segment:=Guarded.segment f (Interpreter.fresh mem) (ops xs) rfl useful (Guarded.from_tape _)
  change run Guarded.machine (Guarded.config f (Interpreter.fresh mem)) _=Guarded.config f s at segment
  let C:=run Guarded.machine (Guarded.config f (Interpreter.fresh mem)) (ops xs).length
  obtain ⟨_,_,ending,values⟩:=verified
  change C.head 2=out.length at ending
  have outpos : C.head 2=s.out:=congrArg (fun c=>c.head 2) segment
  have written (z : ℤ) : C.tape 2 z 0=s.stream z:=congrArg (fun c=>c.tape 2 z 0) segment
  obtain ⟨t,ht,_,size,data,stop_⟩:=execute xs mem live
  have bill:=price_bound xs
  have small:=(Printer.relative_cost xs).1
  change (file xs).length≤2*(ops xs).length at small
  refine ⟨t,by omega,size.trans (outpos.symm.trans ending),fun j=>(data j.val).trans ((written j.val).symm.trans (values j)),stop_⟩

end Paper7.WordSimulation.MultiTape.RecordSource.Physical
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
open OrdinarySource OrdinaryFile OrdinaryFile.Writer OrdinaryScan BitRows BitStream WordSimulation DefinitionalCNF
open WordSimulation.MultiTape

theorem fixed_record_projection {V W : Type} [DecidableEq V] [DecidableEq W] {m n : ℕ} (e : V≃Fin m) (f : W≃Fin n)
    (w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool)
    (conn : s.asTree.connected) (cover : s.asTree.primal F) (hw : s.asTree.bounded w)
    (unique : prune=true→∀(x : V→Bool)(y z : W→Bool),Holds F (Sum.elim x y ∘ (joined e f).symm)→
      Holds F (Sum.elim x z ∘ (joined e f).symm)→y=z) :
    let src:=(sourceCodec (address (m+n))).bits (s,F)
    let xs:=publicRecords m n w (erased s) (F.map List.length) prune
    let g:=(leaves s*(w+3)-1)*2^w*5
    let H:=bitsBound g (addressWidth m)
    let X:=growthArgument (addressWidth (m+n)) w (leaves s) (occurrences s).length (height s) F.length (literals F)
    let bound:=price src.length (2+growthPoly X) H
    ∃(out : Tape)(D : DAG V g)(t : ℕ),t≤6*bound+9 ∧
      let R:=MultiTape.run RecordSource.Physical.machine (RecordSource.Physical.start xs (input src)) t
      R.head 4=out.length ∧ (∀j : Fin out.length,R.tape 4 j.val 0=out.get j) ∧
      RecordSource.Physical.machine.table[MultiTape.code (MultiTape.read R)]=none ∧
      (file ((address m).via e)).parse out=some (⟨g,D⟩,[]) ∧ out.length≤H ∧ D.Decomp ∧ (prune=true→D.Deterministic) ∧
      ∀x,D.sem x D.root ↔ ∃y : W→Bool,Holds F (Sum.elim x y ∘ (joined e f).symm) := by
  let xs:=publicRecords m n w (erased s) (F.map List.length) prune
  have live : ∀x∈xs,x.instr≠.plain .halt:=RecordSource.StreamCode.live_records _ _
  have equal : RecordSource.StreamCode.ops xs=code m n w s F prune:=records_correct ..
  obtain ⟨out,D,actual,fmt,sz,bill,dec,det,truth⟩:=source_machine e f w s F prune conn cover hw unique
  obtain ⟨t,ht,head,data,stop⟩:=RecordSource.Physical.printed xs _ out live (equal.symm ▸ actual)
  rw [equal] at ht
  exact ⟨out,D,t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 bill) _),head,data,stop,fmt,sz,dec,det,truth⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.fixed_record_projection

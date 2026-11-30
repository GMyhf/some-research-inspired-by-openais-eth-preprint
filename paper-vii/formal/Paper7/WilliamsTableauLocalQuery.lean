import Paper7.WilliamsTableauStartFile

noncomputable section
namespace Paper7.WilliamsTableau
open WilliamsHierarchy WordSimulation.MultiTape MainUniform MainUniform.Numbers MainUniform.SparseLogic
open NativeDfsControl NativeDfsControl.Files CircuitEncoding ReductionLanguages
structure Location where
  I:Instance
  t:Cell I.h
  z:Cell I.d
namespace Location
def args (q:Location):Fin (q.I.h+q.I.d)→Bool:=Fin.append (bits q.t) (bits q.z)
def file (q:Location):Word:=Files.pair q.I.source (List.ofFn q.args)
theorem source:Computes file (Instance.source∘I):=(copy file).computes.first
theorem split_:Computes file (fun q=>Files.pair (Code.field q.I.h q.t.val) (Code.field q.I.d q.z.val)):=by
  have inp:Computes file (fun q=>Code.field q.I.h q.t.val++Code.field q.I.d q.z.val):=by
    apply (copy file).computes.second.congr;intro q;exact List.ofFn_fin_append ..
  apply ((Access.hSize source).both inp).then_
  exact (splitAt_ (fun q:Location=>Code.field q.I.h q.t.val) (fun q=>Code.field q.I.d q.z.val) (fun q=>tally q.I.h)
    (fun q=>by simp only [tally,Code.field_length,List.length_replicate])).computes
theorem timeFile:Fields.B file (Instance.h∘I) (fun q=>q.t.val):=split_.first
theorem zoneFile:Fields.B file (Instance.d∘I) (fun q=>q.z.val):=split_.second
def nextT (q:Location):Cell q.I.h:=⟨(q.t.val+1)%2^q.I.h,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
theorem nextFile:Fields.B file (Instance.h∘I) (fun q=>q.nextT.val):=by
  have fit (q:Location):1<2^q.I.h:=(Nat.one_le_two_pow).trans_lt q.I.time_room
  exact Fields.plusMod (fun q=>q.t.isLt) fit timeFile (Fields.unary fit (Access.hSize source) (const file 1))
theorem early:Test file (fun q=>q.t.val<q.I.T):=by
  let first:=fun q:Location=>(⟨0,Nat.succ_pos q.I.exponent⟩:Fin q.I.h)
  let bit:=fun q:Location=>(bits q.t) (first q)
  have key_:Computes file (fun q=>[bit q]):=
    FilterRank.bit_ file (Instance.h∘I) (fun q=>bits q.t) first timeFile (const file 0)
  apply replace (not_ (Fixed.boolTest key_));intro q;change (¬decide (2^q.I.exponent≤q.t.val)=true)↔_
  simp only [decide_eq_true_eq,not_le];rfl
def good (p:Program) (q:Location):Prop:=
  let r:=q.I.row p q.t
  (q.t.val=0→ r.initial q.I.T (CircuitLanguages.Fields.word q.I.x) q.z) ∧
  (q.t.val≤q.I.T→ r.reads q.z) ∧
  (q.t.val<q.I.T→ r.next (q.I.row p q.nextT) q.I.T q.z) ∧
  (q.t.val=q.I.T→ r.final)
theorem goodFile (p:Program):Test file (good p):=by
  have h:=Access.hSize source
  have zero:=Fields.equal (fun q:Location=>q.t.isLt) (fun q=>Nat.two_pow_pos q.I.h) timeFile
    (Fields.unary (fun q=>Nat.two_pow_pos q.I.h) h (const file 0))
  have last:=Fields.equal (fun q:Location=>q.t.isLt) (fun q=>q.I.time_room) timeFile (Fields.high (Access.exponent source))
  have upto:Test file (fun q=>q.t.val≤q.I.T):=replace (or_ early last) (fun _=>by omega)
  exact and_ (imp zero (Access.initialCellFile p source t z timeFile zoneFile))
    (and_ (imp upto (Access.readCell p source t z timeFile zoneFile))
     (and_ (imp early (Access.advanceCell p source t nextT z timeFile nextFile zoneFile))
       (imp last (Access.stop p source t timeFile))))
end Location
end Paper7.WilliamsTableau
#print axioms Paper7.WilliamsTableau.Location.goodFile

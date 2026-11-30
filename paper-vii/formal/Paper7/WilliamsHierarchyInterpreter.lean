import Paper7.WilliamsHierarchyPath

/-! A total ordinary polynomial-time interpreter reads an encoded
machine, an input and the complete branch record. Its output bit equals
acceptance on the real path, including early halting and the empty path. -/
noncomputable section
namespace Paper7.WilliamsHierarchy.Trial
open WordSimulation.MultiTape CircuitRace MainUniform NativeDfsControl NativeDfsControl.Files NativeValueOracle.Capped
open CircuitLanguages NativeDfsLeaf.MaskFile
abbrev Stage:=Σu:Trial,Fin u.rounds
def source (z:Stage):Word:=z.1.frame z.2.val
def done_ (z:Stage):Bool:=decide (z.2.val=z.1.branch.length)
def out (z:Stage):Word:=decide (z.2.val+1=z.1.rounds)::z.1.frame (z.2.val+1)
theorem check:Computes source (fun z=>[done_ z]):=by
  apply ((copy source).second.second.ifEmpty (constant source [true]) (constant source [false])).computes.congr
  intro z;have h:=z.2.isLt;change z.2.val<z.1.branch.length+1 at h
  change (if (z.1.branch.drop z.2.val).length=0 then [true] else [false])=_
  rw [List.length_drop];unfold done_;by_cases e:z.2.val=z.1.branch.length <;>simp [e,show z.1.branch.length-z.2.val=0 ↔ z.2.val=z.1.branch.length by omega]
theorem step:Computes source out:=by
  apply PermissionBridgeOrdinary.cases_file source out done_ check
  · let X:={z:Stage//done_ z=false};let base:X→Stage:=Subtype.val
    have lt_ (z:X):z.val.2.val<z.val.1.branch.length:=by
      have ne:=of_decide_eq_false z.property;have h:=z.val.2.isLt;change _≠_ at ne;change _<z.val.1.branch.length+1 at h;omega
    let b:=fun z:X=>z.val.1.branch[z.val.2.val]'(lt_ z)
    let r:=fun z:X=>z.val.1.branch.drop (z.val.2.val+1)
    let req:=fun z:X=>(⟨z.val.1.p,z.val.1.at_ z.val.2.val,b z⟩:Tick)
    let s:=source∘base
    have old:Computes s s:=(copy s).computes
    have tail:Computes s (fun z:X=>b z::r z):=old.second.second.congr (fun z=>(List.getElem_cons_drop (lt_ z)).symm)
    have bytes:Computes s (Tick.file∘req):=old.first.both (old.second.first.both (tail.then_ (takeBit b r).computes))
    have move:=bytes.then_ (Tick.advance.reindex req)
    have frame:=old.first.both (move.both (tail.then_ (dropOne b r).computes))
    apply ((constant s [false]).computes.append frame).congr;intro z
    have atEq:(req z).next=z.val.1.at_ (z.val.2.val+1):=by
      unfold at_ Path.go;rw [List.take_succ_eq_append_getElem (lt_ z),List.foldl_append];rfl
    change false::pair z.val.1.p.file (pair (req z).next.file (r z))=out z.val
    rw [atEq];unfold out;rw [show decide (z.val.2.val+1=z.val.1.rounds)=false from decide_eq_false (by have l:=lt_ z;unfold rounds;omega)];rfl
  · let X:={z:Stage//done_ z=true};let base:X→Stage:=Subtype.val
    apply ((constant (source∘base) [true]).computes.append (copy (source∘base)).computes).congr
    intro z;have e:z.val.2.val=z.val.1.branch.length:=of_decide_eq_true z.property
    simp only [Function.comp_apply,base,source,List.cons_append,List.nil_append]
    unfold out;rw [show decide (z.val.2.val+1=z.val.1.rounds)=true from decide_eq_true (congrArg (·+1) e)]
    apply congrArg (true::·);unfold frame;rw [e];unfold at_
    rw [List.take_length,List.take_of_length_le (Nat.le_succ _),List.drop_length,List.drop_of_length_le (Nat.le_succ _)]

theorem traversed:Computes raw (fun p=>p.frame p.rounds):=by
  have init_:Prints raw (fun p:Trial=>p.frame 0):=by
    have copy_:Computes raw raw:=(copy raw).computes
    have a:Computes raw (Start.file∘toStart):=copy_.first.both copy_.second.first
    have get:=a.then_ (Start.initial.reindex toStart)
    exact totalize (copy_.first.both (get.both copy_.second.second))
  apply Loops.bounded raw _ rounds frame (fun _=>Nat.succ_pos _) 100 2 (fun u j _=>u.budget j) 2 1 _ init_ (copy _) step
  intro u;have h:=u.dimensions.2.2.2.1;change u.branch.length+1≤_;rw [pow_one];omega

theorem accepts:Prints raw (fun u=>[decide (u.p.accepts (Fields.word u.input) u.branch)]):=by
  let src:=fun u:Trial=>u.frame u.rounds
  have c:Computes src src:=(copy src).computes
  have req:Computes src (Tick.file∘finalTick):=c.first.both (c.second.first.both (constant src [false]).computes)
  have yes:=req.then_ (Tick.acceptBit.reindex finalTick)
  have live:=req.then_ (Tick.live.reindex finalTick)
  apply totalize (traversed.then_ ((Loops.choose live (constant src [false]).computes yes).congr _))
  intro u
  let C:=u.p.observed (Fields.word u.input) u.branch
  let x:=u.finalTick
  have e:=u.last_rep
  have key:u.p.D.machine.table[code (read C)]=u.p.D.machine.table[x.index]:=by rw [e.read];rfl
  have reg:C.register u.p.D.accept=x.s.regs x.p.D.accept:=congrFun e.1 _
  have stop:x.action.isSome=false↔u.p.halt C:=by
    change (u.p.row x.index false).isSome=false ↔ u.p.D.machine.table[code (read C)]=none
    rw [key];unfold Program.row;cases u.p.D.machine.table[x.index] <;>simp
  change (if x.action.isSome then [false] else [x.s.regs x.p.D.accept])=[decide (u.p.accepts (Fields.word u.input) u.branch)]
  by_cases h:x.action.isSome=false
  · rw [h];simp only [Bool.false_eq_true,if_false,List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq];exact ⟨fun t=>⟨stop.mp h,reg.trans t⟩,fun t=>reg ▸ t.2⟩
  · have v:x.action.isSome=true:=Bool.eq_true_of_not_eq_false h
    have not_:¬u.p.accepts (Fields.word u.input) u.branch:=fun t=>h (stop.mpr t.1)
    rw [v,if_pos rfl,decide_eq_false not_]
end Paper7.WilliamsHierarchy.Trial
#print axioms Paper7.WilliamsHierarchy.Trial.accepts

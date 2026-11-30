import Paper7.MainUniformCloneIncidence

/-! A polynomial-clock ordinary machine computes the genuine successor
wire from the current numerical name and the two raw occurrence columns.
Swaps implement chronological insertion into the original copy cycles. -/
noncomputable section
namespace Paper7.MainUniform.CloneIncidence.Plain
open NativeDfsControl NativeDfsControl.Files NativeValueOracle.Capped Numbers Labels
open scoped BigOperators

theorem arg (j:Fin 4):Numbers.N file (fun p=>p.dims j):=(copy file).computes.first.then_ (tuple_field _ j).computes
theorem charge (p:Plain) (j:Fin 4):p.dims j≤p.file.length:=by
  have h:=RegionHierarchy.Deployment.tuple_charge p.dims j;rw [file,NativeDfsLeaf.Product.pair_size];omega
theorem bankAt {α:Type} {s:α→Word} {w n:α→ℕ} (f:(x:α)→Fin (n x)→ℕ) (i:(x:α)→Fin (n x)) (fit:∀x,f x (i x)≤w x)
    (width:Numbers.N s w) (num:Numbers.N s (fun x=>(i x).val)) (tape:Computes s (fun x=>bank (w x) (n x) (expand (f x)))):
    Numbers.N s (fun x=>f x (i x)):=by
  apply (read w n (fun x=>(i x).val) (fun x=>expand (f x)) (fun x=>(i x).isLt) (fun x=>(expanded (f x) (i x)).le.trans (fit x))
    width num tape).congr
  intro x;exact congrArg tally (expanded (f x) (i x))
theorem var_ {α:Type} {s:α→Word} (f:α→Plain) (i:(x:α)→Fin (f x).I) (raw:Computes s (file∘f)) (num:Numbers.N s (fun x=>(i x).val)):
    Numbers.N s (fun x=>((f x).var (i x)).val):=
  bankAt (fun x j=>((f x).var j).val) i (fun x=>((f x).var (i x)).isLt.le) (raw.then_ ((arg 0).reindex f)) num raw.second.first.first
theorem fac_ {α:Type} {s:α→Word} (f:α→Plain) (i:(x:α)→Fin (f x).I) (raw:Computes s (file∘f)) (num:Numbers.N s (fun x=>(i x).val)):
    Numbers.N s (fun x=>((f x).fac (i x)).val):=
  bankAt (fun x j=>((f x).fac j).val) i (fun x=>((f x).fac (i x)).isLt.le) (raw.then_ ((arg 1).reindex f)) num raw.second.first.second

structure Cursor where
  p : Plain
  u : Fin p.N
namespace Cursor
def source (x:Cursor):Word:=pair x.p.file (tally x.u.val)
def val_ (x:Cursor) (j:ℕ):Fin x.p.N:=x.p.address (CloneCycle.stage x.p.var j (x.p.address.symm x.u))
def state (x:Cursor) (j:ℕ):Word:=pair x.source (pair (tally j) (tally (x.val_ j).val))
def rounds (x:Cursor):ℕ:=x.p.I+1
theorem final_ (x:Cursor):x.val_ x.rounds=x.p.orbit x.u:=by simp only [val_,rounds,CloneCycle.stage,dif_neg (Nat.lt_irrefl _)];rfl
theorem init_ (x:Cursor):x.val_ 0=x.u:=x.p.address.apply_symm_apply _
theorem next (x:Cursor) (j:Fin x.p.I):
    (x.val_ (j.val+1)).val=if (x.val_ j.val).val=(x.p.var j).val then x.p.V+j.val
      else if (x.val_ j.val).val=x.p.V+j.val then (x.p.var j).val else (x.val_ j.val).val:=by
  let a:=CloneCycle.stage x.p.var j.val (x.p.address.symm x.u)
  have left:(x.val_ j.val).val=(x.p.var j).val↔a=.inl (x.p.var j):=by
    change (x.p.address a).val=(x.p.address (.inl (x.p.var j))).val↔_;rw [Fin.val_inj,x.p.address.injective.eq_iff]
  have right:(x.val_ j.val).val=x.p.V+j.val↔a=.inr j:=by
    change (x.p.address a).val=(x.p.address (.inr j)).val↔_;rw [Fin.val_inj,x.p.address.injective.eq_iff]
  simp only [left,right];change (x.p.address (CloneCycle.stage x.p.var (j.val+1) (x.p.address.symm x.u))).val=_
  rw [CloneCycle.stage,dif_pos j.isLt,Equiv.trans_apply,CloneCycle.exchange,Equiv.swap_apply_def]
  change (x.p.address (if a=.inl (x.p.var j) then .inr j else if a=.inr j then .inl (x.p.var j) else a)).val=_
  split_ifs <;>rfl

abbrev Iter:=Σx:Cursor,Fin x.rounds
def tape (z:Iter):Word:=z.1.state z.2.val
theorem original_:Computes tape (fun z=>z.1.p.file):=(copy tape).computes.first.first
theorem count:Numbers.N tape (fun z=>z.1.p.I):=original_.then_ ((arg 2).reindex (fun z:Iter=>z.1.p))
theorem limit:Numbers.N tape (fun z=>z.1.rounds):=plus count (const tape 1)
theorem index_:Numbers.N tape (fun z=>z.2.val):=(copy tape).computes.second.first
theorem current:Numbers.N tape (fun z=>(z.1.val_ z.2.val).val):=(copy tape).computes.second.second
theorem updated:Numbers.N tape (fun z=>(z.1.val_ (z.2.val+1)).val):=by
  let flag:=fun z:Iter=>decide (z.2.val<z.1.p.I)
  apply PermissionBridgeOrdinary.cases_file tape _ flag (lt_ index_ count)
  · apply (current.reindex Subtype.val).congr;intro z
    have late:=of_decide_eq_false z.property
    change tally (z.val.1.val_ z.val.2.val).val=_
    simp only [Function.comp_apply,val_,CloneCycle.stage,dif_neg late]
  · let T:={z:Iter//flag z=true};let v:T→Iter:=Subtype.val
    let p:=fun z:T=>z.val.1.p
    let i:=fun z:T=>(⟨z.val.2.val,of_decide_eq_true z.property⟩:Fin (p z).I)
    have owner:=var_ p i (original_.reindex v) (index_.reindex v)
    have number:=plus ((original_.reindex v).then_ ((arg 0).reindex p)) (index_.reindex v)
    have at_:=current.reindex v
    apply (chooseN (equals at_ owner) number (chooseN (equals at_ number) owner at_)).congr
    intro z;dsimp only [Function.comp_apply,i,v,p];simp only [decide_eq_true_eq];exact congrArg tally (z.val.1.next (i z)).symm

set_option maxHeartbeats 1600000 in
theorem step:Computes tape (fun z=>decide (z.2.val+1=z.1.rounds)::z.1.state (z.2.val+1)):=by
  have inc:Numbers.N tape (fun z=>z.2.val+1):=plus index_ (const tape 1)
  have source_:Computes tape (fun z=>z.1.source):=(copy tape).computes.first
  have st:Computes tape (fun z=>z.1.state (z.2.val+1)):=source_.both (inc.both updated)
  have flag:Computes tape (fun z=>[decide (z.2.val+1=z.1.rounds)]):=equals inc limit
  apply (flag.append st).congr;intro z;rfl
set_option maxHeartbeats 1400000 in
theorem computed:Numbers.N source (fun x=>(x.p.orbit x.u).val):=by
  have start:Prints source (fun x=>x.state 0):=by
    apply ((copy source).both ((constant source []).both (copy source).second)).congr;intro x;simp only [state,init_,tally,List.replicate_zero]
  have finish:Prints (fun x:Cursor=>x.state x.rounds) (fun x=>tally (x.p.orbit x.u).val):=by
    apply (copy _).second.second.congr;intro x;rw [final_]
  have extent (x:Cursor):x.p.V≤x.source.length ∧ x.p.I≤x.source.length:=by
    have a:x.p.V≤x.p.file.length:=x.p.charge 0;have b:x.p.I≤x.p.file.length:=x.p.charge 2
    rw [source,NativeDfsLeaf.Product.pair_size];omega
  apply Loops.bounded source _ rounds state (fun _=>Nat.succ_pos _) 9 1 _ 2 1 _ start finish step
  · intro x j h;have e:=extent x;have v:(x.val_ j).val<x.p.V+x.p.I:=(x.val_ j).isLt
    simp only [state,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,pow_one];change j≤x.p.I+1 at h;omega
  · intro x;have e:=extent x;change x.p.I+1≤_;simp only [pow_one];omega
end Cursor
end Paper7.MainUniform.CloneIncidence.Plain
#print axioms Paper7.MainUniform.CloneIncidence.Plain.Cursor.computed

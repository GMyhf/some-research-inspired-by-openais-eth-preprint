import Paper7.MainUniformClauseModels
import Paper7.MainUniformSumDispatch

/-! Original literal slots retain their presence bits, variable indices
and signs. Unary names, Boolean tests and every frame are materialized.
A missing clause position has no primary variable or primary marker. -/
noncomputable section
namespace Paper7.MainUniform.ClausePrefix.Raw
open CloneIncidence MarkedIncidence NativeDfsControl NativeDfsControl.Files Numbers Labels SumDispatch
def dims (p:Raw):Fin 4→ℕ:=![p.n,p.c,p.k,p.m]
def rawVar {n:ℕ} (o:Option (Fin n×Bool)):ℕ:=o.elim 0 (fun l=>l.1.val)
def rawSign {n:ℕ} (o:Option (Fin n×Bool)):Bool:=o.elim true Prod.snd
def code {n:ℕ} (o:Option (Fin n×Bool)):Word:=pair [o.isSome] (pair (tally (rawVar o)) [rawSign o])
def primaryFile (p:Raw) (v:Fin p.n):Word:=pair (entry (p.pin v false)) (entry (p.pin v true))
def source (p:Raw):Word:=pair (tuple p.dims) (pair
  (Records.serial (List.ofFn (fun i:Fin p.A=>code (p.item (p.slot.symm i))))) (Records.serial (List.ofFn p.primaryFile)))
theorem arg (j:Fin 4):N source (fun p=>p.dims j):=(copy source).computes.first.then_ (tuple_field _ j).computes
theorem a_:N source A:=mul (arg 1) (arg 2)
theorem u_:N source U:=plus (arg 0) (plus (const source 1) a_)
theorem s_:N source S:=plus (mul a_ (const source 4)) (plus (arg 1) (const source 1))
theorem p_:N source P:=mul s_ (const source 3)
theorem getFin {α:Type} {src:α→Word} {n:α→ℕ} (f:(x:α)→Fin (n x)→Word) (i:(x:α)→Fin (n x))
    (data_:Computes src (fun x=>Records.serial (List.ofFn (f x)))) (index:N src (fun x=>(i x).val)):
    Computes src (fun x=>f x (i x)):=by
  let q:=fun x=>(⟨(i x).val,by simpa only [List.length_ofFn] using (i x).isLt⟩:Fin (List.ofFn (f x)).length)
  apply (Records.get_ src (fun x=>List.ofFn (f x)) q data_ index).congr;intro x;simp only [q,List.getElem_ofFn]

def signed {n:ℕ} (l:Fin n×Bool):Word:=pair (tally l.1.val) [l.2]
def triplet (p:Raw) (r:p.Row):Word:=Records.serial (List.ofFn (fun j:Fin 3=>signed (p.literals r j)))
theorem triple_eq (f:Fin 3→Word):Records.serial (List.ofFn f)=pair (f 0) (pair (f 1) (pair (f 2) [])):=by
  change Records.serial [f 0,f 1,f 2]=_;rw [Records.cons,Records.cons,Records.cons];rfl
theorem triple_ {α:Type} {s:α→Word} (f:α→Fin 3→Word) (a:Computes s (fun x=>f x 0)) (b:Computes s (fun x=>f x 1)) (c:Computes s (fun x=>f x 2)):
    Computes s (fun x=>Records.serial (List.ofFn (f x))):=by
  apply (a.both (b.both (c.both (constant s []).computes))).congr;intro x;exact (triple_eq _).symm

abbrev G:=Item (fun p:Raw=>p.A*4)
def stage (z:G):Raw:=z.1
def gateFile:=key source (n:=fun p=>p.A*4)
def numbers (z:G):Fin z.1.A×Fin 4:=finProdFinEquiv.symm z.2
def s (z:G):z.1.Slot:=z.1.slot.symm (numbers z).1
def bits (z:G):Bool×Bool:=pairCode.symm (numbers z).2
def op (z:G):z.1.Row:=.inl (s z,bits z)
theorem raw_:Computes gateFile (source∘stage):=SumDispatch.source source _
theorem index_:N gateFile (fun z=>z.2.val):=ordinal source _
theorem slot_:N gateFile (fun z=>(numbers z).1.val):=quot index_ (const gateFile 4) (fun _=>by decide)
theorem condition_:N gateFile (fun z=>(numbers z).2.val):=rem_ index_ (const gateFile 4) (fun _=>by decide)
theorem entry_:Computes gateFile (fun z=>code (z.1.item (s z))):=
  getFin (fun z:G=>fun i=>code (z.1.item (z.1.slot.symm i))) (fun z=> (numbers z).1) raw_.second.first slot_
theorem offset_:N gateFile (fun z=>(s z).2.val):=rem_ slot_ (raw_.then_ ((arg 2).reindex stage)) (fun z=>z.1.kpos)
theorem atomId:N gateFile (fun z=>(z.1.atom (s z)).1.val):=by
  have value:=entry_.second.first;have original:=raw_.then_ ((arg 0).reindex stage)
  apply (chooseN entry_.first value original).congr;intro z
  change tally (if (z.1.item (s z)).isSome then rawVar _ else z.1.n)=_
  unfold atom;dsimp only;cases h:z.1.item (s z) <;>rfl
theorem signBit:Computes gateFile (fun z=>[(z.1.atom (s z)).2]):=by
  apply entry_.second.second.congr;intro z;unfold atom;cases h:z.1.item (s z) <;>rfl
theorem prior:N gateFile (fun z=>(z.1.prev (s z)).val):=by
  have n:=raw_.then_ ((arg 0).reindex stage)
  let a:=fun z:G=>(numbers z).1.val
  have before:=plus n (plus (const gateFile 1) (minus slot_ (const gateFile 1)))
  apply (chooseN (equals offset_ (const gateFile 0)) n before).congr;intro z
  simp only [decide_eq_true_eq,prev]
  by_cases first:(s z).2.val=0
  · rw [if_pos first,if_pos first];rfl
  · rw [if_neg first,if_neg first]
    have idx:z.1.slot (s z)=(numbers z).1:=z.1.slot.apply_symm_apply _
    have low:0<(s z).2.val:=Nat.pos_of_ne_zero first
    have cur:((numbers z).1.val)=(s z).2.val+z.1.k*(s z).1.val:=congrArg Fin.val idx.symm
    change tally (z.1.n+(1+((numbers z).1.val-1)))=tally (z.1.n+(1+((s z).2.val-1+z.1.k*(s z).1.val)))
    rw [cur];apply congrArg tally;omega

theorem outputId:N gateFile (fun z=>(z.1.gate (s z)).val):=by
  have o:=plus (raw_.then_ ((arg 0).reindex stage)) (plus (const gateFile 1) slot_)
  apply o.congr;intro z
  have eq_:=z.1.slot.apply_symm_apply (numbers z).1
  exact congrArg (fun i:Fin z.1.A=>tally (z.1.n+(1+i.val))) eq_.symm
theorem bitFiles:Computes gateFile (fun z=>[(bits z).1]) ∧ Computes gateFile (fun z=>[(bits z).2]):=by
  let b:G→Fin 2×Fin 2:=fun z=>finProdFinEquiv.symm (numbers z).2
  have top:N gateFile (fun z=>(b z).1.val):=quot condition_ (const gateFile 2) (fun _=>by decide)
  have low:N gateFile (fun z=>(b z).2.val):=rem_ condition_ (const gateFile 2) (fun _=>by decide)
  constructor
  · apply (equals top (const gateFile 1)).congr;intro z;change [decide ((b z).1.val=1)]=[finTwoEquiv (b z).1]
    generalize (b z).1=i;fin_cases i <;>rfl
  · apply (equals low (const gateFile 1)).congr;intro z;change [decide ((b z).2.val=1)]=[finTwoEquiv (b z).2]
    generalize (b z).2=i;fin_cases i <;>rfl
end Paper7.MainUniform.ClausePrefix.Raw
#print axioms Paper7.MainUniform.ClausePrefix.Raw.prior
#print axioms Paper7.MainUniform.ClausePrefix.Raw.atomId

import Paper7.CircuitLanguageExactWidthNamedPad

/-! Local decoding of real unary predecessor distances in the original
seven-track stream. Each genuine terminal contributes one gate. A
width field, tick, or divider contributes no free variable or gate. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open NativeBoolean
def tick? : Symbol→Bool | .tick=>true | _=>false
def streak (h : List Symbol):ℕ:=(h.takeWhile tick?).length
def atom (h : List Symbol):Symbol→Option NativeBoolean.Op
  | .literal b=>some (.constant b)
  | .finish k=>let y:=streak h;some (k.make (streak (h.drop (y+1))) y)
  | _=>none
def decode (h : List Symbol):List Symbol→List NativeBoolean.Op
  | []=>[] | s::ss=>(atom h s).toList++decode (s::h) ss
def reset_ (h : List Symbol):Prop:=streak h=0

theorem streak_ticks (n : ℕ) (h : List Symbol):streak (List.replicate n .tick++h)=n+streak h:=by
  induction n with
  | zero=>simp
  | succ n ih=>simp only [List.replicate_succ,List.cons_append,streak,List.takeWhile_cons_of_pos (show tick? .tick=true from rfl),List.length_cons] at *;omega
theorem consumed (n : ℕ) (h t : List Symbol):decode h (List.replicate n .tick++t)=decode (List.replicate n .tick++h) t:=by
  induction n generalizing h with
  | zero=>simp
  | succ n ih=>
    rw [List.replicate_succ,List.cons_append,decode]
    change decode (.tick::h) (List.replicate n .tick++t)=_
    rw [ih,show List.replicate n .tick++(.tick::h)=.tick::(List.replicate n .tick++h) by
      calc List.replicate n .tick++(.tick::h)=(List.replicate n .tick++[.tick])++h:=by rw [List.append_assoc,List.singleton_append]
           _=List.replicate (n+1) .tick++h:=by rw [List.replicate_succ']
           _=_:=by rw [List.replicate_succ,List.cons_append]]
    rfl

theorem bin_record (k : Kind) (x y : ℕ) (h tail : List Symbol) (early:reset_ h):
    decode h (binaryRecord k x y++tail)=k.make x y::decode ((binaryRecord k x y).reverse++h) tail:=by
  let left:=List.replicate x Symbol.tick++h
  let middle:=Symbol.divider::left
  let final_:=List.replicate y Symbol.tick++middle
  have yy:streak final_=y:=by rw [show final_=List.replicate y .tick++middle from rfl,streak_ticks];rfl
  have xx:streak (final_.drop (y+1))=x:=by
    have dr:final_.drop (y+1)=left:=by
      change (List.replicate y Symbol.tick++middle).drop (y+1)=left
      simpa only [List.length_replicate,middle,List.drop_succ_cons,List.drop_zero] using
        List.drop_length_add_append (l₁:=List.replicate y Symbol.tick) (l₂:=middle) 1
    rw [dr,show left=List.replicate x .tick++h from rfl,streak_ticks,early,Nat.add_zero]
  have history:(binaryRecord k x y).reverse++h=(.finish k)::final_:=by
    simp [binaryRecord,final_,middle,left,List.reverse_append,List.append_assoc]
  rw [history,binaryRecord,List.append_assoc,List.append_assoc,List.singleton_append,consumed,decode]
  change decode middle ((List.replicate y .tick++[.finish k])++tail)=_
  rw [List.append_assoc,List.singleton_append,consumed,decode]
  change (some (k.make (streak (final_.drop (streak final_+1))) (streak final_))).toList++_=_
  rw [yy,xx];rfl

theorem record_decoded (o : NativeBoolean.Op) (h tail : List Symbol) (t:reset_ h):
    decode h (NativeBoolean.record o++tail)=o::decode ((NativeBoolean.record o).reverse++h) tail ∧
      reset_ ((NativeBoolean.record o).reverse++h):=by
  cases o with
  | constant b=>exact ⟨rfl,rfl⟩
  | add a b=>exact ⟨bin_record .add a b h tail t,by simp [reset_,streak,NativeBoolean.record,binaryRecord,tick?]⟩
  | sub a b=>exact ⟨bin_record .sub a b h tail t,by simp [reset_,streak,NativeBoolean.record,binaryRecord,tick?]⟩
  | mul a b=>exact ⟨bin_record .mul a b h tail t,by simp [reset_,streak,NativeBoolean.record,binaryRecord,tick?]⟩
theorem file_decoded (os : List NativeBoolean.Op) (h : List Symbol) (t:reset_ h):decode h (NativeBoolean.file os)=os:=by
  induction os generalizing h with
  | nil=>rfl
  | cons o os ih=>change decode h (NativeBoolean.record o++NativeBoolean.file os)=_
                  have a:=record_decoded o h (NativeBoolean.file os) t;rw [a.1,ih _ a.2]

theorem decoded (D : Description):decode [] D.write=D.body:=by
  have block_ (n : ℕ) (h tail : List Symbol):decode h ((List.replicate n .tick++[.divider])++tail)=
      decode (.divider::(List.replicate n .tick++h)) tail:=by
    rw [List.append_assoc,List.singleton_append,consumed];rfl
  change decode [] (((List.replicate D.inputs .tick++[.divider])++(List.replicate D.precision .tick++[.divider]))++file D.body)=_
  rw [List.append_assoc,block_,block_]
  exact file_decoded D.body _ rfl

def at_ (xs : List Symbol) (i : ℕ):Option NativeBoolean.Op:=xs[i]?.bind (atom (xs.take i).reverse)
theorem indexed (xs h : List Symbol):
    (List.range xs.length).filterMap (fun i=>xs[i]?.bind (atom ((xs.take i).reverse++h)))=decode h xs:=by
  induction xs generalizing h with
  | nil=>rfl
  | cons s ss ih=>
    rw [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
    simp only [List.getElem?_cons_zero,List.take_zero,List.reverse_nil,List.nil_append,Option.bind_some]
    have remaining:(List.range ss.length).filterMap ((fun i=>(s::ss)[i]?.bind (atom (((s::ss).take i).reverse++h))) ∘ Nat.succ)=
        decode (s::h) ss:=by
      simpa only [Function.comp_def,List.getElem?_cons_succ,List.take_succ_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using ih (s::h)
    rw [remaining,decode]
    cases atom h s <;>rfl
theorem output_rows (D : Description):(List.range D.write.length).filterMap (at_ D.write)=D.body:=by
  simpa only [at_,List.append_nil,decoded] using indexed D.write []

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.output_rows

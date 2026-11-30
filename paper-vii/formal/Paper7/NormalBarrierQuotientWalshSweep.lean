import Paper7.NormalBarrierWalshPhysicalButterfly
/-! One finite-control transducer interleaves complete sum/difference words
directly from the two contiguous halves of a marked coefficient file.
It rereads each word pair by rewinding both actual input heads. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming
inductive Phase | plus | back | minus | halt
  deriving DecidableEq
def pc:Alphabet Phase 2 where
  put | .plus=>![false,false]|.back=>![true,false]|.minus=>![false,true]|.halt=>![true,true]
  get v:=if v 1 then (if v 0 then .halt else .minus) else (if v 0 then .back else .plus)
  exact x:=by cases x <;>rfl
structure State where
  phase:Phase
  reg:Mode
def ctl:Alphabet State 5 where
  put s:=![(pc.put s.phase) 0,(pc.put s.phase) 1,s.reg.halted,s.reg.plus,s.reg.minus]
  get v:=⟨pc.get ![v 0,v 1],⟨v 2,v 3,v 4⟩⟩
  exact s:=by obtain ⟨p,m⟩:=s;cases p <;>rfl
def forward (diff:Bool) (m:Mode):State:=⟨if diff then .minus else .plus,m⟩
def outBit (diff:Bool) (m:Mode) (c:Column):Digit:=some (c.start,if diff then (sub m c).1 else (add m c).1)
def emit_ (diff first a b:Bool) (m:Mode):Rule State Digit:=
  let c:Column:=⟨first,a,b⟩
  ⟨forward diff (advance_ m c),2,2,some (outBit diff m c)⟩
def finish_:State:=⟨.halt,entry⟩
def stop:Rule State Digit:=⟨finish_,1,1,none⟩
def rewind (m:Mode):Rule State Digit:=⟨⟨.back,m⟩,0,0,none⟩
def transition (s:State) (l r:Digit):Rule State Digit:=
  match s.phase with
  | .halt=>⟨s,1,1,none⟩
  | .plus=>match l,r with
      | some (_,a),some (false,b)=>emit_ false false a b s.reg
      | _,_=>rewind s.reg
  | .back=>match l,r with
      | some (_,a),some (true,b)=>emit_ true true a b s.reg
      | _,_=>rewind s.reg
  | .minus=>match l,r with
      | some (_,a),some (first,b)=>emit_ (!first) first a b s.reg
      | _,_=>stop
def prog:Schema State Digit Digit Digit 5 4:=⟨ctl,symbol,symbol,symbol.put,none,transition⟩
def stopped (s:State):Bool:=decide (s.phase=.halt)
def machine_:=haltMachine prog stopped

def written (side:Bool):Mode→List Column→List Digit
 | _,[]=>[]
 | m,c::cs=>outBit side m c::written side (advance_ m c) cs
theorem written_word (side:Bool) (m:Mode) (w x y:ℕ) (s:Bool):
    written side m (word w x y s)=Interleave.tag s ((bytes m (word w x y s)).map (if side then diffTrack else sumTrack)):=by
  induction w generalizing m x y s with
  | zero=>rfl
  | succ w ih=>
    simp only [word,written,bytes,List.map_cons,Interleave.tag,ih]
    cases side <;>rfl
theorem encoded (w:ℕ) (x y:FinitePrecision.Word w) (m:Mode) (side:Bool):
    written side m (word w x.val y.val true)=Interleave.tag true (NativeBinary.encode w (if side then x-y else x+y)):=by
  rw [written_word];have h:=two_words w x y m
  cases side
  · exact congrArg (Interleave.tag true) h.1
  · exact congrArg (Interleave.tag true) h.2

theorem sweep (side:Bool) (w x y:ℕ) (f g:ℤ→Digit) (p q:ℤ) (m:Mode) (old:List Digit)
    (L:∀i:Fin w,f (p+i.val)=left ((word w x y false)[i.val]'(by rw [word_length];exact i.isLt)))
    (R:∀i:Fin w,g (q+i.val)=right ((word w x y false)[i.val]'(by rw [word_length];exact i.isLt))):
    let cs:=word w x y false
    Runs prog f g ⟨forward side m,p,q,old⟩ w
      ⟨forward side (finish m cs),p+w,q+w,old++written side m cs⟩:=by
  induction w generalizing x y p q m old with
  | zero=>simp [word,finish,written,Runs,run]
  | succ w ih=>
    let c:Column:=⟨false,decide (x%2=1),decide (y%2=1)⟩
    have l:f p=left c:=by simpa [word,c] using L ⟨0,Nat.zero_lt_succ _⟩
    have r:g q=right c:=by simpa [word,c] using R ⟨0,Nat.zero_lt_succ _⟩
    have one_:Runs prog f g ⟨forward side m,p,q,old⟩ 1
        ⟨forward side (advance_ m c),p+1,q+1,old++[outBit side m c]⟩:=by
      have step_ := single prog f g (⟨forward side m,p,q,old⟩ : Streaming.State State Digit)
      cases side <;> simpa [next,l,r,prog,transition,forward,left,right,c,emit_,displacement] using step_
    have more:=ih (x/2) (y/2) (p+1) (q+1) (advance_ m c) (old++[outBit side m c])
      (fun i=>by simpa [word,add_assoc,add_comm (1:ℤ) (i.val:ℤ)] using L ⟨i.val+1,by omega⟩)
      (fun i=>by simpa [word,add_assoc,add_comm (1:ℤ) (i.val:ℤ)] using R ⟨i.val+1,by omega⟩)
    have all_:=one_.chain prog more
    simpa [c,word,finish,written,List.append_assoc,add_assoc,add_comm (1:ℕ) w,add_comm (1:ℤ) (w:ℤ)] using all_
theorem backward (n:ℕ) (p q:ℤ) (f g:ℤ→Digit) (m:Mode) (old:List Digit)
    (tail_:∀i<n,∃b,g (q-i)=some (false,b)):
    Runs prog f g ⟨⟨.back,m⟩,p,q,old⟩ n ⟨⟨.back,m⟩,p-n,q-n,old⟩:=by
  induction n generalizing p q with
  | zero=>simp [Runs,run]
  | succ n ih=>
    obtain ⟨b,at_⟩:=tail_ 0 (Nat.zero_lt_succ _);simp only [Nat.cast_zero,sub_zero] at at_
    have step_:Runs prog f g ⟨⟨.back,m⟩,p,q,old⟩ 1 ⟨⟨.back,m⟩,p-1,q-1,old⟩:=by
      have raw:=single prog f g ⟨⟨.back,m⟩,p,q,old⟩
      cases hx:f p <;>simp [next,prog,transition,at_,hx,rewind,displacement,sub_eq_add_neg] at raw ⊢ <;>exact raw
    have rest:=ih (p-1) (q-1) (by intro i hi;obtain ⟨b,hit⟩:=tail_ (i+1) (by omega);refine ⟨b,?_⟩;convert hit using 2;push_cast;ring)
    have chain:=step_.chain prog rest
    simpa only [Nat.cast_add,Nat.cast_one,show 1+n=n+1 by omega,sub_sub,
      add_comm (1:ℤ) (n:ℤ)] using chain
end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct.encoded
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct.sweep
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct.backward


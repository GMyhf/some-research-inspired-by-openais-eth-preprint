import Paper7.NormalBarrierWalshPhysicalArithmetic

/-! One fixed finite control reads two head positions on identical butterfly
tracks. It emits the entire low-endian sum and then the entire difference at
each frequency. All heads advance monotonically and each digit takes one step. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming
abbrev Pair:=Bool×Bool
structure Phase where
  halted:Bool
  side:Bool
  beginning:Bool
  deriving DecidableEq
def mode (side beginning:Bool):Phase:=⟨false,side,beginning⟩
def stop:Phase:=⟨true,false,false⟩
def register:Alphabet Phase 3 where
  put m:=![m.halted,m.side,m.beginning]
  get v:=⟨v 0,v 1,v 2⟩
  exact _:=rfl
def sourceSymbol:Alphabet Port 4 where
  put:=output
  get v:=if v 3 then some (v 0,v 1,v 2) else none
  exact x:=by cases x <;>rfl
def bit (side:Bool) (a:Pair):Bool:=if side then a.2 else a.1
def mark (z:Port):Bool:=z.elim true (fun x=>x.1)
def rule_ (m:Phase) (x y:Port):Rule Phase Digit:=
  if m.halted then ⟨m,1,1,none⟩ else
    let z:=if m.side then y else x
    if !m.beginning && mark z then ⟨mode (!m.side) true,1,1,none⟩ else
    match z with
    | none=>⟨stop,1,1,none⟩
    | some (first,a)=>⟨mode m.side false,if m.side then 1 else 2,if m.side then 2 else 1,some (some (first,bit m.side a))⟩
def trans:Schema Phase Port Port Digit 3 4:=⟨register,sourceSymbol,sourceSymbol,symbol.put,none,rule_⟩
def printer:=haltMachine trans Phase.halted
def getSide (s:Bool) (f g:ℤ→Port):ℤ→Port:=if s then g else f
def frame (s first:Bool) (p q:ℤ) (o:List Digit):State Phase Digit:=
  ⟨mode s first,if s then q else p,if s then p else q,o⟩
def block : Bool→List Pair→List Port
  | _,[]=>[]
  | first,a::xs=>some (first,a)::block false xs
def stream (side:Bool):Bool→List Pair→List Digit
  | _,[]=>[]
  | first,a::xs=>some (first,bit side a)::stream side false xs

theorem block_length (s:Bool) (xs:List Pair):(block s xs).length=xs.length:=by
  induction xs generalizing s with
  | nil=>rfl
  | cons a xs ih=>simp only [block,List.length_cons,ih]

theorem pass (xs:List Pair) (s first:Bool) (p q:ℤ) (old:List Digit) (f g:ℤ→Port)
    (firstOK:xs=[]→first=false) (hits:∀i:Fin xs.length,getSide s f g (p+i.val)=(block first xs)[i.val]'(by rw [block_length];exact i.isLt)):
    Runs trans f g (frame s first p q old) xs.length (frame s false (p+xs.length) q (old++stream s first xs)):=by
  induction xs generalizing first p old with
  | nil=>rw [firstOK rfl];simp [Runs,run,stream]
  | cons a xs ih=>
    have here:getSide s f g p=some (first,a):=by simpa [block] using hits ⟨0,by simp⟩
    have left:Runs trans f g (frame s first p q old) 1 (frame s false (p+1) q (old++[some (first,bit s a)])):=by
      have one:=single trans f g (frame s first p q old)
      cases s <;> cases first <;> simp [getSide] at here <;>
        simpa [next,frame,trans,rule_,mode,mark,displacement,here] using one
    have rest:=ih false (p+1) (old++[some (first,bit s a)]) (fun _=>rfl)
      (fun i=>by simpa [block,add_assoc,add_comm (1:ℤ) (i.val:ℤ)] using hits ⟨i.val+1,by simp⟩)
    have both:=left.chain trans rest
    simpa [stream,List.append_assoc,add_assoc,add_comm (1:ℕ) xs.length,add_comm (1:ℤ) (xs.length:ℤ)] using both

theorem turn_ (s:Bool) (p q:ℤ) (old:List Digit) (f g:ℤ→Port) (boundary:mark (getSide s f g p)=true):
    Runs trans f g (frame s false p q old) 1 (frame (!s) true q p old):=by
  have step_:=single trans f g (frame s false p q old)
  cases s <;> simp [getSide] at boundary <;> simpa [next,frame,mode,trans,rule_,displacement,boundary] using step_

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave.pass
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Interleave.turn_


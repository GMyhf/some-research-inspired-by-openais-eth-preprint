import Paper7.FinitePrecisionBitStream

/-! Sequential tape implementation of padding, copying and adding binary
addresses. Each ripple column reads two source bits, computes the sum
and carry by five two-input Boolean gates, and writes one bit. -/

namespace Paper7.BitStream

def digit (b:Bool) : ℕ := if b then 1 else 0

def headBit : Tape→Bool | []=>false | b::_=>b
def tailBits : Tape→Tape | []=>[] | _::t=>t

def copyLow : ℕ→Tape→Tape→Tape
  | 0,_,tail=>tail
  | w+1,s,tail=>headBit s::copyLow w (tailBits s) tail

theorem copy_low (w x:ℕ) (tail:Tape) : copyLow w (low w x []) tail=low w x tail := by
  induction w generalizing x with
  | zero=>rfl
  | succ w ih=>simp [copyLow,low,headBit,tailBits,ih]

def column (a b c:Bool) : Bool×Bool :=
  let d:=xor a b
  (xor d c,(a && b) || (d && c))

theorem column_value (a b c:Bool) :
    digit (column a b c).1+2*digit (column a b c).2=digit a+digit b+digit c := by
  cases a <;> cases b <;> cases c <;> decide

theorem digit_zero_one (a:Bool) : digit a≤1 := by cases a <;> decide

theorem digit_bit (x:ℕ) : digit (decide (x%2=1))=x%2 := by
  by_cases h:x%2=1 <;> simp [digit,h]; omega

theorem bit_decide (a:Bool) : decide (digit a=1)=a := by cases a <;> rfl

/-- Five Boolean gates plus streaming heads at every actual binary column. -/
def ripple : ℕ→Tape→Tape→Bool→Tape→Tape
  | 0,_,_,_,tail=>tail
  | w+1,x,y,c,tail=>
    let p:=column (headBit x) (headBit y) c
    p.1::ripple w (tailBits x) (tailBits y) p.2 tail

theorem ripple_low (w x y:ℕ) (c:Bool) (tail:Tape) :
    ripple w (low w x []) (low w y []) c tail=low w (x+y+digit c) tail := by
  induction w generalizing x y c with
  | zero=>rfl
  | succ w ih=>
    let a:=decide (x%2=1)
    let b:=decide (y%2=1)
    let p:=column a b c
    have h : digit p.1+2*digit p.2=x%2+y%2+digit c := by
      simpa only [p,a,b,digit_bit] using column_value a b c
    have hp:=digit_zero_one p.1
    have head:decide ((x+y+digit c)%2=1)=p.1 := by
      have he:(x+y+digit c)%2=digit p.1:=by omega
      rw [he,bit_decide]
    have high:(x+y+digit c)/2=x/2+y/2+digit p.2 := by omega
    change p.1::ripple w (low w (x/2) []) (low w (y/2) []) p.2 tail=
      decide ((x+y+digit c)%2=1)::low w ((x+y+digit c)/2) tail
    rw [head,high,ih]

/-- Instrumented execution exposes real transitions, including padding
a missing digit by zero when a public bound exceeds its stored width. -/
structure AddressRun where
  tape : Tape
  reads : ℕ
  writes : ℕ
  gates : ℕ

def runRipple : ℕ→Tape→Tape→Bool→Tape→AddressRun
  | 0,_,_,_,tail=>⟨tail,0,0,0⟩
  | w+1,x,y,c,tail=>
    let p:=column (headBit x) (headBit y) c
    let t:=runRipple w (tailBits x) (tailBits y) p.2 tail
    ⟨p.1::t.tape,t.reads+2,t.writes+1,t.gates+5⟩

theorem ripple_trace (w:ℕ) (x y:Tape) (c:Bool) (tail:Tape) :
    runRipple w x y c tail=⟨ripple w x y c tail,2*w,w,5*w⟩ := by
  induction w generalizing x y c with
  | zero=>rfl
  | succ w ih=>simp [runRipple,ripple,ih,Nat.mul_succ]

theorem indexed_add (w x y:ℕ) (c:Bool) (tail:Tape) :
    runRipple w (low w x []) (low w y []) c tail=
      ⟨low w (x+y+digit c) tail,2*w,w,5*w⟩ := by rw [ripple_trace,ripple_low]

#print axioms indexed_add

end Paper7.BitStream

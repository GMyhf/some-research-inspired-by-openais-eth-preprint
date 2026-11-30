import Paper7.QuantumSamplerPeak

/-! The executable controller requests only the zero extension of the
current prefix. The one branch forms its next numerator by an actual
subtraction; the controller never reads a second marginal at a node. -/
namespace Paper7.QuantumSampler
open QuantumDyadic QuantumSurd
def lookup:{n:ℕ}→Tree n→List Bool→Pair
  | _,F,[]=>total F
  | _,.leaf _,_::_=>⟨0,0⟩
  | _,.split A _,false::s=>lookup A s
  | _,.split _ B,true::s=>lookup B s
def reader (query:List Bool→Pair):(n:ℕ)→List Bool→Pair→Tapes n→ℕ×Option (Bits n)
  | 0,_,_,_ =>(0,some ())
  | n+1,pre,p,(w,ws)=>
    let a:=query (pre++[false])
    match walk p a 0 0 w with
    | .zero=>let k:=reader query n (pre++[false]) a ws;(k.1+1,k.2.map (fun y=>(false,y)))
    | .one=>let k:=reader query n (pre++[true]) (sub p a) ws;(k.1+1,k.2.map (fun y=>(true,y)))
    | .more=>(1,none)
theorem cap (query:List Bool→Pair) (n:ℕ) (pre:List Bool) (p:Pair) (ws:Tapes n):(reader query n pre p ws).1≤n:=by
  induction n generalizing pre p with
  | zero=>exact le_rfl
  | succ n ih=>
    rcases ws with ⟨w,ws⟩;simp only [reader];split
    · exact Nat.succ_le_succ (ih _ _ ws)
    · exact Nat.succ_le_succ (ih _ _ ws)
    · omega
theorem sub_add (x y:Pair):sub (add x y) x=y:=by cases x;cases y;simp [add,sub]
theorem observed (F:Tree n) (query:List Bool→Pair) (pre:List Bool) (p:Pair) (init:p=total F)
    (given:∀s,query (pre++s)=lookup F s) (ws:Tapes n):(reader query n pre p ws).2=sample F ws:=by
  subst p;induction F generalizing pre with
  | leaf=>rfl
  | split A B ih jh=>
    rcases ws with ⟨w,ws⟩
    have ask_:query (pre++[false])=total A:=by simpa [lookup] using given [false]
    have left_ (s:List Bool):query ((pre++[false])++s)=lookup A s:=by simpa only [List.append_assoc,List.cons_append,List.nil_append] using given (false::s)
    have right_ (s:List Bool):query ((pre++[true])++s)=lookup B s:=by simpa only [List.append_assoc,List.cons_append,List.nil_append] using given (true::s)
    simp only [reader,ask_,total,sample];cases h:walk (add (total A) (total B)) (total A) 0 0 w
    · simp only [ih _ left_]
    · simp only [sub_add,jh _ right_]
    · rfl
theorem run_ (F:Tree n) (ws:Tapes n):(reader (lookup F) n [] (total F) ws).2=sample F ws:=
  observed F _ [] _ rfl (fun _=>rfl) _
#print axioms run_
#print axioms cap
end Paper7.QuantumSampler

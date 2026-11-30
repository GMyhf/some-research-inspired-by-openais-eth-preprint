import Std
namespace Paper7.DiagonalFrontend.QueryFrame

/-- Exact Boolean ABI: tag the length of the canonical bare query, then
write every query bit, then every generated header bit. -/
def frame (q h : List Bool) : List Bool :=
  List.replicate q.length true ++ (false :: (q ++ h))

def widthPrefix : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => (widthPrefix xs).map (fun (n,s)=>(n+1,s))

def split (x : List Bool) : Option (List Bool × List Bool) := do
  let (n,t) ← widthPrefix x
  if n≤t.length then some (t.take n,t.drop n) else none

theorem prefix_read (n : Nat) (t : List Bool) :
    widthPrefix (List.replicate n true ++ (false::t)) = some (n,t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,widthPrefix,ih,Option.map_some]

theorem exact (q h : List Bool) : split (frame q h) = some (q,h) := by
  simp only [split,frame,prefix_read]
  simp

theorem length (q h : List Bool) : (frame q h).length=2*q.length+1+h.length := by
  simp [frame]; omega

theorem injected {q h q' h' : List Bool} (e : frame q h=frame q' h') :
    q=q' ∧ h=h' := by
  have p := congrArg split e
  simpa only [exact,Option.some.injEq,Prod.mk.injEq] using p

example : split (frame [false,true,false] [true,false,false]) =
    some ([false,true,false],[true,false,false]) := by decide

#print axioms exact
#print axioms length
#print axioms injected
end Paper7.DiagonalFrontend.QueryFrame

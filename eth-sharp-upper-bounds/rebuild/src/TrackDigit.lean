import TrackWord
import Paper7.NativeDfsPolynomialFiles

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeBinary
open NativeDfsControl.Files

theorem operation {α : Type} {src : α → W} {p : α → Nat}
    {x y : (a : α) → Coeff (p a)} (times : Bool)
    (px : Prints src (fun a=>tally (p a)))
    (xx : Prints src (fun a=>encode (p a) (x a)))
    (yy : Prints src (fun a=>encode (p a) (y a))) :
    Prints src (fun a=>encode (p a) (if times then x a * y a else x a+y a)) :=
  (px.both (xx.append yy)).then_ ((prints_word_op times).reindex
    (fun a : α => Job.mk (p a) (x a) (y a)))

structure Digit where
  p : Nat
  a : Coeff p
  b : Coeff p
  y : Coeff p
  pow : Coeff p

def Digit.file (j : Digit) : W :=
  pair (tally j.p) (pair (encode j.p j.a) (pair (encode j.p j.b)
    (pair (encode j.p j.y) (encode j.p j.pow))))

/-- The exact affine digit evaluation times its current basis power.
The four operands are binary p-bit words, not unary integer data. -/
theorem prints_digit :
    Prints Digit.file (fun j=>encode j.p ((j.a+j.y*j.b)*j.pow)) := by
  let q := copy Digit.file
  let pp := q.first
  let a := q.second.first
  let b := q.second.second.first
  let y := q.second.second.second.first
  let z := q.second.second.second.second
  have yb := operation true pp y b
  have s := operation false pp a yb
  exact operation true pp s z

#print axioms operation
#print axioms prints_digit
end SharpETH.Compact.ActualTrack

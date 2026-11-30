import Paper7.AlgebraPermissionExposedSubdivisionBytes
import Paper7.AlgebraPermissionExposedSourceLocation

/-! The public grid indices determine every individual transfer
clause in its actual ordered path, including zero-length runs. -/
namespace Paper7.PermissionExposedPathLetters
open PermissionClausePath WordSimulation.MultiTape CounterCode.Stmt.Emitter

def length (x y z:ℕ):=2*x+2*y+2*z
def kind (x y j:ℕ):Fin 3:=if j<2*x then 0 else if j<2*x+2*y then 1 else 2
theorem word_length (x y z:ℕ):(letters x y z).length=length x y z:=by simp [letters,length,Nat.add_assoc]
theorem at_index (x y z:ℕ) (i:Fin (letters x y z).length):(letters x y z)[i]=kind x y i.val:=by
  let A:=List.replicate (2*x) (0:Fin 3);let B:=List.replicate (2*y) (1:Fin 3);let C:=List.replicate (2*z) (2:Fin 3)
  have la:A.length=2*x:=List.length_replicate;have lb:B.length=2*y:=List.length_replicate
  have cut:(A++B).length=2*x+2*y:=by rw [List.length_append,la,lb]
  change ((A++B)++C)[i.val]'_=_
  by_cases first:i.val<2*x
  · rw [List.getElem_append_left (by omega:i.val<(A++B).length),List.getElem_append_left (by omega:i.val<A.length)]
    simp only [kind,if_pos first,A,List.getElem_replicate]
  · by_cases second:i.val<2*x+2*y
    · rw [List.getElem_append_left (by omega:i.val<(A++B).length),List.getElem_append_right (by omega:A.length ≤ i.val)]
      simp only [kind,if_neg first,if_pos second,B,List.getElem_replicate]
    · rw [List.getElem_append_right (by omega:(A++B).length ≤ i.val)]
      simp only [kind,if_neg first,if_neg second,C,List.getElem_replicate]

def twice (x:Term d):=(Term.constant 2).times x
def lengthT (x y z:Term d):=((twice x).plus (twice y)).plus (twice z)
def cases_ (x y j:Term d) (F:Fin 3→Family d):Family d:=
  let width:=twice x;let stop:=width.plus (twice y);let up:=j.plus (.constant 1)
  .branch (up.minus width) (.constant 0) (F 0) (.branch (up.minus stop) (.constant 0) (F 1) (F 2))
theorem len_eval (x y z:Term d) (v:Fin d→ℕ):(lengthT x y z).eval v=length (x.eval v) (y.eval v) (z.eval v):=by
  simp only [lengthT,twice,Term.plus,Term.times_value,Term.eval,Bin.eval,length]
theorem printed (x y j:Term d) (F:Fin 3→Family d) (v:Fin d→ℕ):
    (cases_ x y j F).rows v=(F (kind (x.eval v) (y.eval v) (j.eval v))).rows v:=by
  simp only [cases_,Family.rows,twice,Term.minus,Term.plus,Term.times_value,Term.eval,Bin.eval,kind]
  by_cases a:j.eval v<2*x.eval v
  · rw [if_pos a,if_pos (by omega)]
  · rw [if_neg a,if_neg (by omega: j.eval v+1-2*x.eval v≠0)]
    by_cases b:j.eval v<2*x.eval v+2*y.eval v
    · rw [if_pos b,if_pos (by omega)]
    · rw [if_neg b,if_neg (by omega)]

#print axioms at_index
#print axioms printed
end Paper7.PermissionExposedPathLetters

import Paper7.WordMultiTapeMachine

/-! A real transition can change only the cell under its actual head.
Cells outside the elapsed head-distance interval keep their input. -/
namespace Paper7.WordSimulation.MultiTape

theorem unreached (M : Machine q k B) (C : Config q k B) (t : ℕ) (i : Fin k) (z : ℤ) (h : Fin B)
    (far : z<C.head i-(t:ℤ) ∨ C.head i+(t:ℤ)<z):
    (run M C t).tape i z h=C.tape i z h:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have range_:=reach M C t i
    have ne:z≠(run M C t).head i:=by omega
    change (if z=(run M C t).head i then _ else (run M C t).tape i z h)=_
    rw [if_neg ne]
    apply ih
    omega

#print axioms unreached
end Paper7.WordSimulation.MultiTape

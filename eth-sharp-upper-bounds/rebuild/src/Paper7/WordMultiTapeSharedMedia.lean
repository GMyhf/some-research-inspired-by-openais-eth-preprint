import Paper7.WordMultiTapeSharedPorts

/-! Restrict the output of a placed sender to the receiving machine.
Exactly the specified public tape/track intersections carry sender data.
Every remaining receiver cell keeps its real previous contents. -/
namespace Paper7.WordSimulation.MultiTape.Placement.Shared

def deposit (p : Layout a s) (q : Layout a e) (r : Layout c B) (u : Layout c A)
    (back : Config v (e+s) (A+B)) (C : Config v s B):=fill (sender p q) (sender r u) back C

def view (p : Layout a s) (q : Layout a e) (r : Layout c B) (u : Layout c A)
    (ctl : Fin w→Bool) (back : Config v (e+s) (A+B)) (C : Config v s B):=
  restrict (receiver e s) (receiver A B) (Sequential.transfer ctl (deposit p q r u back C))

theorem head (p : Layout a s) (q : Layout a e) (r : Layout c B) (u : Layout c A)
    (ctl : Fin w→Bool) (back : Config v (e+s) (A+B)) (C : Config v s B) (i : Fin e) :
    (view p q r u ctl back C).head i=(q.lookup i).elim (back.head ((receiver e s).slot i)) (fun k=>C.head (p.slot k)):=by
  change ((sender p q).lookup ((receiver e s).slot i)).elim _ C.head=_
  rw [overlap];cases q.lookup i <;> rfl

theorem cell (p : Layout a s) (q : Layout a e) (r : Layout c B) (u : Layout c A)
    (ctl : Fin w→Bool) (back : Config v (e+s) (A+B)) (C : Config v s B) (i : Fin e) (z : ℤ) (j : Fin A) :
    (view p q r u ctl back C).tape i z j=(match q.lookup i,u.lookup j with
    | some k,some l=>C.tape (p.slot k) z (r.slot l)
    | _,_=>back.tape ((receiver e s).slot i) z ((receiver A B).slot j)):=by
  change (match (sender p q).lookup ((receiver e s).slot i),(sender r u).lookup ((receiver A B).slot j) with
    | some k,some l=>C.tape k z l | _,_=>_) = _
  rw [overlap,overlap];cases q.lookup i <;> cases u.lookup j <;> rfl

end Paper7.WordSimulation.MultiTape.Placement.Shared
#print axioms Paper7.WordSimulation.MultiTape.Placement.Shared.cell

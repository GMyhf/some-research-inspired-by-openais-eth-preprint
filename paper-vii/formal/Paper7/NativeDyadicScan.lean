import Paper7.NativeDyadicNormalForm
import Paper7.NativeBoundedSelection

/-! A fixed nested counter template finds the unique dyadic divisor,
odd quotient and complementary slope of an original grid difference.
Its branch tests use only actual public numerical counters. -/
namespace Paper7.NativeDyadic
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter

def gTerm (k:ℕ):Term (k+3):=(.var (Fin.last k):Term (k+1)).up.up
def uTerm (k:ℕ):Term (k+3):=(.var (Fin.last (k+1)):Term (k+2)).up
def sTerm (k:ℕ):Term (k+3):=.var (Fin.last (k+2))
def oddTerm (k:ℕ):Term (k+3):=((Term.constant 2).times (uTerm k)).plus (.constant 1)
def scan (L a:Term k) (body:Family (k+3)):Family k:=
  .each (L.plus (.constant 1))
    (.each (L.up.plus (.constant 1))
      (.each (L.up.up.plus (.constant 1))
        (.branch ((gTerm k).times (oddTerm k)) a.up.up.up
          (.branch ((gTerm k).times (sTerm k)) L.up.up.up body .empty) .empty)))

theorem selected (L a:Term k) (body:Family (k+3)) (v:Fin k→ℕ)
    {m g u s:ℕ} (power:L.eval v=2^m)
    (hg:g≤L.eval v) (hu:u≤L.eval v) (hs:s≤L.eval v)
    (gap_:g*(2*u+1)=a.eval v) (period:g*s=L.eval v):
    (scan L a body).rows v=body.rows (extend (extend (extend v g) u) s):=by
  have unique (i j r:ℕ) (hit:i*(2*j+1)=a.eval v ∧ i*r=L.eval v):
      i=g ∧ j=u ∧ r=s:=
    certificate_unique gap_ (period.trans power) hit.1 (hit.2.trans power)
  have result_:=NativeBoundedSelection.triple
    (fun i j r=>i*(2*j+1)=a.eval v ∧ i*r=L.eval v)
    (fun i j r=>body.rows (extend (extend (extend v i) j) r))
    (by omega : g<L.eval v+1) (by omega : u<L.eval v+1) (by omega : s<L.eval v+1)
    ⟨gap_,period⟩ unique
  simpa only [scan,Family.rows,gTerm,uTerm,sTerm,oddTerm,Term.plus,Term.times_value,Term.eval,Bin.eval,
    Term.lifted,extend,Fin.lastCases_last,ite_and] using result_

#print axioms selected
end Paper7.NativeDyadic

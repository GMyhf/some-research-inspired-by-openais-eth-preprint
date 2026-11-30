import Paper7.CircuitOracleWitnessRawRows
import Paper7.CircuitOracleWitnessRowPlan
import Paper7.CircuitOracleWitnessDimensions

namespace Paper7.CircuitLanguages.Relativized.WitnessPlan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Gates Counter.MarkScan CompactWords CompactMemory
open WitnessSearch WitnessFields

structure Params (d : ℕ) where
  N : Term d
  b : Term d
  w : Term d
  g : Term d
  s : Term d

structure Known (P : Params d) (c : Circuit w) (v : Fin d→ℕ) (m : ℤ→Bool):Prop where
  mem_:InputState c (P.N.eval v) m
  n_:P.N.eval v=3*(File.write c).length+w+1
  b_:P.b.eval v=oldWidth c
  w_:P.w.eval v=w
  g_:P.g.eval v=c.gates
  s_:P.s.eval v=(File.write c).length

def wide (P : Params d):=P.b.plus (.constant 1)
def gates_ (P : Params d):=(P.w.plus (P.g.times (.constant 2))).plus (.constant 2)
def countField (P : Params d) (a : Term d):=number P.N (wide P) a
def heading (P : Params d):=append (append (fill (wide P) true) (lit [false])) (append (countField P P.w) (countField P (gates_ P)))
def switch (P : Params d) (i : Term d):=append (append (lit [false,true,false,false,false,true,true]) (countField P P.w)) (countField P i)
def copyField (P : Params d) (address_ : Field d):=append (append (lit [false,false,true,false,true,false,false]) address_) (countField P (.constant 0))
def savedRoot (P : Params d):=append (lit [false]) (data (P.s.minus P.b) P.b)

theorem numeral (P : Params d) (c : Circuit w) (v : Fin d→ℕ) (m : ℤ→Bool) (state:Known P c v m)
    (q : Term d) (t : ℕ) (val_:q.eval v=t) (bound:t≤w+2*c.gates+2):
    Fits (countField P q) v m (CircuitEncoding.Code.field (oldWidth c+1) t):=by
  let C:=restricted c (fun _=>none)
  have cap:=CircuitEncoding.Code.room w C.gates
  have G:C.gates=w+2*c.gates+2:=gates c _
  have B:CircuitEncoding.Code.width w C.gates=oldWidth c+1:=field_width c _
  rw [B,G] at cap
  have gw:=File.count_fit c
  have small:=state.mem_.bounds.1
  have wv:(wide P).eval v=oldWidth c+1:=by simp only [wide,Term.plus,Term.eval,Bin.eval,state.b_]
  have budget:=state.n_
  have ok:(q.eval v)≤bits (P.N.eval v)+1:=by rw [val_];unfold bits;omega
  have order:(wide P).eval v≤bits (P.N.eval v)+1:=by rw [wv];change oldWidth c≤P.N.eval v at small;unfold bits;omega
  have value_:q.eval v<2^((wide P).eval v):=by rw [val_,wv];omega
  simpa only [wv,val_] using computed state.mem_.memory_ (wide P) q ok order value_

theorem headed (P : Params d) (c : Circuit w) (v : Fin d→ℕ) (m : ℤ→Bool) (s:Known P c v m):
    Fits (heading P) v m (Counter.MarkScan.header (oldWidth c+1) w (w+2*c.gates+2)):=by
  have wt:(wide P).eval v=oldWidth c+1:=by simp only [wide,Term.plus,Term.eval,Bin.eval,s.b_]
  have gt:(gates_ P).eval v=w+2*c.gates+2:=by simp only [gates_,Term.plus,Term.eval,Bin.eval,Term.times_value,s.g_,s.w_];omega
  have un:=filled (wide P) true v m
  rw [wt] at un
  exact appended (appended un (literal [false] v m)) (appended (numeral P c v m s P.w w s.w_ (by omega)) (numeral P c v m s _ _ gt le_rfl))

theorem switched (P : Params d) (c : Circuit w) (v : Fin d→ℕ) (m : ℤ→Bool) (h:Known P c v m) (i : Term d) (t : ℕ)
    (eq:i.eval v=t) (less:t<w):Fits (switch P i) v m (testBytes (oldWidth c+1) w t none):=by
  exact appended (appended (literal _ v m) (numeral P c v m h P.w _ h.w_ (by omega))) (numeral P c v m h i _ eq (by omega))

theorem copied_field (P : Params d) (c : Circuit w) (v : Fin d→ℕ) (m : ℤ→Bool) (h:Known P c v m) (src : Field d) (q : ℕ)
    (bytes_:Fits src v m (CircuitEncoding.Code.field (oldWidth c+1) q)):
    Fits (copyField P src) v m (copyBytes (oldWidth c+1) q):=by
  exact appended (appended (literal _ v m) bytes_) (numeral P c v m h (.constant 0) 0 rfl (by omega))

theorem root (P : Params d) (c : Circuit w) (v : Fin d→ℕ) (m : ℤ→Bool) (h:Known P c v m):
    Fits (savedRoot P) v m (CircuitEncoding.Code.field (oldWidth c+1) (CircuitEncoding.Code.address c.output)):=by
  have lengths:=sizes c
  have len:(entries c).length=(File.write c).length:=by rw [←original_bytes c,List.length_map]
  have room:(P.s.minus P.b).eval v+P.b.eval v≤(entries c).length:=by
    simp only [Term.minus,Term.eval,Bin.eval,h.s_,h.b_,len];omega
  have source:=bytes c P.N (P.s.minus P.b) P.b v m h.mem_ room
  rw [show (P.s.minus P.b).eval v=(File.write c).length-oldWidth c from by simp only [Term.minus,Term.eval,Bin.eval,h.s_,h.b_],h.b_,tail c] at source
  have lim:=CircuitEncoding.Code.room w c.gates
  have a:=CircuitEncoding.Code.address_lt c.output
  rw [leading_zero _ _ (by change _<2^(CircuitEncoding.Code.width w c.gates);omega)]
  exact appended (literal [false] v m) source

end Paper7.CircuitLanguages.Relativized.WitnessPlan
#print axioms Paper7.CircuitLanguages.Relativized.WitnessPlan.root


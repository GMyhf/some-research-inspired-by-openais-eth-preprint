import Paper7.NativeMersenneRegisterExecution
import Paper7.NativeMersenneConcrete

/-! A fixed program evaluates the geometric row sums and the actual
opposite pins, then multiplies the selected packets. Loop bounds are
read from its public dimensions. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativePackets NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators

def last (k:ℕ):Term (k+1):=.var (Fin.last k)
def twice (x:Term k):Term k:=(Term.constant 2).times x
def evenAt (K i:Term k):Term k:=K.minus (twice i)
def oddAt (K i:Term k):Term k:=(K.plus (.constant 1)).minus (twice i)
def rowModes (excluded count:Term k):Script k:=
  .each count (.seq (.mode excluded.up (last k) 3) (.arith .add (some 2) (some 3) 2))
def evenStep (K i modes:Term k):Script k:=
  .seq (.arith .sub none none 2) (.seq (rowModes (evenAt K i) modes) (.arith .mul (some 1) (some 2) 1))
def oddStep (K i:Term k):Script k:=
  .seq (.probe (oddAt K i) 3) (.seq
    (.branch i (.constant 0) (.arith .mul none (some 3) 3) (.arith .sub none (some 3) 3))
    (.arith .mul (some 1) (some 3) 1))
def factors (K chosenRows H:Term k):Script k:=
  .seq (.arith .mul none none 1) (.seq
    (.each chosenRows (evenStep K.up (last k) (twice chosenRows.up)))
    (.each H (oddStep K.up (last k))))
def aggregate (K chosenRows H P:Term k):Script k:=
  .seq (factors K chosenRows H) (.seq (.arith .mul none none 0)
    (.each P (.arith .mul (some 0) (some 1) 0)))

theorem last_value (v:Fin k→ℕ) (i:ℕ):(last k).eval (extend v i)=i:=by simp only [last,Term.eval,extend,Fin.lastCases_last]
theorem even_value (K i:Term k) (v:Fin k→ℕ):(evenAt K i).eval v=K.eval v-2*i.eval v:=by
  simp only [evenAt,twice,Term.minus,Term.eval,Bin.eval,Term.times_value]
theorem odd_value (K i:Term k) (v:Fin k→ℕ):(oddAt K i).eval v=K.eval v+1-2*i.eval v:=by
  simp only [oddAt,twice,Term.minus,Term.plus,Term.eval,Bin.eval,Term.times_value]

theorem runPrefix {A:Type*} (N:ℕ) (step:A→ℕ→A) (r:A) (I:ℕ→A→Prop) (init:I 0 r)
    (next:∀j<N,∀s,I j s→I (j+1) (step s j)):
    I N ((List.range N).foldl step r):=by
  have run (j:ℕ) (hj:j≤N):I j ((List.range j).foldl step r):=by
    induction j with
    | zero=>exact init
    | succ j ih=>
      rw [List.range_succ,List.foldl_append]
      exact next j (by omega) _ (ih (by omega))
  exact run N le_rfl

theorem modes_eval {A:Type} [CommRing A] (C T:Word p) (o count:Term k) (v:Fin k→ℕ) (r:Reg→A):
    let out:=(rowModes o count).eval C T v r
    out 1=r 1 ∧ out 2=r 2+∑j∈Finset.range (count.eval v),mode C T ((o.eval v:ℕ):Word p) 2 j (1:A):=by
  dsimp only [rowModes,Script.eval]
  apply runPrefix (count.eval v) _ r (fun j (st:Reg→A)=>st 1=r 1 ∧ st 2=r 2+∑b∈Finset.range j,mode C T ((o.eval v:ℕ):Word p) 2 b (1:A))
  · simp
  · intro j _ st h
    simp only [Finset.sum_range_succ,Term.lifted,last_value,fetch,value,Function.update_self]
    simp [Function.update, h.1,h.2,add_assoc]

theorem even_eval {A:Type} [CommRing A] (C T:Word p) (K i counts:Term k) (v:Fin k→ℕ) (r:Reg→A):
    (evenStep K i counts |>.eval C T v r) 1=
      r 1*(∑b∈Finset.range (counts.eval v),mode C T ((K.eval v-2*i.eval v:ℕ):Word p) 2 b (1:A)):=by
  let start:=Function.update r (2:Reg) ((1:A)-1)
  have h:=modes_eval C T (evenAt K i) counts v start
  simp only [evenStep,Script.eval,fetch,value,Function.update_self]
  change ((rowModes (evenAt K i) counts).eval C T v start 1)*((rowModes (evenAt K i) counts).eval C T v start 2)=_
  rw [h.1,h.2,even_value];simp [start]

theorem odd_eval {A:Type} [CommRing A] (C T:Word p) (K i:Term k) (v:Fin k→ℕ) (r:Reg→A):
    (oddStep K i |>.eval C T v r) 1=r 1*
      (if i.eval v=0 then probe A C T ((K.eval v+1-2*i.eval v:ℕ):Word p) 1
       else 1-probe A C T ((K.eval v+1-2*i.eval v:ℕ):Word p) 1):=by
  by_cases z:i.eval v=0 <;> simp [oddStep,Script.eval,fetch,value,Function.update,odd_value,Term.eval,z]

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.even_eval
#print axioms Paper7.NativeMersenne.Machine.odd_eval

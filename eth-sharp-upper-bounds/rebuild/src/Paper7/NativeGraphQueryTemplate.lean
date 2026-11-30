import Paper7.NativeGraphQueryChooser

/-! Fixed canonical field order for a complete packet query. The ring
file and the mode file remain in the original unshifted input. The
embedded graph chunk is generated in its disjoint computed window. -/
namespace Paper7.NativeGraphQuery
open NativeGraphEmbed NativeGraphLabels NativeGraphProgram NativeGraphMeasure NativeGraphTrial NativeGraphWriter NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphFrame NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat PermissionBareRecordRelation

def f21 (i:Fin 14):Term 21:=(q0 i).up.up
def thirteen (f:Fin 14→Term k) (P:Term k):Fin 13→Term k:=![f 4,f 5,f 6,f 3,P,f 0,f 7,f 8,f 9,f 10,f 11,f 12,f 13]
def counts (v:Fin 14→ℕ) (P:ℕ):Fin 13→ℕ:=sourceDims (v 4) (v 5) (v 6) (v 3) P (v 0) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)
def wordsLen:Term 21:=payload f21
def modesLen:Term 21:=(((index.up.times ((Term.constant 2).times (Term.var (k:=19) 18).up.up)).times (f21 8)).times (Term.var (k:=19) 16).up.up)
def embedded:Plan 21:=place chunk (Family.Window.raise (Family.Window.raise args7)) base.up.up localU.up.up
def content:Plan 21:=
  .seq (interval rawLen.up.up wordsLen) (.seq embedded (interval (rawLen.up.up.plus wordsLen) modesLen))
def assembled:Plan 21:=frame (by decide:13≤252) (fun i=>unary (by decide:13≤252) i (thirteen f21 index.up i)) content
def script:Plan 19:=bindCount args7 base assembled

theorem dims13 (v:Fin 14→ℕ) (P:ℕ):
    let t:=extend (extend (observed v) P) P.size
    Family.Window.args (thirteen f21 index.up) t=counts v P:=by
  let t:=extend (extend (observed v) P) P.size
  have get (j:Fin 14):(f21 j).eval t=v j:=by
    unfold f21;rw [Term.lifted,Term.lifted];exact congrFun (oldFields v) j
  have pack:index.up.eval t=P:=by rw [Term.lifted,index_value]
  funext i;fin_cases i
  · exact get 4
  · exact get 5
  · exact get 6
  · exact get 3
  · exact pack
  · exact get 0
  · exact get 7
  · exact get 8
  · exact get 9
  · exact get 10
  · exact get 11
  · exact get 12
  · exact get 13

theorem all_counts (v:Fin 14→ℕ) (P:ℕ) (hp:P≤size_ v):∀j,counts v P j≤size_ v:=by
  intro j;fin_cases j
  · exact (every v 4).le
  · exact (every v 5).le
  · exact (every v 6).le
  · exact (every v 3).le
  · exact hp
  · exact (every v 0).le
  · exact (every v 7).le
  · exact (every v 8).le
  · exact (every v 9).le
  · exact (every v 10).le
  · exact (every v 11).le
  · exact (every v 12).le
  · exact (every v 13).le

theorem two_lengths (v:Fin 14→ℕ) (P:ℕ):
    let t:=extend (extend (observed v) P) P.size
    wordsLen.eval t=(v 5+1)*(v 6+1)*v 4 ∧ modesLen.eval t=P*(2*2^(v 7))*v 8*(v 4).size:=by
  let z:=observed v;let t:=extend (extend z P) P.size
  have get (j:Fin 14):(f21 j).eval t=v j:=by
    unfold f21;rw [Term.lifted,Term.lifted];exact congrFun (oldFields v) j
  have pack:index.up.eval t=P:=by rw [Term.lifted,index_value]
  have exp_:((Term.var (k:=19) 18).up.up).eval t=2^(v 7):=by rw [Term.lifted,Term.lifted];exact (extras v).2.2.2.2
  have width_:((Term.var (k:=19) 16).up.up).eval t=(v 4).size:=by rw [Term.lifted,Term.lifted];exact (extras v).2.2.1
  constructor
  · change (payload f21).eval t=_;rw [payload,Term.times_value,Term.times_value]
    change ((f21 5).eval t+1)*((f21 6).eval t+1)*(f21 4).eval t=_;rw [get,get,get]
  · change modesLen.eval t=_;rw [modesLen,Term.times_value,Term.times_value,Term.times_value,Term.times_value,pack,exp_,get,width_];rfl

end Paper7.NativeGraphQuery
#print axioms Paper7.NativeGraphQuery.two_lengths

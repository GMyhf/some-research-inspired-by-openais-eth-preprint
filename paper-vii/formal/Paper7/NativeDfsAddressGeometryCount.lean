import Paper7.NativeGraphQueryAssembly
import Paper7.NativeDfsMaskedWalk

/-! The packet count in the cursor file is taken from the terminal
memory of the original graph chooser, after every endpoint is read. -/
noncomputable section
namespace Paper7.NativeDfsSchedule.Point.Cursor
open NativeGraphQuery NativeGraphFrame NativeGraphTrial NativeGraphTable NativeGraphProgram NativeGraphMeasure NativeGraphLabels
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat NativeDfsBudget.Masked
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def fields5:Fin 5→Term 21:=![index.up,f21 8,(Term.var (k:=19) 18).up.up,(f21 4).minus (.constant 1),f21 0]
def lastFive:Plan 21:=frame (by decide:5≤252) (fun i=>unary (by decide) i (fields5 i)) skip_
def finish:Plan 19:=bindCount args7 base lastFive

theorem fields5_value (v:Fin 14→ℕ) (P:ℕ):
    Family.Window.args fields5 (extend (extend (observed v) P) P.size)=Runtime.input P (v 8) (2^v 7) (v 4-1) (v 0):=by
  let t:=extend (extend (observed v) P) P.size
  have prior (j:Fin 14):(f21 j).eval t=v j:=by unfold f21;rw [Term.lifted,Term.lifted];exact congrFun (oldFields v) j
  funext j;fin_cases j
  · exact (Term.lifted ..).trans (index_value ..)
  · exact prior 8
  · change ((Term.var (k:=19) 18).up.up).eval t=_;rw [Term.lifted,Term.lifted];exact (extras v).2.2.2.2
  · change (f21 4).eval t-1=v 4-1;rw [prior]
  · exact prior 0

theorem counted (v:Fin 14→ℕ) (x:Fin (v 0)→Fin (v 1)) (y:Fin (v 0)→Fin (v 2)) (Y X:Fin (v 0)→Bool)
    (axis:v 7<v 3) (words_:W (v 3)≤v 0+1) (density:packets (graphTag x y (v 3))≤3*v 0):
    let R:=rawEdges x y Y X;let P:=packets (graphTag x y (v 3));let z:=observed v
    let m:=rows 0 (memory (pre v R)) (compute.rows z)
    text_ (base.eval z) m (cap.eval z) finish z=
      Fields.bits (RawFamily.binarySource (by decide:5≤252) (Runtime.input P (v 8) (2^v 7) (v 4-1) (v 0)) []):=by
  let a:=v 3;let P:=packets (graphTag x y a);let h:=widths (v 0) (v 1) (v 2) a;let z:=observed v;let t:=extend (extend z P) P.size
  let R:=rawEdges x y Y X;let m:=rows 0 (memory (pre v R)) (compute.rows z);let s:=rows 0 (memory R) (whole.rows h)
  let N:=size_ v;let L:=u.eval h;let C:=end_.eval h;let H:=cap.eval z
  have eqN:base.eval z=N:=measured_size v
  have eqC:localCap.eval z=C:=(Family.Window.term_value ..).trans (congrArg (fun t=>end_.eval t) (names v))
  have eqH:H=base.eval z+C:=congrArg (base.eval z+·) eqC
  obtain ⟨fit_,space_,_⟩:=bounds_ v x y Y X axis words_ density
  have eqS:L=sum_ (v 0) (v 1) (v 2) a:=budget_ ..
  have small:P<L:=eqS ▸ fit_;have room:L≤N:=eqS ▸ space_
  have mapped:∀j:ℕ,j<C→m (base.eval z+j:ℕ)=s j:=by rw [eqN];exact (run_graph v R x y Y X (memory_view R)).2
  obtain ⟨ready,grid,_⟩:=prepared (a:=a) x y Y X
  have choose:=choose_count args7 base lastFive z m s C H N x y (names v) ready grid eqH mapped small room
  let vs:=Runtime.input P (v 8) (2^v 7) (v 4-1) (v 0)
  have sizes:Family.Window.args fields5 t=vs:=fields5_value v P
  have period:2^v 7≤N:=((extras v).2.2.2.2 ▸ (extra v words_ axis.le).1 18)
  have fit (j:Fin 5):vs j≤N:=by
    fin_cases j
    · exact small.le.trans room
    · exact (every v 8).le
    · exact period
    · exact (Nat.sub_le ..).trans (every v 4).le
    · exact (every v 0).le
  have out:=framed (by decide:5≤252) fields5 skip_ t m H N (fun j=>(congrFun sizes j).le.trans (fit j))
  rw [skipped] at out
  change text_ (base.eval z) m H finish z=_
  rw [eqN];apply choose.trans;apply out.trans
  exact congrArg (fun p=>Fields.bits (RawFamily.binarySource (by decide:5≤252) p [])) sizes

theorem measure:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀(v:Fin 14→ℕ) (x:Fin (v 0)→Fin (v 1)) (y:Fin (v 0)→Fin (v 2)) (Y X:Fin (v 0)→Bool),v 7<v 3→
    W (v 3)≤v 0+1→packets (graphTag x y (v 3))≤3*v 0→
    f (RawFamily.binarySource (by decide:14≤252) v (rawEdges x y Y X))=
      RawFamily.binarySource (by decide:5≤252) (Runtime.input (packets (graphTag x y (v 3))) (v 8) (2^v 7) (v 4-1) (v 0)) []:=by
  obtain ⟨D,o,f,A,b,pf,meas⟩:=measure_file
  obtain ⟨M,q,g,C,d,pg,render⟩:=physical (by decide:19≤252) compute finish base cap
  obtain ⟨Z,z,price⟩:=composed pf pg
  refine ⟨call D o M,Preparation.slot o q,g∘f,Z,z,price,?_⟩
  intro v x y Y X axis words_ density
  let R:=rawEdges x y Y X
  have pos:0<base.eval (observed v):=by rw [show base.eval (observed v)=size_ v from measured_size v];exact (Nat.zero_le _).trans_lt (every v 0)
  simp only [Function.comp_apply];rw [meas v R words_ axis.le]
  have result:=(render (observed v) (pre v R) pos).trans (counted v x y Y X axis words_ density)
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word result).trans (Fields.word_bits _))
end Paper7.NativeDfsSchedule.Point.Cursor
#print axioms Paper7.NativeDfsSchedule.Point.Cursor.measure

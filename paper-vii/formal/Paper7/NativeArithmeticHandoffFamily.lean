import Paper7.NativeArithmeticHandoffPipeline

/-! A source-independent entry for any fixed three-parameter family.
A caller supplies three actual marked heads, an ordinary input word,
and a finite public prefix on the matrix tape. The interpreter receives
the two consecutive bit files after a real parameter conversion. -/
namespace Paper7.NativeArithmeticFile.Handoff.Measured
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter

def empty (F : Family 3) : Config 5 (Layout.lanes sourceSize (targetSize F)) 9:=
  ⟨glyph .walk,fun _=>0,fun _ _ _=>false⟩
def housed (F : Family 3) (small : Config 5 5 9):=
  MultiTape.Placement.fill (adapterLayout F) all9 (empty F) small
def machine (F : Family 3):=Sequential.machine (adapter F) (solver F) (entry F)
def boot (F : Family 3) (v : Fin 3→ℕ) (fs xs : List Bool):=Sequential.leftState (entry F) (housed F (ready v fs xs 0))

theorem visible (F : Family 3) (v : Fin 3→ℕ) (fs xs : List Bool) :
    MultiTape.Placement.restrict (targetLayout F) low8 (Sequential.transfer (entry F) (housed F (rewinding v fs xs 0)))=
      F.boot v (Streaming.sym false (fs++xs)):=by
  apply project_family F v fs xs
  · intro i;simp [housed,MultiTape.Placement.fill,(adapterLayout F).lookup_slot,rewinding,cfg]
  · intro i z h;simp [housed,MultiTape.Placement.fill,(adapterLayout F).lookup_slot,all9,MultiTape.Placement.Layout.refl,rewinding,cfg]
  · intro i;let k:=Layout.solverFresh sourceSize i
    have absent : (adapterLayout F).lookup k=none:=Layout.fresh_off sourceSize i
    change (housed F _).head k=0 ∧ ∀z h,(housed F _).tape k z h=false
    simp [housed,MultiTape.Placement.fill,absent,empty]

set_option maxRecDepth 4096 in
theorem execute (F : Family 3) (v : Fin 3→ℕ) (fs xs : List Bool) (len : v 0=xs.length) (u : ℕ)
    (stop : F.machine.table.get (code (read (MultiTape.run F.machine (F.boot v (Streaming.sym false (fs++xs))) u)))=none) :
    ∃t,t≤cost v fs xs+1+u ∧ let R:=MultiTape.run (machine F) (boot F v fs xs) t
      (∀i z j,R.tape ((targetLayout F).slot i) z (low8.slot j)=(MultiTape.run F.machine (F.boot v (Streaming.sym false (fs++xs))) u).tape i z j) ∧
      (machine F).table.get (code (read R))=none:=by
  let S:=housed F (ready v fs xs 0)
  let T:=housed F (rewinding v fs xs 0)
  let D:=Sequential.transfer (entry F) T
  let V:=MultiTape.run (solver F) D u
  have ⟨run_,_⟩:=handoff v fs xs len
  have first_ : MultiTape.run (adapter F) S (cost v fs xs)=T:=
    (MultiTape.Placement.run_fill (adapterLayout F) all9 Handoff.machine (empty F) _ _).trans (congrArg (housed F) run_)
  have small : MultiTape.Placement.restrict (adapterLayout F) all9 T=rewinding v fs xs 0:=MultiTape.Placement.restrict_fill ..
  have stopFirst:= (MultiTape.Placement.stopped_exact (adapterLayout F) all9 Handoff.machine T).mpr (by rw [small];exact stopped ..)
  have halt : (adapter F).table.get (code (read (MultiTape.run (adapter F) S (cost v fs xs))))=none:=by rw [first_];exact stopFirst
  have mid : Sequential.transfer (entry F) (MultiTape.run (adapter F) S (cost v fs xs))=D:=congrArg _ first_
  have simulated : MultiTape.Placement.restrict (targetLayout F) low8 V=MultiTape.run F.machine (F.boot v (Streaming.sym false (fs++xs))) u:=
    (MultiTape.Placement.run_exact (targetLayout F) low8 F.machine D u).trans (congrArg (fun U=>MultiTape.run F.machine U u) (visible F v fs xs))
  have end_:= (MultiTape.Placement.stopped_exact (targetLayout F) low8 F.machine V).mpr (by rw [simulated];exact stop)
  obtain ⟨t,ht,st,done_⟩:=Sequential.joined (adapter F) (solver F) (entry F) (entry F) S (cost v fs xs) u D V halt mid rfl end_
  exact ⟨t,ht,fun i z j=>(congrArg (fun W=>Config.tape W ((targetLayout F).slot i) z (low8.slot j)) done_).trans
    (congrArg (fun W=>Config.tape W i z j) simulated),st⟩

theorem physical (F : Family 3) : ∃C d : ℕ,∀(v : Fin 3→ℕ) (fs xs : List Bool) (N : ℕ),v 0=xs.length→
    (∀i,v i≤N)→fs.length≤N→∃t,t≤C*(N+1)^d ∧ let R:=MultiTape.run (machine F) (boot F v fs xs) t
      (∀z,R.tape (dataLane F) z 0=Interpreter.rows 0 (Streaming.sym false (fs++xs)) (F.rows v) z) ∧
      (machine F).table.get (code (read R))=none:=by
  obtain ⟨B,e,h⟩:=F.physical
  refine ⟨B+6,max 1 e,?_⟩;intro v fs xs N len bound prefix_
  obtain ⟨u,hu,data,stop⟩:=h v N bound (Streaming.sym false (fs++xs))
  obtain ⟨t,ht,cell,end_⟩:=execute F v fs xs len u stop
  have peak_ : peak v≤N:=max_le (bound 0) (max_le (bound 1) (bound 2))
  have x : xs.length≤N:=len ▸ bound 0
  have a : N+1≤(N+1)^(max 1 e):=by simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0<N+1) (Nat.le_max_left 1 e))
  have b : (N+1)^e≤(N+1)^(max 1 e):=Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 e)
  have fee:=Nat.mul_le_mul_left B b
  have p : t≤(B+6)*(N+1)^(max 1 e):=by
    simp only [cost,List.length_append] at ht;rw [Nat.add_mul];omega
  exact ⟨t,p,fun z=>(cell (dataSlot F) z 0).trans (data z),end_⟩

end Paper7.NativeArithmeticFile.Handoff.Measured
#print axioms Paper7.NativeArithmeticFile.Handoff.Measured.physical

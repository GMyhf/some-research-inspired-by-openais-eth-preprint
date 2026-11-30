import Paper7.QuadraticVerifierPhysicalReplayFamily

/-! Observe a live intermediate RAM bank on the physical tape of
the same initialized machine. The observation happens immediately
after an entire emitted program has run and before the next rewind. -/
namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open WordSimulation.MultiTape Interpreter RecordSource StreamCode CounterCode.Stmt.Emitter

theorem file_visit (rs:List Row) (m:ℤ→Bool) (i:ℕ) (initial_:m 0=false)
    (again:∀j < i,iterateRows rs m (j+1) 0=false):
    let t:=((text rs).length+2)+i*cycleCost rs+ticks rs;let out:=run hardware (deposit rs m) t
    out.head 1=0 ∧ ∀z,out.tape 1 z 0=iterateRows rs m (i+1) z:=by
  obtain ⟨a,b,tail⟩:=pass (source rs) rs 0 false false (iterateRows rs m i) (source_loaded rs)
  simp only [zero_add] at tail
  have path:=trans (trans (rewind rs false false m initial_) (repeated rs m i again)) tail
  dsimp only
  have path':run hardware (deposit rs m) (((text rs).length+2)+i*cycleCost rs+ticks rs)=
    frame (source rs) (at_ .head (text rs).length 0 a b (iterateRows rs m (i+1))):=path
  rw [path']
  exact ⟨rfl,fun _=>rfl⟩

theorem visited (F:Family k):∃C e:ℕ,∀(v:Fin k→ℕ) (N:ℕ),(∀h,v h≤N)→∀(m:ℤ→Bool) (i:ℕ),
    m 0=false→(∀j < i,iterateRows (F.rows v) m (j+1) 0=false)→
    ∃t≤(i+2)*(C*(N+1)^e),let M:=physical F.producer;let S:=run M (boot (F.input v) m) t
    S.head ((rear (k+F.recordPrinter.scratch)).slot 1)=0 ∧
    ∀z,S.tape ((rear (k+F.recordPrinter.scratch)).slot 1) z 0=iterateRows (F.rows v) m (i+1) z:=by
  obtain ⟨A,e,gen⟩:=generated F
  refine ⟨5*(A+1),e,?_⟩;intro v N dims m i ini again
  obtain ⟨u,fee,len,ending,bytes,halted⟩:=gen v N dims
  let G:=F.producer;let I:=F.input v;let h:=k+F.recordPrinter.scratch;let P:=run G I u
  let rs:=F.rows v;let X:=Sequential.transfer dispatch (seed P m);let z:=((text rs).length+2)+i*cycleCost rs+ticks rs
  have built:run (left G) (seed I m) u=seed P m:=Placement.run_fill ..
  have hold:(left G).table[code (read (run (left G) (seed I m) u))]=none:=by
    rw [built];apply (Placement.stopped_exact (front h) allTracks G _).2
    rw [show Placement.restrict (front h) allTracks (seed P m)=P from Placement.restrict_fill ..];exact halted
  have hand:Placement.restrict (rear h) low X=deposit rs m:=handoff P rs m ending bytes
  let rhs:=run (right h) X z
  have same:Placement.restrict (rear h) low rhs=run hardware (deposit rs m) z:=
    (Placement.run_exact (rear h) low hardware X z).trans (congrArg (fun s=>run hardware s z) hand)
  have physicalMem:=file_visit rs m i ini again
  obtain ⟨t,time_,state⟩:=Sequential.execute_by (left G) (right h) dispatch dispatch (seed I m) u z hold
  rw [built] at state
  have bound0:u+1+((text rs).length+2)+ticks rs≤5*(A+1)*(N+1)^e:=by
    have pow0:0<(N+1)^e:=Nat.pow_pos (Nat.succ_pos _)
    have ticks_:=time_bound rs;change (text rs).length≤u at len;rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul];omega
  have cp:cycleCost rs≤5*(A+1)*(N+1)^e:=by
    have ticks_:=time_bound rs;unfold cycleCost;omega
  have timeUpper:t≤(i+2)*(5*(A+1)*(N+1)^e):=by
    apply time_.trans
    calc
      u+1+z=(u+1+((text rs).length+2)+ticks rs)+i*cycleCost rs:=by unfold z;omega
      _≤(5*(A+1)*(N+1)^e)+i*(5*(A+1)*(N+1)^e):=Nat.add_le_add bound0 (Nat.mul_le_mul_left i cp)
      _≤_:=by rw [Nat.add_mul];omega
  refine ⟨t,timeUpper,?_⟩
  have reached:run (physical G) (boot I m) t=Sequential.rightState (seed P m).register rhs:=state
  change (run (physical G) (boot I m) t).head ((rear h).slot 1)=0 ∧
    ∀z',(run (physical G) (boot I m) t).tape ((rear h).slot 1) z' 0=iterateRows rs m (i+1) z'
  rw [reached]
  have home_:=congrArg (fun D=>D.head 1) same
  have cell (j:ℤ):rhs.tape ((rear h).slot 1) j 0=(run hardware (deposit rs m) z).tape 1 j 0:=congrArg (fun D=>D.tape 1 j 0) same
  exact ⟨home_.trans physicalMem.1,fun j=>(cell j).trans (physicalMem.2 j)⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.visited

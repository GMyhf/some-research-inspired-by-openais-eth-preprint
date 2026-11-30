import Paper7.NativeArithmeticHandoffPipeline

namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeBoolean

theorem values_fit (D : Description) : ∀j,values D j≤Transpose.radius D:=by
  obtain ⟨cap,w,_⟩:=Transpose.bounds D
  intro i;fin_cases i
  · change D.inputs≤_;omega
  · exact w
  · change D.body.length≤_;omega

theorem matrix_length (D : Description) : (Transpose.served D).length≤Transpose.clock.eval D.write.length:=by
  obtain ⟨t,ht,heads,_,_⟩:=Transpose.full_halt D
  have reached:=(reach Transpose.machine (Transpose.boot D.write) t Transpose.outputTape).2
  rw [heads,Transpose.output_head,Transpose.initial_heads] at reached
  change ((Transpose.served D).length:ℤ)≤0+(t:ℤ) at reached
  omega

def power (m : Fee) : ℕ→Fee | 0=>.fixed 1 | d+1=>.mul (power m d) m
theorem power_value (m : Fee) (d L : ℕ) : (power m d).eval L=(m.eval L)^d:=by
  induction d with | zero=>rfl | succ d ih=>simp [power,Fee.eval,ih,pow_succ]

def fullBill (C e : ℕ) : Fee:=
  let r:=Transpose.magnify
  .add (.add (.add (.mul (.fixed 2) Transpose.clock) (.mul (.fixed 3) r)) (.fixed 5))
    (.mul (.fixed C) (power (.add r (.fixed 1)) e))
theorem covers (D : Description) (xs : List Bool) (length : D.inputs=xs.length) (C e u : ℕ) (lim : u≤C*(Transpose.radius D+1)^e) :
    time D xs+1+u≤(fullBill C e).eval D.write.length:=by
  have ns:=values_fit D
  have cap : peak (values D)≤Transpose.radius D:=max_le (ns 0) (max_le (ns 1) (ns 2))
  have x : xs.length≤Transpose.radius D:=length ▸ ns 0
  have fs:=matrix_length D
  change _≤2*Transpose.clock.eval D.write.length+3*Transpose.radius D+5+C*(power (.add Transpose.magnify (.fixed 1)) e).eval D.write.length
  rw [power_value];change _≤2*Transpose.clock.eval D.write.length+3*Transpose.radius D+5+C*(Transpose.radius D+1)^e
  simp only [time,cost,List.length_append];omega

theorem physical (F : Family 3) : ∃C d : ℕ,∀(D : Description) (xs : List Bool),D.inputs=xs.length→
    ∃t,t≤C*(D.write.length+1)^d ∧ let R:=MultiTape.run (fullMachine F) (start F D xs) t
      (∀z,R.tape (dataLane F) z 0=Interpreter.rows 0 (inputMemory D xs) (F.rows (values D)) z) ∧
      (fullMachine F).table[code (read R)]=none:=by
  obtain ⟨B,e,ev⟩:=F.physical
  obtain ⟨C,d,bd⟩:=(fullBill B e).polynomial
  refine ⟨C,d,?_⟩;intro D xs len
  obtain ⟨u,hu,sem,halt⟩:=ev (values D) (Transpose.radius D) (values_fit D) (inputMemory D xs)
  obtain ⟨t,ht,seen,stop⟩:=execute F D xs len u halt
  exact ⟨t,ht.trans ((covers D xs len B e u hu).trans (bd _)),fun z=>(seen (dataSlot F) z 0).trans (sem z),stop⟩

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.physical

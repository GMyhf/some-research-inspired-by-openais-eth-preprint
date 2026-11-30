import Paper7.NativeHermiteCommonWidth

/-! The generic original mesh emits the actual signed row pair from
its genuine public point and derivative fields. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Mesh
open NativeMesh HermiteEmitter NativeBinary FinitePrecision Coefficients
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem raw_pair:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,
    PrintsWithin D o F (fun N=>A*(N+1)^e) ∧
    ∀(a u h:ℕ) (t:Points a u) (j:Fin (count h t)),
      let W:=outputWidth (2^(a+1)) (h*u) a*count h t
      let k:=(a+1)*j.val
      let p:=pair h t j.val
      Fields.bits (F (RawFamily.binarySource (by decide:7≤252)
        (dimensions a u h t.val.val j.val (count h t)) []))=
        encode W (p.1:Word W)++encode (W+k) ((p.2*2^k:ℤ):Word (W+k)):=by
  obtain ⟨D,d,f,A,b,first_,mesh⟩:=source_file
  obtain ⟨E,e,g,B,c,second_,write⟩:=scaled_file
  obtain ⟨C,z,both⟩:=NativeGraphProgram.composed first_ second_
  refine ⟨_,_,_,C,z,both,?_⟩
  intro a u h t j W k p
  let Q:=2^(a+1)
  let H:=h*u
  let ns:=orderAt a u h
  let i:=NativeDfsSchedule.Point.Menu.number t
  have same:ns i.val=count h t:=chosen_order h t
  let jj:Fin (ns i.val):=⟨j.val,by rw [same];exact j.isLt⟩
  have out:=write Q H a (coord a) ns i jj (fun q _=>bounded_order a u h q) (grid_height a)
  have emitted_:emit (atFin Q (coord a)) (atFin Q ns) i jj.val=p:=emitted h t j.val
  have width_:outputWidth Q H a*ns i.val=W:=congrArg (outputWidth Q H a*·) same
  change Fields.bits (g (f _))=_
  rw [mesh a u h t j.val ((Nat.zero_le _).trans_lt j.isLt)]
  rw [emitted_,width_] at out
  exact out

end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.raw_pair

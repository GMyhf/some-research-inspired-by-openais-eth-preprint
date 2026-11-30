import Paper7.NativePacketWeightData

/-! Every caller/callee window is derived from the charged packet file.
The inequalities include the preserved verdict cell and both complete ring banks. -/
namespace Paper7.NativePacketWeight
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem size_value (v:Fin 17→ℕ):sizeT.eval v=NativeJetStore.size (v 0) (v 1) (v 2+1):=by
  simp only [sizeT,NativeJetStore.sizeT,NativeJetStore.size,Term.times_value,Term.plus,Term.eval,Bin.eval]
theorem flags_value (v:Fin 17→ℕ):flagsT.eval v=sourceT.eval v+v 13*(v 3+1):=by
  simp only [flagsT,rowsT,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem choices_value (v:Fin 17→ℕ):choicesT.eval v=flagsT.eval v+v 13:=rfl
theorem payload_value (v:Fin 17→ℕ):payloadT.eval v=choicesT.eval v+v 13*(v 14+1):=by
  simp only [payloadT,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem input_value (v:Fin 17→ℕ):inputT.eval v=payloadT.eval v+v 0*(v 1*(v 2+1)+(v 2+1)):=by
  simp only [inputT,Term.plus,Term.eval,Bin.eval,NativeOriginalMatrix.payload_value]
theorem zero_value (v:Fin 17→ℕ):zeroT.eval v=inputT.eval v+1:=rfl
theorem accumulator_value (v:Fin 17→ℕ):accumulatorT.eval v=zeroT.eval v+v 0:=rfl
theorem temporary_value (v:Fin 17→ℕ):temporaryT.eval v=accumulatorT.eval v+sizeT.eval v:=rfl
theorem buffer_value (v:Fin 17→ℕ):bufferT.eval v=temporaryT.eval v+sizeT.eval v:=rfl
theorem base_value (v:Fin 17→ℕ):baseT.eval v=
    bufferT.eval v+sourceT.eval v+
      ((v 3+1)+(v 5*(v 3+1)+v 5)+v 0*(v 1*(v 2+1)+(v 2+1)))+
      ((v 3+1)+v 0*(v 1*(v 2+1)+(v 2+1)))+
      (NativeJetStore.size (v 0) (v 1) (v 2+1)+NativeJetStore.size (v 0) (v 1) (v 2+1)+v 0*(v 2+1)):=by
  simp only [baseT,Term.plus,Term.eval,Bin.eval,NativeLocalRow.source_length,
    NativeOriginalTile.source_length,NativeOriginalTile.destination,NativeJetProductCall.length_value]

theorem coefficient_end (v:Fin 17→ℕ):coefficientsT.eval v+(v 2+1)*v 0=sourceT.eval v:=by
  simp only [coefficientsT,sourceT,Family.Window.term_value,power_values,NativeSourceProduct.inputT,
    Term.plus,Term.times_value,Term.eval,Bin.eval]
  rfl

theorem column_end (v:Fin 17→ℕ):v 5*(v 3+1)+v 5≤sourceT.eval v:=by
  rw [source_value]
  change v 5*(v 3+1)+v 5≤v 5*(v 3+1)+v 5+2*(v 10+1)+v 7*v 6*v 8*v 12+(v 2+1)*v 0
  omega

theorem row_values (v:Fin 17→ℕ):Family.Window.args rowArgs v=
    ![v 0,v 1,v 2,v 3,v 16,v 15,v 5,v 8,v 6,v 8,v 14,v 13,
      choicesT.eval v,rowsT.eval v,0,payloadT.eval v,flagsT.eval v,coefficientsT.eval v,
      accumulatorT.eval v,temporaryT.eval v,bufferT.eval v,baseT.eval v]:=by
  funext i;fin_cases i <;> rfl

theorem verdict_values (v:Fin 17→ℕ):Family.Window.args verdictArgs v=
    ![v 14,v 8*v 6,v 13,choicesT.eval v,v 7,exponentsT.eval v,inputT.eval v]:=by
  funext i;fin_cases i <;>
    simp only [Family.Window.args,verdictArgs,Matrix.cons_val_zero',Matrix.cons_val_succ',Term.times_value,Term.eval]

theorem rooms (v:Fin 17→ℕ):
    sourceT.eval v≤ inputT.eval v ∧
    choicesT.eval v+(v 14+1)*v 13≤ inputT.eval v ∧
    rowsT.eval v+(v 3+1)*v 13≤ inputT.eval v ∧
    flagsT.eval v+v 13≤ inputT.eval v ∧
    inputT.eval v<accumulatorT.eval v ∧
    accumulatorT.eval v+NativeJetStore.size (v 0) (v 1) (v 2+1)≤temporaryT.eval v ∧
    temporaryT.eval v+NativeJetStore.size (v 0) (v 1) (v 2+1)≤bufferT.eval v ∧
    sourceT.eval v≤baseT.eval v ∧
    bufferT.eval v+((v 3+1)+(v 5*(v 3+1)+v 5)+v 0*(v 1*(v 2+1)+(v 2+1)))≤baseT.eval v ∧
    bufferT.eval v+((v 3+1)+v 0*(v 1*(v 2+1)+(v 2+1)))≤baseT.eval v ∧
    bufferT.eval v+(NativeJetStore.size (v 0) (v 1) (v 2+1)+NativeJetStore.size (v 0) (v 1) (v 2+1)+v 0*(v 2+1))≤baseT.eval v:=by
  have h1:=flags_value v
  have h2:=choices_value v
  have h3:=payload_value v
  have h4:=input_value v
  have h5:=zero_value v
  have h6:=accumulator_value v
  have h7:=temporary_value v
  have h8:=buffer_value v
  have h9:=base_value v
  have h10:=size_value v
  rw [Nat.mul_comm (v 14+1) (v 13),Nat.mul_comm (v 3+1) (v 13)]
  change _ ∧ _ ∧ sourceT.eval v+v 13*(v 3+1)≤ inputT.eval v ∧ _
  omega

#print axioms rooms
end Paper7.NativePacketWeight

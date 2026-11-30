import Paper7.CircuitBlocksBoundaryRawNumbers
import Paper7.CircuitBlocksBoundaryPlainPlan

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def readParams (n:Term k):Plan k:=
  bindUnary n (.constant 0) (bindUnary n.up (succT index) (numbers n.up.up index.up index))

theorem parsed (n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U w g b:ℕ) (xs:List Bool)
    (known:Header m (n.eval v) w g b (Code.width w g) xs)
    (grid:Powers m ((powerBase n).eval v) (n.eval v) cap) (room:n.eval v+1≤U) (space:(powerBase n).eval v≤cap):
    text_ U m cap (readParams n) v=Fields.bits (RawFamily.binarySource (by decide:5≤252) (values xs.length w g b (Code.width w g)) xs):=by
  let W:=Code.width w g;let e:=extend v b;let final_:=numbers n.up.up index.up index
  let stage2:=bindUnary n.up (succT index) final_
  have lim:=known.prefix_;have pre:=known.size;rw [power_base] at space
  have read1:=unary_bind n (.constant 0) stage2 v m cap U b known.partition (by omega) room (by change 0+n.eval v<cap;omega)
  have a:(succT (index:Term (k+1))).eval e=b+1:=by change index.eval e+1=b+1;rw [index_value]
  have read2:=unary_bind n.up (succT index) final_ e m cap U W (by rw [a];exact known.gateWidth)
    (by rw [Term.lifted];change Code.width w g≤n.eval v;omega) (by rwa [Term.lifted])
    (by rw [a,Term.lifted];omega)
  have run_:=measured n.up.up index.up index (extend e W) m cap U w g b xs
    (by simpa only [e,Term.lifted] using known) (by rw [Term.lifted,index_value]) (index_value ..)
    (by simp only [power_base,Term.lifted,e];simpa only [power_base] using grid)
    (by simpa only [e,Term.lifted] using room) (by rw [Term.lifted,Term.lifted];omega)
  exact read1.trans (read2.trans run_)

theorem stripped:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (Y X:Fin (wires O p*2)→Bool),
      f (Fields.word (original O p o Y X))=framed O p o Y X:=by
  let n:Term 1:=.var 0;let base:=powerBase n;let cap:=top base n
  obtain ⟨D,o,f,C,e,run_,write⟩:=plain_plan (family base n) (readParams n) (succT n) cap
  refine ⟨D,o,f,C,e,run_,?_⟩;intro w g b O p out Y X
  let xs:=original O p out Y X;let input_:=Fields.word xs;let v:=fun _:Fin 1=>input_.1
  let m:=memory xs;let mid:=rows 0 m ((family base n).rows v)
  have sz:n.eval v=xs.length:=rfl
  obtain ⟨grid,keep⟩:=power_grid base n v m
  have low:n.eval v≤base.eval v:=by rw [power_base];omega
  have initial:=from_bytes O p out Y X mid (fun j hj=>keep j (by rw [←sz] at hj;omega))
  have high:base.eval v≤cap.eval v:=by change base.eval v≤base.eval v+_;omega
  have text:=parsed n v mid (cap.eval v) ((succT n).eval v) w g b (input O p out Y X) (by rwa [sz]) grid le_rfl high
  have clock:=write input_ (show 0<n.eval v+1 from Nat.zero_lt_succ _)
  have bytes:Fields.bits input_=xs:=Fields.bits_word _
  rw [bytes] at clock
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word (clock.trans text)).trans (Fields.word_bits _))

theorem original_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (Y X:Fin (wires O p*2)→Bool),
      b≤2^Code.width w g→f (Fields.word (original O p o Y X))=Fields.word (Source.file O p Y X):=by
  obtain ⟨D,a,f,C,e,pf,first⟩:=stripped
  obtain ⟨M,b,g,K,d,pg,last⟩:=ordinary
  obtain ⟨A,l,steps⟩:=PermissionExposedPairFilter.compose_poly pf pg
  refine ⟨call D a M,slot a b,g∘f,A,l,steps,?_⟩;intro w t k O p out Y X h
  simp only [Function.comp_apply,first,last O p out Y X h]

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.original_file


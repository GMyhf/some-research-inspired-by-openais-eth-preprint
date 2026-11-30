import Paper7.NativeBarrierCarryRun
import Paper7.NativeBarrierCarryOutput

namespace Paper7.NativeBarrierCarry
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial PermissionWordExpression
open scoped Polynomial

def resultExpression:E (Register⊕Unit):=
  .gate .add (.gate .add (.input (.inl (false,false))) (.input (.inl (true,false))))
    (.gate .mul (.input (.inr ()))
      (.gate .add (.input (.inl (false,true))) (.input (.inl (true,true)))))

theorem result_value {R:Type} [CommRing R] (s:State R) (a:R):
    resultExpression.eval (Sum.elim s (fun _=>a))=output a s:=by
  simp [resultExpression,E.eval,PermissionWordExpression.Op.eval,output,Fintype.univ_bool]
  ring

def resultKeys (width ell e states powerAt count:Term k):Register⊕Unit→Term k:=
  Sum.elim (fun j=>offset (bank states width ell e count) width ell e (position j))
    (fun _=>powerBank powerAt width ell e (count.plus (.constant 1)))

def finish (width ell e tableAt states powerAt count:Term k):Family k:=
  NativeJetExpression.stored resultExpression width ell e tableAt
    (resultKeys width ell e states powerAt count)
    (bank states width ell e (count.plus (.constant 1)))

theorem finished (width ell e tableAt states powerAt count:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (state:State (AlgebraWord f (width.eval v) (ell.eval v)))
    (tablefit:tableAt.eval v+width.eval v*((n+1)*(n+1)*(n+1))≤states.eval v)
    (powerfit:powerAt.eval v+(count.eval v+2)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)≤states.eval v)
    (current:∀j,rep f hm degree m
      (states.eval v+(4*count.eval v+position j)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1)) (state j))
    (power:rep f hm degree m (powerAt.eval v+(count.eval v+1)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1))
      ((2:AlgebraWord f (width.eval v) (ell.eval v))^(count.eval v+1)))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (width.eval v))):
    let result:=rows 0 m ((finish width ell e tableAt states powerAt count).rows v)
    (∀j:ℕ,j < states.eval v → result j=m j) ∧
      rep f hm degree result
        (states.eval v+4*(count.eval v+1)*NativeJetStore.size (width.eval v) (ell.eval v) (n+1))
        (output (2^(count.eval v+1)) state):=by
  let S:=NativeJetStore.size (width.eval v) (ell.eval v) (n+1)
  let key:=resultKeys width ell e states powerAt count
  let dst:=bank states width ell e (count.plus (.constant 1))
  have dest:dst.eval v=states.eval v+4*(count.eval v+1)*S:=by
    simp only [dst,bank,Term.plus,Term.times_value,Term.eval,Bin.eval,NativeJetExpression.size_value,ed,S]
  have keyvalue (j:Register⊕Unit):(key j).eval v=match j with
      | .inl u=>states.eval v+(4*count.eval v+position u)*S
      | .inr _=>powerAt.eval v+(count.eval v+1)*S:=by
    cases j with
    | inl u=>simp only [key,resultKeys,Sum.elim_inl,offset_value,bank,Term.plus,Term.times_value,Term.eval,
        Bin.eval,NativeJetExpression.size_value,ed,S];ring
    | inr u=>simp only [key,resultKeys,Sum.elim_inr,powerBank,Term.plus,Term.times_value,Term.eval,
        Bin.eval,NativeJetExpression.size_value,ed,S]
  have fit:∀j,(key j).eval v+S≤dst.eval v:=by
    intro j
    rw [keyvalue,dest]
    cases j with
    | inl u=>
      have pos:position u<4:=by rcases u with ⟨c,b⟩;cases c <;>cases b <;>decide
      nlinarith
    | inr _=>change powerAt.eval v+(count.eval v+2)*S≤states.eval v at powerfit;nlinarith
  have data_:∀j,rep f hm degree m ((key j).eval v)
      (Sum.elim state (fun _=>((2:AlgebraWord f (width.eval v) (ell.eval v))^(count.eval v+1))) j):=by
    intro j;rw [keyvalue];cases j with
    | inl u=>exact current u
    | inr _=>exact power
  have given:=NativeJetExpression.stored_value resultExpression width ell e tableAt key dst v f hm degree ed m
    (Sum.elim state (fun _=>((2:AlgebraWord f (width.eval v) (ell.eval v))^(count.eval v+1))))
    fit (by rw [dest];exact tablefit.trans (Nat.le_add_right _ _)) data_ tc
  rw [result_value,dest] at given
  exact ⟨fun j hj=>given.1 j (by omega),given.2⟩

end Paper7.NativeBarrierCarry
#print axioms Paper7.NativeBarrierCarry.finished

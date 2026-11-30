import Paper7.RationalChargedNormalize
import Paper7.RationalChargedUnits

/-! Deleting free leaf instructions preserves every successful execution
of the original shared trace in any commutative quotient ring. Division
continues to test that its actual denominator is a unit. -/
namespace Paper7.RationalCharged.Normalize
open SharedCircuit
variable {I A S:Type*} [CommRing A] [CommRing S]

theorem shifted {n:ℕ} (w:Wire I A n) (φ:A→+*S) (x:I→A) (v:Fin n→S) (y:S):
    Units.wireValue φ x (Fin.cases y v) (shift w)=Units.wireValue φ x v w:=by
  cases w <;>rfl

theorem binary_correct {n:ℕ} (P:Registers I A n) (φ:A→+*S) (x:I→A)
    (old:Fin n→S) (v:Fin P.cost→S) (run_:Units.evaluate φ x P.body=some v)
    (same:∀i,Units.wireValue φ x v (P.wire i)=old i)
    (op:Op) (i j:Fin n) (y:S) (ok:Units.value (old i) (old j) op=some y):
    ∃z,Units.evaluate φ x (P.binary op i j).body=some z ∧
      ∀k,Units.wireValue φ x z ((P.binary op i j).wire k)=Fin.cases y old k:=by
  have node:Units.nodeValue φ x v ⟨op,P.wire i,P.wire j⟩=some y:=by
    change Units.value (Units.wireValue φ x v (P.wire i)) (Units.wireValue φ x v (P.wire j)) op=some y
    rw [same i,same j];exact ok
  refine ⟨Fin.cases y v,?_,?_⟩
  · change Units.evaluate φ x (P.body.push ⟨op,P.wire i,P.wire j⟩)=_
    rw [Units.evaluate,run_]
    change (Units.nodeValue φ x v ⟨op,P.wire i,P.wire j⟩).bind
      (fun a=>some (Fin.cases a v:Fin (P.cost+1)→S))=_
    rw [node];rfl
  · intro k
    exact Fin.cases rfl (fun k=>(shifted _ φ x v y).trans (same k)) k

theorem correct {n:ℕ} (P:Program (RationalCircuit.Gate I A) n) (φ:A→+*S) (x:I→A)
    (old:Fin n→S) (good:UnitCircuit.evaluate φ x P=some old):
    ∃v,Units.evaluate φ x (build P).body=some v ∧
      ∀i,Units.wireValue φ x v ((build P).wire i)=old i:=by
  induction P with
  | empty=>exact ⟨Fin.elim0,rfl,fun i=>Fin.elim0 i⟩
  | @push n P g ih=>
    cases hp:UnitCircuit.evaluate φ x P with
    | none=>simp [UnitCircuit.evaluate,hp] at good
    | some prior=>
      cases hg:UnitCircuit.value φ x g prior with
      | none=>simp [UnitCircuit.evaluate,hp,hg] at good
      | some y=>
        have eq_:old=Fin.cases y prior:=by simpa [UnitCircuit.evaluate,hp,hg] using good.symm
        subst old
        obtain ⟨v,hv,same⟩:=ih prior hp
        cases g with
        | input i=>
          have hy:φ (x i)=y:=by simpa only [UnitCircuit.value,Option.some.injEq] using hg
          exact ⟨v,hv,fun k=>Fin.cases hy (fun j=>same j) k⟩
        | constant c=>
          have hy:φ c=y:=by simpa only [UnitCircuit.value,Option.some.injEq] using hg
          exact ⟨v,hv,fun k=>Fin.cases hy (fun j=>same j) k⟩
        | add i j=>exact binary_correct (build P) φ x prior v hv same .add i j y hg
        | sub i j=>exact binary_correct (build P) φ x prior v hv same .sub i j y hg
        | mul i j=>exact binary_correct (build P) φ x prior v hv same .mul i j y hg
        | div i j=>exact binary_correct (build P) φ x prior v hv same .div i j y hg

theorem successful (t:RationalCircuit.Trace I A) (φ:A→+*S) (x:I→A) (y:S)
    (good:UnitCircuit.run φ t x=some y):Units.run φ (trace t) x=some y:=by
  cases h:UnitCircuit.evaluate φ x t.program with
  | none=>simp [UnitCircuit.run,h] at good
  | some old=>
    have output:old t.output=y:=by simpa [UnitCircuit.run,h] using good
    obtain ⟨v,hv,same⟩:=correct t.program φ x old h
    change (Units.evaluate φ x (build t.program).body).map
      (fun z=>Units.wireValue φ x z ((build t.program).wire t.output))=some y
    rw [hv]
    change some (Units.wireValue φ x v ((build t.program).wire t.output))=some y
    rw [same,output]

end Paper7.RationalCharged.Normalize
#print axioms Paper7.RationalCharged.Normalize.successful

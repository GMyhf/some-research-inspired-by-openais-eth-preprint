import Paper7.CircuitOracleCircuitPadSeed

namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitPad
open Preparation CountBank Probes WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def operation (a : Exponent) (l : ℕ):Stmt Bool 14:=(Transfer.code preserve).seq
  ((lift13 (rational a)).seq ((squareSeed l).seq ((lift13 (lift (PowerCounter.raised 2))).seq (lift13 (lift suffix)))))
def charge (a : Exponent) (s w l : ℕ):=let b:=baseSize s l;let e:=a.ticks w
  preserveCost s w+(rationalFee a w+(squareSeedCost s (w^a.numerator) e l+(PowerCounter.clock b 2+fee e (b^2) (usedSize s l))))
def count (a : Exponent) (s w l : ℕ):=(s+l+2)^2*2^(a.ticks w)-(2*(s+l)+2)

theorem calculated (a : Exponent) (s w l : ℕ) (o : Word):∃t≤charge a s w l,∃z,
    Does (operation a l) (outside 0 (bank s w 0 (empty o))) t z ∧ z.out=o++List.replicate (count a s w l) false:=by
  let e:=a.ticks w
  let b:=baseSize s l
  let used:=usedSize s l
  let h:=carrier e used o
  let old:=PowerCounter.frame h b 0 0
  have begin_:=saved s w o
  obtain ⟨t,ht,root_⟩:=exponent a w o
  have exp_:=Placement.exact root_ room (fun _=>s)
  have init:=seeded s (w^a.numerator) e l o
  have square:=Placement.exact (placed (PowerCounter.powered h b 2) 0 0 0) room (fun _=>s)
  obtain ⟨u,hu,z,emit_,bytes⟩:=materialized old e (b^2) used (show old.reg 1=used from rfl)
  have eq:ExpCounter.frame old e (b^2)=PowerCounter.frame h b (b^2) 0:=by
    apply Store.extensional
    · intro i;fin_cases i <;>rfl
    · rfl
  rw [eq] at emit_
  have result:=Placement.exact (placed emit_ 0 0 0) room (fun _=>s)
  refine ⟨_,?_,_,Does.seq begin_ (Does.seq exp_ (Does.seq init (Does.seq square result))),bytes⟩
  exact Nat.add_le_add_left (Nat.add_le_add ht (Nat.add_le_add_left (Nat.add_le_add_left hu _) _)) _
end Paper7.CircuitLanguages.Relativized.Counter.CircuitPad
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitPad.calculated

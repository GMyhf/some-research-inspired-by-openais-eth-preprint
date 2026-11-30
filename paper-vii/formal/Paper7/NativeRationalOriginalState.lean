import Paper7.NativeRationalCompute
import Paper7.NativeRationalWidth

namespace Paper7.NativeRationalOriginalState
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def params (P H:ℕ):Fin 2→ℕ:=![P,H]
def countT:Term 2:=((.constant 2:Term 2).times ((.var 0:Term 2).plus (.constant 1))).plus (.constant 1)
def widthT:Term 2:=(((.var 0:Term 2).plus (.constant 2)).times (countT.plus (.constant 2))).plus (.constant 2)
def highT:Term 2:=widthT.minus (.constant 1)
def thresholdT:Term 2:=(.constant 2:Term 2).times widthT
def dataT:Term 2:=(.constant 3:Term 2).times widthT
def outputT:Term 2:=NativeRationalCompute.output highT dataT countT
def sizeT:Term 2:=(.constant 2:Term 2).times widthT
def prepare:Family 2:=.seq (NativeRadixEvaluate.powerWord (.var 0) widthT widthT)
  (NativeRadixEvaluate.powerWord (.var 1) widthT thresholdT)
@[irreducible] def routine:Family 2:=.seq prepare
  (NativeRationalCompute.program highT (.constant 0) widthT thresholdT dataT countT)

theorem count_value (P H:ℕ):countT.eval (params P H)=NativeRational.candidateCount P:=rfl
theorem width_value (P H:ℕ):widthT.eval (params P H)=NativeRational.wordWidth P:=by
  simp only [widthT,Term.plus,Term.eval,Bin.eval,Term.times_value,count_value]
  rfl
theorem high_value (P H:ℕ):highT.eval (params P H)=NativeRational.wordWidth P-1:=by
  simp only [highT,Term.minus,Term.eval,Bin.eval,width_value]
theorem restored_width (P H:ℕ):highT.eval (params P H)+1=NativeRational.wordWidth P:=by
  rw [high_value]
  have pos:=NativeRational.precision_lt P
  omega

theorem prepared (P H:ℕ) (m:ℤ→Bool):
    let out:=rows 0 m (prepare.rows (params P H))
    (∀i:ℕ,i<NativeRational.wordWidth P → out i=m i) ∧
      view out (NativeRational.wordWidth P) (NativeRational.wordWidth P)=BitStream.low (NativeRational.wordWidth P) (2^P) [] ∧
      view out (2*NativeRational.wordWidth P) (NativeRational.wordWidth P)=BitStream.low (NativeRational.wordWidth P) (2^H) []:=by
  let v:=params P H
  let one:=rows 0 m ((NativeRadixEvaluate.powerWord (.var 0) widthT widthT).rows v)
  have first:=NativeRadixEvaluate.power_written (.var 0:Term 2) widthT widthT v m
  have second:=NativeRadixEvaluate.power_written (.var 1:Term 2) widthT thresholdT v one
  have tv:thresholdT.eval v=2*NativeRational.wordWidth P:=by
    simp only [thresholdT,Term.times_value,Term.eval,v,width_value]
  rw [show v=params P H from rfl,width_value] at first second
  rw [tv] at second
  simp only [Term.eval,params,Matrix.cons_val] at first second
  simp only [prepare,Family.rows,rows_append]
  exact ⟨fun i hi=>(second.2 i (by omega)).trans (first.2 i hi),
    (below_view one _ (2*NativeRational.wordWidth P) _ _ second.2 (by omega)).trans first.1,second.1⟩

theorem computed (P H R:ℕ) (m:ℤ→Bool) (rb:R≤2^P) (hp:H≤P)
    (input:view m 0 (NativeRational.wordWidth P)=BitStream.low (NativeRational.wordWidth P) R []):
    view (rows 0 m (routine.rows (params P H))) (outputT.eval (params P H)) (2*NativeRational.wordWidth P)=
      NativeRational.pairBits (NativeRational.wordWidth P)
        (NativeRational.select (2^H) (NativeRational.candidate R (2^P)) (NativeRational.candidateCount P)):=by
  let v:=params P H
  let now:=rows 0 m (prepare.rows v)
  have seed:=prepared P H m
  have raw:view now 0 (NativeRational.wordWidth P)=BitStream.low (NativeRational.wordWidth P) R []:=
    (below_view m now (NativeRational.wordWidth P) _ _ seed.1 (by omega)).trans input
  have wv:highT.eval v+1=NativeRational.wordWidth P:=restored_width P H
  have nv:countT.eval v=NativeRational.candidateCount P:=count_value P H
  have dv:dataT.eval v=3*NativeRational.wordWidth P:=by
    simp only [dataT,Term.times_value,Term.eval,v,width_value]
  have tv:thresholdT.eval v=2*NativeRational.wordWidth P:=by
    simp only [thresholdT,Term.times_value,Term.eval,v,width_value]
  have origwidth:widthT.eval v=NativeRational.wordWidth P:=width_value P H
  have highv:highT.eval v=NativeRational.wordWidth P-1:=high_value P H
  have result:=NativeRationalCompute.computed highT (.constant 0) widthT thresholdT dataT countT v now R (2^P) (2^H) (2^P)
  rw [wv,nv,dv,tv,origwidth,highv] at result
  simp only [Term.eval,Nat.zero_add] at result
  have baseSmall:2^P<2^NativeRational.wordWidth P:=Nat.pow_lt_pow_right (by decide) (NativeRational.precision_lt P)
  have thresholdSmall:2^H<2^NativeRational.wordWidth P:=
    (Nat.pow_le_pow_right (by decide) hp).trans_lt baseSmall
  have run_:=result rb le_rfl baseSmall (NativeRational.table_width P)
    (fun i hi=>NativeRational.candidate_width P R i rb hi) thresholdSmall
    (by omega) (by omega) (by omega) raw seed.2.1 seed.2.2
  rw [routine,Family.rows,rows_append]
  exact run_.2

end Paper7.NativeRationalOriginalState
#print axioms Paper7.NativeRationalOriginalState.computed

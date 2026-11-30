import Paper7.GlobalParityTrialBytes
import Paper7.GlobalParityTrialHeader

/-! A fixed bounded ordinary printer for the selected one of the four
nonadaptive queries reads the bare original input and the independent
fair words. The size and witness registers are recovered internally. -/
noncomputable section
namespace Paper7.GlobalParityTrialPlan
open GlobalParityBinaryTower GlobalParityOrdinary GlobalParityTrialBytes GlobalParityTrialHeader
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def twice (t:Term k):=(Term.constant 2).times t
def at_ (a m:Term k) (t:Fin 4):Term k:=((twice a).plus (.constant 1)).plus ((Term.constant t.val).times (twice m))
def body (c e:ℕ) (t:Fin 4):Plan 3:=
  let a:Term 3:=.var 1;let m:Term 3:=.var 2;let w:=budget c e a
  GlobalParityParameterFrame.package (fun i=>GlobalParityParameterFrame.repeated i (![m,a,w] i))
    (.seq (interval (at_ a m t) (twice m)) (interval (a.plus (.constant 1)) a))
def plan (c e:ℕ) (t:Fin 4):Plan 1:=
  select_ (head_ ((Term.var 0):Term 2) (.var 1)) (select_ (scale_ (budget c e (.var 1)) (.var 2)) (body c e t))
def eta (L a m:ℕ):Fin 3→ℕ:=extend (extend (fun _:Fin 1=>L) a) m
theorem body_ (c e:ℕ) (x:Input) (t:Fin 4) (r:Fin 4→RawPair (trialLevel (c*(x.1+1)^e))) (extra:List Bool):
    let w:=c*(x.1+1)^e;let i:=trialLevel w;let m:=width i;let bs:=file x r extra;let L:=bs.length;let mem:=memory bs
    text_ (L+1) mem (L+1) (body c e t) (eta L x.1 m)=Fields.bits (src (here x w (r t))):=by
  let w:=c*(x.1+1)^e;let i:=trialLevel w;let m:=width i;let a:=x.1;let bs:=file x r extra;let L:=bs.length
  let mem:=memory bs;let v:=eta L a m;let A:Term 3:=.var 1;let M:Term 3:=.var 2
  obtain ⟨len,_,orig,draw⟩:=layout x r extra t
  change L=2*a+1+8*m+extra.length at len
  have small:w+1≤m:=(widths _ (Nat.succ_pos w)).1
  have ws:(budget c e A).eval v=w:=budget_ .. 
  have dims (j:Fin 3):((![M,A,budget c e A]:Fin 3→Term 3) j).eval v=values i w a j:=by fin_cases j <;>first | exact ws | rfl
  have low (j:Fin 3):values i w a j≤L+1:=by fin_cases j <;>change _≤L+1 <;>first | exact (show m≤L+1 by omega) | exact (show a≤L+1 by omega) | exact (show w≤L+1 by omega)
  have aa:(at_ A M t).eval v=offset a m t.val:=by simp only [at_,twice,Term.plus,Term.times_value,Term.eval,Bin.eval];rfl
  have mm:(twice M).eval v=2*m:=by rw [twice,Term.times_value];rfl
  have start_:(A.plus (.constant 1)).eval v=a+1:=rfl
  have tsmall:=t.isLt
  have stops:offset a m t.val+2*m≤L+1:=by
    have bound_:=Nat.mul_le_mul_right (2*m) (show t.val+1≤4 by omega);rw [Nat.succ_mul] at bound_;unfold offset;omega
  apply GlobalParityParameterFrame.packaged _ _ v mem (L+1) (L+1) (values i w a) _
  · intro j;rw [GlobalParityParameterFrame.repeated_ _ _ _ _ _ _ (by rw [dims];exact low j),dims]
  · simp only [text_]
    have xx:=interval_ (at_ A M t) (twice M) (L+1) v mem (L+1) (by rw [mm];omega) (by rw [aa,mm];exact stops)
    have yy:=interval_ (A.plus (.constant 1)) A (L+1) v mem (L+1) (by change a≤L+1;omega) (by change a+1+a≤L+1;omega)
    rw [aa,mm] at xx;rw [start_] at yy
    exact congrArg₂ List.append (xx.trans draw) (yy.trans orig)
#print axioms body_
end Paper7.GlobalParityTrialPlan
end

import Paper7.CircuitLanguageSparseRecord
import Paper7.CircuitLanguageSparseHorner
import Paper7.CircuitLanguageCounterTransfers

/-! For each accepted prime, load its runtime value, read the entire
original input, retain the resulting residue, and physically rewind
the input head for the following candidate. -/
namespace Paper7.CircuitLanguages.Preparation.PrimeStream
open Relativized Counter ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def inputOps : List (Transfer.Op 18):=[.clear 17,.copyAdd 15 0 4,.copyAdd 15 11 4,.dec 11,.copyAdd 12 17 4]
def keepOps : List (Transfer.Op 18):=[.move 1 16,.clear 0,.clear 11]
def scanInput : Piece 18:=(((Piece.arith (Transfer.code inputOps)).thenDo
  (CounterLayout.lift (layout (by decide : 12≤18)) ResidueScan.program)).thenDo
  (.arith (Transfer.code keepOps))).thenDo (.ofCode (Counter.rewind 17))
def scanFee (n p : ℕ) := ResidueScan.fee n p+40*(n+p+1)

def hold (n d q p r flag : ℕ) (out : Word) (z : ℤ) : Data 18:=⟨z,(top (params n d q p r flag) out).reg,out⟩
theorem input_run (x : Input) (d q p : ℕ) (out : Word) (A : Word→Bool) (pos : 0<p) :
    Runs scanInput x A (hold x.1 d q p 0 1 out 0)
      (hold x.1 d q p (Sparse.scan p x.1 x.2 0) 0 out 0) (scanFee x.1 p) := by
  let n:=x.1
  let v:=Sparse.scan p n x.2 0
  let g:=params n d q p 0 n
  let s:=top (params n d q p 0 1) out
  let f:=fun a=>host (by decide : 12≤18) g (ResidueScan.store p a out)
  let e:=top (params n d q p v n) out
  have prep:=Transfer.executes inputOps s (by trivial)
  have initial : Transfer.output inputOps s=f 0:=by
    ext j
    · fin_cases j <;>simp +decide [inputOps,Transfer.output,Transfer.Op.after,s,f,g,params,top,host,layout,
        Placement.fill,WordSimulation.MultiTape.Placement.Layout.prefix,ResidueScan.store,ResidueScan.env,DNNF.Explicit.CounterBank.bank,Store.set,update]
    · rfl
  rw [initial] at prep
  have ptime : Transfer.cost inputOps s=(2*1+1)+(7*p+2+((7*p+2)+(1+(7*n+2+1)))):=rfl
  rw [ptime] at prep
  have rec_:=CounterLayout.run (ResidueScan.full p pos x out A) (layout (by decide : 12≤18)) (top g out).reg
  change Runs _ x A ⟨0,(f 0).reg,out⟩ ⟨(n:ℤ),(f v).reg,out⟩ _ at rec_
  have kept_:=Transfer.executes keepOps (f v) (by trivial)
  have saved : Transfer.output keepOps (f v)=e:=by
    ext j
    · fin_cases j <;>simp +decide [keepOps,Transfer.output,Transfer.Op.after,f,e,g,params,top,host,layout,
        Placement.fill,WordSimulation.MultiTape.Placement.Layout.prefix,ResidueScan.store,ResidueScan.env,DNNF.Explicit.CounterBank.bank,Store.set,update]
    · rfl
  rw [saved] at kept_
  have ktime : Transfer.cost keepOps (f v)=3*v+1+((2*p+1)+(2*(p-1)+1+1)):=rfl
  rw [ktime] at kept_
  let mid : Data 18:=⟨(n:ℤ),e.reg,out⟩
  have back:=rewind_end x A mid 17
  rw [show mid.regs 17=n from rfl] at back
  have end_ : rewound mid 17 n=hold n d q p v 0 out 0:=by
    have cursor : mid.cursor-(n:ℤ)=0:=by change (n:ℤ)-n=0;omega
    simp only [rewound,cursor,hold,Data.mk.injEq,true_and]
    refine ⟨?_,rfl⟩
    funext j;fin_cases j <;>first | rfl | exact Nat.sub_self n
  rw [end_] at back
  have ret : Runs (.ofCode (Counter.rewind 17)) x A mid (hold n d q p v 0 out 0) n:=⟨(0:Fin 1),back⟩
  have all_:=run_join (run_join (run_join (run_arith x A 0 prep) rec_) (run_arith x A (n:ℤ) kept_)) ret
  refine run_more all_ ?_
  have small : v<p:=by dsimp [v];rw [Sparse.scan_value p pos n x.2 0 pos];exact Nat.mod_lt _ pos
  change (2*1+1+(7*p+2+(7*p+2+(1+(7*n+2+1))))+1+ResidueScan.fee n p+1+
    (3*v+1+(2*p+1+(2*(p-1)+1+1)))+1+n)≤scanFee n p
  unfold scanFee;omega

end Paper7.CircuitLanguages.Preparation.PrimeStream
#print axioms Paper7.CircuitLanguages.Preparation.PrimeStream.input_run

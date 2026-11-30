import Paper7.DNNFOriginalPublicBankStep

namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Writer
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call Cell Cell.Hardware

def commitArgs : Fin 8→Expr 6:=![Packed.Hardware.relative 15 9,Packed.Hardware.relative 16 10,.shift 3 0,.shift 2 0,.shift 5 1,.literal 0,.literal 0,.literal 0]

theorem decoded (x y c d t a : ℕ) (out : List RecordSource.Sym) :
    loadedStore (parameters x y c d t a) commitArgs out=Packed.Writer.active (maxAddress t a) (maxAddress t a+(a+1)) d c (a+1) out:=by
  ext i
  · fin_cases i <;> simp [loadedStore,commitArgs,Packed.Hardware.relative,Expr.value,Expr.shift,Expr.literal,parameters,Packed.Writer.active,work_address] <;> omega
  · rfl

theorem shape : Packed.Hardware.fits commitArgs:=by intro i;fin_cases i <;> decide

def kernel:=Stmt.seq Packed.Hardware.generate (invoke (Packed.Writer.loop 1) commitArgs)
def price (t a : ℕ):=Packed.Hardware.cost t a+overhead 8 (Packed.Hardware.bound t a) 24+Packed.Writer.cost 1 (a+1) (Packed.Hardware.bound t a)

theorem step (slot carry t a : ℕ) (out : List RecordSource.Sym) (sep : slot+a+1≤carry) (end_ : carry+a+1≤t) :
    let cell:=fun out=>Cell.Hardware.bank (carry+1) (slot+1) carry slot t a out
    ∃n,n≤price t a ∧ Does kernel (cell out) n (cell (out++Compare.file (stepRows slot carry t a))) := by
  let x:=carry+1
  let y:=slot+1
  let p:=parameters x y carry slot t a
  let cap:=Packed.Hardware.bound t a
  let lo:=maxAddress t a
  let hi:=lo+(a+1)
  let os:=out++Compare.file (Packed.body_ x y carry slot t a)
  have xfit : x+a≤t:=by dsimp [x];omega
  have yfit : y+a≤t:=by dsimp [y];omega
  obtain ⟨u,hu,first⟩:=Packed.Hardware.emits x y carry slot t a out xfit yfit (by omega) (by omega)
  have lim : lo+(a+1)≤cap ∧ hi+(a+1)≤cap ∧ slot+(a+1)≤cap ∧ carry+(a+1)≤cap:=by
    dsimp [hi,lo,cap,Packed.Hardware.bound];rw [work_address];omega
  obtain ⟨v,hv,ran⟩:=Packed.Writer.generated lo hi slot carry 1 (a+1) cap os (by simpa using lim.1)
    (by simpa using lim.2.1) lim.2.2.1 lim.2.2.2
  let stop:=Packed.Writer.active (lo+(a+1)*1) (hi+(a+1)*1) (slot+(a+1)) (carry+(a+1)) 0 (os++Packed.Writer.file (copies slot carry t a))
  have local_ : Does (Packed.Writer.loop 1) (loadedStore p commitArgs os) v stop:=by rw [decoded];exact ran
  have bound (i : Fin 8) : stop.reg i≤cap:=by fin_cases i <;> simp [stop,Packed.Writer.active] <;> omega
  obtain ⟨r,hr,last⟩:=invocation (Packed.Writer.loop 1) commitArgs p os stop v cap 24 local_
    (Packed.Hardware.parents x y carry slot t a xfit yfit (by omega) (by omega)) bound shape
  have path:=Does.seq first last
  have out_ : os++Packed.Writer.file (copies slot carry t a)=out++Compare.file (stepRows slot carry t a):=by
    simp [os,stepRows,Packed.Writer.file,Compare.add_file,x,y,List.append_assoc]
  change Does kernel (Cell.Hardware.bank x y carry slot t a out) _ (Cell.Hardware.bank x y carry slot t a (os++Packed.Writer.file (copies slot carry t a))) at path
  rw [out_] at path
  exact ⟨_,by change u+r≤Packed.Hardware.cost t a+overhead 8 cap 24+Packed.Writer.cost 1 (a+1) cap;omega,path⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Writer
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Writer.step

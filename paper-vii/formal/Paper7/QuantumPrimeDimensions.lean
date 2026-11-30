import Paper7.QuantumKernelPrimeLocal
import Paper7.QuantumDoubledPostFile

/-! One D2 prime and the original gate/boundary/mask file are the only
inputs to the D1 caller. It measures the graph and chronological gate
count to produce all root dimensions and the local radix descriptor. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open QuantumKernelPrime QuantumKernelRequest QuantumLocalArchive QuantumGates QuantumFrontier QuantumCircuit
open NativeDfsControl.Files NativeIntegerPolynomial WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators Classical
structure Job where
  i:Source
  modulus:ℕ
def Job.file (h:Job):=pair (tally h.modulus) h.i.source
def radix (both:Bool) (i:Source):=if both then QuantumDoubledPolynomial.radix i.gs i.x i.z i.J else QuantumPolynomial.radius i.gs i.x i.z
def radiusT (both:Bool):Term 5:=
  let E:=Term.var 0;let V:=Term.var 1;let H:=Term.var 2;let t:=Term.var 3
  let age:=if both then ((Term.constant 2).times (t.plus (.constant 1))).plus (.constant 1) else t.plus (.constant 1)
  let n:=if both then V.plus H else V
  (((E.plus (n.times age)).plus (n.times (.constant 2))).plus (.constant 2))
def jetT:Term 5:=(.constant 1:Term 5).plus (((Term.var 1).plus (.var 2)).times ((Term.var 4).minus (.constant 2)))
def Job.env (j:Job) (s:Bool):Fin 5→ℕ:=![edges s j.i,lefts s j.i,rights s j.i,j.i.gs.length,j.modulus]
def original (s:Bool) (j:Job):Parameters:=
  ⟨radix s j.i+1,edges s j.i+1,1+(lefts s j.i+rights s j.i)*(j.modulus-2),j.modulus⟩
theorem counts (i:Source):QuantumDoubledPolynomial.edgeCount i.gs i.J=edges true i ∧
    QuantumDoubledPolynomial.nodeCount i.gs i.x i.z i.J=lefts true i+rights true i:=by
  exact ⟨(Fintype.card_congr (QuantumDoubledNames.edgeId i.gs i.J)).trans (Fintype.card_fin _),
    (Fintype.card_congr (QuantumDoubledOrdered.vertices i.gs i.x i.z i.J)).trans (Fintype.card_fin _)⟩
theorem formula (s:Bool) (e l r t q:ℕ):(radiusT s).eval ![e,l,r,t,q]=
    e+(if s then l+r else l)*(if s then 2*(t+1)+1 else t+1)+(if s then l+r else l)*2+2:=by
  cases s <;>simp only [radiusT,Term.times_value,Term.plus,Term.eval,Bin.eval,Matrix.cons_val,if_true,Bool.false_eq_true,if_false]
theorem uniform_bound (m v h:ℕ):digitBound m v 4 (fun _=>h)+1=m+v*h+v*2+2:=by
  have log_:Nat.clog 2 (max 2 4)=2:=Nat.clog_pow 2 2 (by decide)
  simp only [digitBound,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,log_]
theorem radius_ (s:Bool) (j:Job):(radiusT s).eval (j.env s)=(original s j).b:=by
  rw [Job.env,formula];cases s with
  | false=>
    change _=digitBound _ _ 4 (fun _=>j.i.gs.length+1)+1
    rw [uniform_bound];rfl
  | true=>
    change _=digitBound (QuantumDoubledPolynomial.edgeCount j.i.gs j.i.J) (QuantumDoubledPolynomial.nodeCount j.i.gs j.i.x j.i.z j.i.J) 4 (fun _=>QuantumDoubledPolynomial.localHeight j.i.gs)+1
    rw [uniform_bound,(counts j.i).1,(counts j.i).2];rfl
#print axioms radius_
end Paper7.QuantumPrimeRoot
end

import Paper7.WilliamsCertificateCompile
import Paper7.CircuitLanguageExactWidthEnumerateRun

namespace Paper7.WilliamsCertificate
open WilliamsHierarchy WilliamsTableau WordSimulation.MultiTape NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages CircuitEncoding
def width (A n:ℕ):ℕ:=(A*(n+1)+1)+(A*(n+1)+2)
def price (M d n N:ℕ):ℕ:=M*(n+N+1)^d

theorem mounted (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (f:Word→Word) (c:Batch.Compiler p A pos f)
    (D:Decider) (K e:ℕ) (rate:ℕ→ℕ) (S:ℕ→ℕ)
    (solve:∀(q:Batch),q.v.length=S q.x.length→
      let I:=q.instance_ A pos f;let w:=I.h+I.d
      let C:=ExactWidth.instance_ c.V (CircuitLanguages.Fields.word I.source) w
      ExactWidth.Decision D (CircuitLanguages.Fields.word (Code.write C)) (∃y:Fin w→Bool,C.eval y=true)
        (K*((Code.write C).length+1)^e*2^(rate w))):
    ∃V:Decider,∀q:Batch,q.v.length=S q.x.length→
      let I:=q.instance_ A pos f;let w:=width A q.x.length;let b:=price c.K c.e q.x.length q.v.length
      Exhaust.Actual V (CircuitLanguages.Fields.word q.file) (MainUniform.SparseLogic.truth (Valid (CircuitLanguages.Fields.word I.x) (I.history p)))
        (b+1+K*(b+1)^e*2^(rate w)+5):=by
  refine ⟨Exhaust.flip (call c.D c.o D),?_⟩;intro q len
  let I:=q.instance_ A pos f;let W:=I.h+I.d;let C:=ExactWidth.instance_ c.V (CircuitLanguages.Fields.word I.source) W
  let b:=price c.K c.e q.x.length q.v.length
  obtain ⟨file,size_,meaning⟩:=c.deploy q
  have run_:=ExactWidth.through file (solve q len) Iff.rfl
  let ok:=Valid (CircuitLanguages.Fields.word I.x) (I.history p)
  have iff_:(∃y:Fin W→Bool,C.eval y=true)↔¬ok:=not_not.symm.trans (not_congr meaning)
  let bad:=MainUniform.SparseLogic.truth (¬ok)
  have real_:Exhaust.Actual (call c.D c.o D) (CircuitLanguages.Fields.word q.file) bad (b+1+K*(b+1)^e*2^(rate W)):=by
    obtain ⟨t,cap,stop,val⟩:=run_
    have grow:=Nat.mul_le_mul_right (2^(rate W)) (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right size_ 1) e))
    refine ⟨t,cap.trans (Nat.add_le_add_left grow _),stop,?_⟩
    exact Bool.eq_iff_iff.mpr (val.trans (iff_.trans MainUniform.SparseLogic.yes.symm))
  have neg:=Exhaust.flipped _ _ bad _ real_
  have invert:(!bad)=MainUniform.SparseLogic.truth ok:=by
    classical
    by_cases good:ok <;>simp [bad,MainUniform.SparseLogic.truth,good]
  rw [invert] at neg;exact neg

def language (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (f:Word→Word) (S:ℕ→ℕ):Language:=fun x=>
  ∃g:Fin (S x.1)→Bool,let q:Batch:=⟨CircuitLanguages.Fields.bits x,List.ofFn g⟩
    let I:=q.instance_ A pos f
    Valid (CircuitLanguages.Fields.word I.x) (I.history p)

theorem deployed (p:WilliamsHierarchy.Program) (A:ℕ) (pos:0<A) (f:Word→Word) (S setup budget:ℕ→ℕ)
    (P:Decider) (o:Fin P.k) (ready:∀x:Word,∃t≤setup x.length,∃sp,FileCall.Returns P o (CircuitLanguages.Fields.word x)
      (CircuitLanguages.Fields.word (mark x (S x.length))) t sp)
    (V:Decider) (exec:∀q:Batch,q.v.length=S q.x.length→
      let I:=q.instance_ A pos f
      Exhaust.Actual V (CircuitLanguages.Fields.word q.file) (MainUniform.SparseLogic.truth (Valid (CircuitLanguages.Fields.word I.x) (I.history p))) (budget q.x.length)):
    NTIME (language p A pos f S) (fun n=>setup n+1+(2*S n+2+1)+budget n):=by
  let u:Pipeline:=⟨P,o,V⟩
  let ok:=fun (x v:Word)=>let I:=(Batch.mk x v).instance_ A pos f
    MainUniform.SparseLogic.truth (Valid (CircuitLanguages.Fields.word I.x) (I.history p))
  have run_:u.combined.Decides (fun x=>∃g:Fin (S x.1)→Bool,ok (CircuitLanguages.Fields.bits x) (List.ofFn g)=true)
      (fun n=>setup n+1+(2*S n+2+1)+budget n):=by
    apply general_stream u.combined S ok
    intro x;obtain ⟨t,limit,sp,prepared⟩:=ready x
    obtain ⟨s,_,go⟩:=u.runGuess x (suffix_ x) (S x.length) t sp prepared (budget x.length) (ok x) (fun v h=>exec ⟨x,v⟩ h)
    refine ⟨s,?_⟩;intro b;obtain ⟨j,cap,end_,reg⟩:=go b
    exact ⟨j,cap.trans (by omega),end_,reg⟩
  have eq_:(fun x:Input=>∃g:Fin (S x.1)→Bool,ok (CircuitLanguages.Fields.bits x) (List.ofFn g)=true)=language p A pos f S:=by
    funext x;apply propext;exact exists_congr (fun _=>MainUniform.SparseLogic.yes)
  exact ⟨u.combined,eq_ ▸ run_⟩
end Paper7.WilliamsCertificate
#print axioms Paper7.WilliamsCertificate.mounted
#print axioms Paper7.WilliamsCertificate.deployed

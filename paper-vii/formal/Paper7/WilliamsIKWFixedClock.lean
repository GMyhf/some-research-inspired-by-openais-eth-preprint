import Paper7.WilliamsIKWUniversal

/-! Fixed powers in the exponential clocks are preserved when a binary
nondeterministic stream feeds a true polynomial-time verifier. This allows
a single universal NEXP language to cover every degree-five exponential
simulation at the original input lengths. -/
noncomputable section
namespace Paper7.WilliamsIKW.Universal
open WilliamsHierarchy WilliamsCertificate CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers WordSimulation.MultiTape
def space (r n:ℕ):ℕ:=2^((n+1)^r)
def longer (r:ℕ) (V:ReductionLanguages.Verifier) (x:Input):Prop:=
  ∃g:Fin (space r x.1)→Bool,Accepts V.decider (CircuitLanguages.Fields.word (disk (CircuitLanguages.Fields.bits x) (List.ofFn g)))
theorem powered_fee (r:ℕ) (pos:0<r) (A d B e:ℕ):∃K:ℕ,∀n,
    A*(n+space r n+1)^d+1+(2*space r n+2+1)+B*(space r n+n+2)^e≤2^(K*(n+1)^r):=by
  obtain ⟨K,bound⟩:=exponentialCap A d B e
  refine ⟨2*K,?_⟩;intro n
  let t:=(n+1)^r
  have big:n+1≤t:=by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1≤r from pos)
  have clock:space r n≤2^(t+1):=Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ t)
  have both:n+space r n+1≤t+2^(t+1)+1:=by omega
  have more:space r n+n+2≤2^(t+1)+t+2:=by omega
  have price:=bound t
  have gate:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left both d)
  have end_:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left more e)
  have inc:K*(t+1)≤(2*K)*t:=by nlinarith only [Nat.mul_le_mul_left K (show 1≤t by omega)]
  exact (show _≤2^(K*(t+1)) by omega).trans (Nat.pow_le_pow_right Nat.zero_lt_two inc)
theorem longer_machine (r:ℕ) (pos:0<r) (V:ReductionLanguages.Verifier):
    ∃K:ℕ,∃p:WilliamsHierarchy.Program,p.Decides (longer r V) (fun n=>2^(K*(n+1)^r)):=by
  let S:=space r
  let bill:=fun w:Word=>w.length+S w.length
  have wide:N (id:Word→Word) (fun w=>(w.length+1)^r):=timesPower r (plus (copy id).length_.computes (const id 1))
  have tag:WorkTape.Priced bill (id:Word→Word) (fun w=>mark w (S w.length)):=
    mark_after (fun x=>Nat.le_add_right x.length _) (WorkTape.exponential id _ wide) (copy id).computes
  obtain ⟨D,o,A,e,pre⟩:=tag
  let pipe:Pipeline:=⟨D,o,V.decider⟩
  let value:=fun (x v:Word)=>MainUniform.SparseLogic.truth (Accepts V.decider (CircuitLanguages.Fields.word (disk x v)))
  let B:=V.coefficient*3^V.degree
  obtain ⟨K,limit⟩:=powered_fee r pos A e B V.degree
  have dec:pipe.combined.Decides (fun x:Input=>∃g:Fin (S x.1)→Bool,value (CircuitLanguages.Fields.bits x) (List.ofFn g)=true)
      (fun n=>2^(K*(n+1)^r)):=by
    apply general_stream;intro x
    obtain ⟨t,ht,ready⟩:=pre x
    let fee:=B*(S x.length+x.length+2)^V.degree
    have check (v:Word) (size_:v.length=S x.length):
        ∃j≤fee,let c:=run V.decider.machine (V.decider.initial (CircuitLanguages.Fields.word (disk x v))) j
          V.decider.stopped c ∧ c.register V.decider.accept=value x v:=by
      let y:=CircuitLanguages.Fields.word (disk x v)
      obtain ⟨j,clock,stop,ans⟩:=accepts_clock V.decider _ V.halts y
      have len:y.1+1≤3*(S x.length+x.length+2):=by
        change (v++false::(Files.pair x []).reverse).length+1≤_
        simp only [List.length_append,List.length_cons,List.length_reverse,NativeDfsLeaf.Product.pair_size,List.length_nil,Nat.add_zero,size_];omega
      have f:=clock.trans (Nat.mul_le_mul_left V.coefficient (Nat.pow_le_pow_left len V.degree))
      rw [mul_pow,←Nat.mul_assoc] at f
      exact ⟨j,f,stop,Bool.eq_iff_iff.mpr (ans.trans MainUniform.SparseLogic.yes.symm)⟩
    obtain ⟨s,_,go⟩:=pipe.runGuess x (suffix_ x) (S x.length) t _ ready fee (value x) check
    refine ⟨s,?_⟩;intro b;obtain ⟨j,bound,halt,yes⟩:=go b
    have cap:t≤A*(x.length+space r x.length+1)^e:=ht
    have max_:=limit x.length
    dsimp only [S,fee] at bound
    exact ⟨j,bound.trans (by omega),halt,yes⟩
  have same:(fun x:Input=>∃g:Fin (S x.1)→Bool,value (CircuitLanguages.Fields.bits x) (List.ofFn g)=true)=longer r V:=by
    funext x;apply propext;exact exists_congr (fun _=>MainUniform.SparseLogic.yes)
  exact ⟨K,pipe.combined,same ▸ dec⟩
theorem universal_six:∃L:Language,NEXP L ∧ ∀(p:WilliamsHierarchy.Program)(w:Word),
    let z:=Files.pair p.file w
    L (CircuitLanguages.Fields.word z)↔p.acceptsWithin (CircuitLanguages.Fields.word w) (space 6 z.length):=by
  obtain ⟨V,law⟩:=judge;obtain ⟨A,p,clock⟩:=longer_machine 6 (by decide) V
  refine ⟨longer 6 V,⟨A,6,p,clock⟩,?_⟩;intro p w
  let z:=Files.pair p.file w
  change (∃g:Fin (space 6 z.length)→Bool,Accepts V.decider (CircuitLanguages.Fields.word (disk
    (CircuitLanguages.Fields.bits (CircuitLanguages.Fields.word z)) (List.ofFn g)))) ↔
    ∃g:Fin (space 6 z.length)→Bool,p.accepts (CircuitLanguages.Fields.word w) (List.ofFn g)
  rw [CircuitLanguages.Fields.bits_word];exact exists_congr (fun g=>trial_iff V law p w (List.ofFn g))
end Paper7.WilliamsIKW.Universal
#print axioms Paper7.WilliamsIKW.Universal.longer_machine
#print axioms Paper7.WilliamsIKW.Universal.universal_six

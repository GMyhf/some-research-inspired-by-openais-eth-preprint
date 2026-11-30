import Paper7.WilliamsIKWHardSource

/-! An individual universal exponential-time nondeterministic language. Its
input is an actual finite machine description and a binary argument. The
trailing part of every padded projection stays in the original input order. -/
noncomputable section
namespace Paper7.WilliamsIKW.Universal
open WilliamsHierarchy WilliamsCertificate CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers WordSimulation.MultiTape
def target (u:Trial):Word:=Files.pair u.p.file u.input
def file (u:Trial):Word:=disk (target u) u.branch
theorem judge:∃V:ReductionLanguages.Verifier,∀u:Trial,
    Accepts V.decider (CircuitLanguages.Fields.word (file u))↔u.p.accepts (CircuitLanguages.Fields.word u.input) u.branch:=by
  let b:=fun u:Trial=>(⟨target u,u.branch⟩:Batch)
  have raw:Computes file Trial.raw:=by
    have x:Computes file target:=Batch.parsed.1.reindex b
    exact x.first.both (x.second.both (Batch.parsed.2.reindex b))
  have tape:=raw.then_ Trial.accepts.computes
  obtain ⟨V,law⟩:=WilliamsTableau.verifier_of_file (NativeValueOracle.Capped.totalize tape)
  exact ⟨V,fun u=>(law u).trans (iff_of_eq decide_eq_true_eq)⟩
def U (V:ReductionLanguages.Verifier) (x:Input):Prop:=
  ∃g:Fin (2^(x.1+1))→Bool,Accepts V.decider
    (CircuitLanguages.Fields.word (disk (CircuitLanguages.Fields.bits x) (List.ofFn g)))
theorem universal_ne (V:ReductionLanguages.Verifier):NE (U V):=by
  let S:=fun n:ℕ=>2^(n+1)
  let bill:=fun w:Word=>w.length+S w.length
  have wide:N (id:Word→Word) (fun w=>w.length+1):=plus (copy id).length_.computes (const id 1)
  have tag:WorkTape.Priced bill (id:Word→Word) (fun w=>mark w (S w.length)):=
    mark_after (fun x=>Nat.le_add_right x.length _) (WorkTape.exponential id _ wide) (copy id).computes
  obtain ⟨D,o,A,e,pre⟩:=tag
  let pipe:Pipeline:=⟨D,o,V.decider⟩
  let value:=fun (x v:Word)=>MainUniform.SparseLogic.truth (Accepts V.decider (CircuitLanguages.Fields.word (disk x v)))
  let B:=V.coefficient*3^V.degree
  obtain ⟨K,limit⟩:=exponentialCap A e B V.degree
  have dec:pipe.combined.Decides (fun x:Input=>∃g:Fin (S x.1)→Bool,value (CircuitLanguages.Fields.bits x) (List.ofFn g)=true)
      (fun n=>2^(K*(n+1))):=by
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
    have cap:t≤A*(x.length+2^(x.length+1)+1)^e:=ht
    have max_:=limit x.length
    dsimp only [S,fee] at bound
    exact ⟨j,bound.trans (by omega),halt,yes⟩
  have same:(fun x:Input=>∃g:Fin (S x.1)→Bool,value (CircuitLanguages.Fields.bits x) (List.ofFn g)=true)=U V:=by
    funext x;apply propext;exact exists_congr (fun _=>MainUniform.SparseLogic.yes)
  exact ⟨K,pipe.combined,same ▸ dec⟩
theorem trial_iff (V:ReductionLanguages.Verifier) (law:∀u:Trial,Accepts V.decider (CircuitLanguages.Fields.word (file u))↔
    u.p.accepts (CircuitLanguages.Fields.word u.input) u.branch) (p:WilliamsHierarchy.Program) (w b:Word):
    Accepts V.decider (CircuitLanguages.Fields.word (disk (Files.pair p.file w) b))↔p.accepts (CircuitLanguages.Fields.word w) b:=by
  exact law {toStart:={p:=p,input:=w},branch:=b}
theorem complete_universal:∃L:Language,NE L ∧ ∀(p:WilliamsHierarchy.Program)(w:Word),
    let z:=Files.pair p.file w
    L (CircuitLanguages.Fields.word z)↔p.acceptsWithin (CircuitLanguages.Fields.word w) (2^(z.length+1)):=by
  obtain ⟨V,law⟩:=judge;refine ⟨U V,universal_ne V,?_⟩;intro p w
  let z:=Files.pair p.file w
  change (∃g:Fin (2^(z.length+1))→Bool,Accepts V.decider (CircuitLanguages.Fields.word (disk
    (CircuitLanguages.Fields.bits (CircuitLanguages.Fields.word z)) (List.ofFn g)))) ↔
    ∃g:Fin (2^(z.length+1))→Bool,p.accepts (CircuitLanguages.Fields.word w) (List.ofFn g)
  rw [CircuitLanguages.Fields.bits_word]
  exact exists_congr (fun g=>trial_iff V law p w (List.ofFn g))
end Paper7.WilliamsIKW.Universal
#print axioms Paper7.WilliamsIKW.Universal.complete_universal

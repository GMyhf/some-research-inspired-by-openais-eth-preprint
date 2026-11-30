import Paper7.WilliamsLexValidity
import Paper7.WilliamsLexRun

noncomputable section
namespace Paper7.WilliamsLex
open WilliamsHierarchy WilliamsTableau NativeDfsControl NativeDfsControl.Files
open MainUniform.SparseLogic CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitWilliams.LexPrefix
def acceptable (p:WilliamsHierarchy.Program) (I:Instance) (v:Word):Prop:=
  ∃f:Fin (capacity p I)→Bool,List.ofFn f=v ∧ Valid (CircuitLanguages.Fields.word I.x)
    (decodeTable I.time_room (fun y=>f ⟨FiniteThreshold.number y,FiniteThreshold.number_lt y⟩))
def oracle (V:ReductionLanguages.Verifier) (r:Word):Bool:=
  truth (∃y:Fin (r.length+1)→Bool,Accepts V.decider (ReductionLanguages.pair (CircuitLanguages.Fields.word r) y))
theorem oracle_np (V:ReductionLanguages.Verifier):ReductionLanguages.NP (fun x=>oracle V (List.ofFn x.2)=true):=by
  refine ⟨V,1,1,?_⟩;intro x;change truth _=true ↔ _;rw [yes]
  have src:CircuitLanguages.Fields.word (List.ofFn x.2)=x:=CircuitLanguages.Fields.word_bits x
  rw [src]
  let P:=fun n:ℕ=>∃y:Fin n→Bool,Accepts V.decider (ReductionLanguages.pair x y)
  apply Iff.of_eq (congrArg P _)
  simp only [List.length_ofFn,pow_one,one_mul]
theorem vector (w:Word) (n:ℕ) (eq_:w.length=n):∃v:Fin n→Bool,List.ofFn v=w:=by
  subst n;exact ⟨w.get,List.ofFn_get _⟩
theorem pack (p:WilliamsHierarchy.Program) (I:Instance) (pre extra:Word) (u:Fin (capacity p I)→Bool)
    {m:ℕ} (y:Fin m→Bool) (eq_:List.ofFn u++extra=List.ofFn y):
    let q:Evidence p:=⟨I,u,pre,extra⟩
    CircuitLanguages.Fields.word q.file=ReductionLanguages.pair (CircuitLanguages.Fields.word q.req) y:=by
  dsimp only;rw [Evidence.file,eq_];exact ShortWitness.pair_data _ _
theorem viability (p:WilliamsHierarchy.Program):
    ∃V:ReductionLanguages.Verifier,∀(I:Instance)(pre:Word),
      oracle V (header (capacity p I) I.exponent I.x++pre)=true↔Viable (acceptable p I) (capacity p I) pre:=by
  obtain ⟨V,law⟩:=Evidence.verifier p;refine ⟨V,?_⟩;intro I pre
  let N:=capacity p I
  let r:=header N I.exponent I.x++pre
  have room:N≤r.length+1:=by
    dsimp only [r];rw [body];simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
  change oracle V r=true↔_;unfold oracle;rw [yes]
  constructor
  · rintro ⟨y,ok⟩
    let u:=List.ofFn y
    obtain ⟨f,eq_⟩:=vector (u.take N) N (by rw [List.length_take,show u.length=r.length+1 from List.length_ofFn,min_eq_left room])
    let extra:=u.drop N
    have full:List.ofFn f++extra=List.ofFn y:=by rw [eq_];exact List.take_append_drop .. 
    let q:Evidence p:=⟨I,f,pre,extra⟩
    have src:=pack p I pre extra f y full
    obtain ⟨agree_,valid⟩:=(law q).mp (src ▸ ok)
    change (List.ofFn f).take pre.length=pre at agree_
    have written:pre++(List.ofFn f).drop pre.length=List.ofFn f:=by
      calc pre++_=(List.ofFn f).take pre.length++(List.ofFn f).drop pre.length:=congrArg (·++_) agree_.symm
           _=_:=List.take_append_drop ..
    refine ⟨(List.ofFn f).drop pre.length,?_,f,written.symm,valid⟩
    simpa only [List.length_append,List.length_ofFn] using congrArg List.length written
  · rintro ⟨suffix,len,f,eq_,valid⟩
    let extra:=List.replicate (r.length+1-N) false
    obtain ⟨y,full⟩:=vector (List.ofFn f++extra) (r.length+1) (by simp only [List.length_append,List.length_ofFn,extra,List.length_replicate];omega)
    let q:Evidence p:=⟨I,f,pre,extra⟩
    have src:=pack p I pre extra f y full.symm
    refine ⟨y,src ▸ (law q).mpr ⟨?_,valid⟩⟩
    change (List.ofFn f).take pre.length=pre
    rw [eq_,List.take_left]
end Paper7.WilliamsLex
#print axioms Paper7.WilliamsLex.viability

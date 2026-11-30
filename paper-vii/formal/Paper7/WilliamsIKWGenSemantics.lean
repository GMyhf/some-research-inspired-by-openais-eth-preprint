import Paper7.WilliamsIKWGenRows

noncomputable section
namespace Paper7.WilliamsIKW.Generator
open CircuitLanguages ReductionLanguages WilliamsHierarchy NativeDfsControl NativeDfsControl.Files
open MainUniform MainUniform.Numbers MainUniform.SumDispatch MainUniform.SparseLogic
open WilliamsTableau
namespace Guess
variable {p:WilliamsHierarchy.Program} {A k:ℕ} {S:Shape}
def function (g:Guess p A k S):Extension.Table g.m:=fun x=>g.table ((Residues.cubeEnum _).symm x)
theorem generated (z:Seed (p:=p) (A:=A) (k:=k) (S:=S)):
    letI:Fact z.1.h.Q.Prime:=⟨z.1.h.prime_Q⟩
    transcript z=NW.responses (Setting.row p A k S z.1.h z.1.r.budget) (Extension.value z.1.function)
      (Setting.sampleSeed p A z.1.h z.2):=by
  letI:Fact z.1.h.Q.Prime:=⟨z.1.h.prime_Q⟩
  funext r;apply Fin.ext
  let v:=fun j=>Sampling.project (Setting.row p A k S z.1.h z.1.r.budget r) (Setting.sampleSeed p A z.1.h z.2) j
  have same:value (⟨z,r⟩:Round)=fun j=>(v j).val:=funext (fun j=>Setting.symbol_value ..)
  change Residues.valueN z.1.h.Q z.1.table (value ⟨z,r⟩)=(Extension.value z.1.function v).val
  rw [same];exact Residues.extension_eq .. 
variable (p A k S)
theorem question_file:Computes (SF p A k S) (fun z=>WilliamsIKW.file S z.1.r.target z.1.h.Q z.1.proof_ (transcript z)):=by
  let base:=baseSeed p A k S
  have x:=base.then_ ((input p A k S).reindex Sigma.fst)
  have q:=base.then_ ((q_ p A k S).reindex Sigma.fst)
  have pr:=base.then_ ((proof_file p A k S).reindex Sigma.fst)
  exact x.both (q.both (pr.both (challenge p A k S)))
theorem all_seeds (D:ReductionLanguages.Verifier):Test (F p A k S) (fun g=>∀i:Fin (size g),
    accepted S D g.r.target g.h.Q g.proof_ (transcript ⟨g,i⟩)):=by
  let pred:=fun (g:Guess p A k S) (i:Fin (size g))=>accepted S D g.r.target g.h.Q g.proof_ (transcript ⟨g,i⟩)
  have check:Test (SF p A k S) (fun z=>pred z.1 z.2):=verified D (question_file p A k S)
  exact all (s:=F p A k S) (seed_size p A k S) pred check
def good (pos:0<A) (V D:ReductionLanguages.Verifier) (g:Guess p A k S):Prop:=
  Accepts V.decider (Fields.word (WilliamsIKW.sample p A pos g.h.u g.table).file) ∧
    ∀i:Fin (size g),accepted S D g.r.target g.h.Q g.proof_ (transcript ⟨g,i⟩)
theorem judge (pos:0<A) (V D:ReductionLanguages.Verifier):∃U:ReductionLanguages.Verifier,∀g:Guess p A k S,
    Accepts U.decider (Fields.word g.file)↔good p A k S pos V D g:=by
  have test:Test (F p A k S) (good p A k S pos V D):=
    and_ (verified V (hard_file p A k S pos)) (all_seeds p A k S D)
  obtain ⟨U,law⟩:=WilliamsTableau.verifier_of_file (NativeValueOracle.Capped.totalize test)
  exact ⟨U,fun g=>(law g).trans yes⟩
end Guess
end Paper7.WilliamsIKW.Generator
#print axioms Paper7.WilliamsIKW.Generator.Guess.judge
#print axioms Paper7.WilliamsIKW.Generator.Guess.generated

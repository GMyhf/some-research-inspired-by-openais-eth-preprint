import Paper7.WilliamsHierarchyInterpreter
import Paper7.MainUniformSparseLogic
import Paper7.MainUniformRowArgumentFile

/-! The delayed diagonal compares successive padded inputs for a
machine read from the input. At the last position it enumerates and
rejects all branches of the first input. Both alternatives run on a
single polynomial-time verifier with the exponentially long choice file. -/
noncomputable section
namespace Paper7.WilliamsHierarchy
open WordSimulation.MultiTape CircuitRace MainUniform MainUniform.Numbers MainUniform.SumDispatch
open NativeDfsControl NativeDfsControl.Files NativeValueOracle.Capped CircuitEncoding CircuitLanguages
structure Track where
  p : Program
  padding : Word
namespace Track
def stem (c:Track):Word:=pair c.p.file c.padding
def word (c:Track) (j:ℕ):Word:=pair c.stem (List.replicate j false)
def home (c:Track):Word:=c.word 0
def end_ (c:Track):ℕ:=2^c.home.length
theorem length (c:Track) (j:ℕ):(c.word j).length=c.home.length+j:=by
  simp only [word,home,NativeDfsLeaf.Product.pair_size,List.length_replicate];omega
theorem successor (c:Track) (j:ℕ):c.word (j+1)=c.word j++[false]:=by
  simp only [word,pair,CircuitLanguages.Relativized.Counter.Tagged.pairWord,List.replicate_add,List.replicate_one,List.append_assoc]
end Track
def Filled (c:Track) (j:ℕ) (v:Word):Prop:=v.length=2^((c.word j).length+1)
structure Check where
  track : Track
  j : ℕ
  choices : Word
  filled : Filled track j choices
namespace Check
def x (u:Check):Word:=u.track.word u.j
def file (u:Check):Word:=pair u.x u.choices
def t (u:Check):ℕ:=2^u.j
def nextTrial (u:Check):Trial:=⟨⟨u.track.p,u.track.word (u.j+1)⟩,u.choices⟩
def saved (u:Check):Bool:=decide (u.track.p.acceptsWithin (Fields.word u.track.home) u.j)
def answer (u:Check):Bool:=if u.j=u.track.end_ then !u.saved else decide (u.track.p.accepts (Fields.word (u.track.word (u.j+1))) u.choices)
theorem current:Computes file x:=(copy file).computes.first
theorem program:Computes file (fun u=>u.track.p.file):=current.first.first
theorem home_:Computes file (fun u=>u.track.home):=current.first.both (constant file []).computes
theorem width:N file Check.j:=by
  apply ((copy file).first.second.length_).computes.congr;intro u;rw [List.length_replicate]
theorem step_:Computes file (fun u=>[decide (u.track.p.accepts (Fields.word (u.track.word (u.j+1))) u.choices)]):=by
  have input_:Computes file (fun u:Check=>u.track.word (u.j+1)):=(current.append (constant file [false]).computes).congr (fun u=>(u.track.successor _).symm)
  have req:Computes file (Trial.raw∘nextTrial):=program.both (input_.both (copy file).computes.second)
  exact req.then_ (Trial.accepts.computes.reindex nextTrial)
theorem size_:N file (fun u=>u.t):=by
  apply TupleWords.Grid.power file (fun _=>2) Check.j (fun u=>u.choices.length) (fun _=>Nat.zero_lt_two) _ (const file 2) width (copy file).second.length_.computes
  intro u;dsimp only;rw [show u.choices.length=2^((u.track.word u.j).length+1) from u.filled,u.track.length];exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
theorem ending:N file (fun u=>u.track.end_):=by
  apply TupleWords.Grid.power file (fun _=>2) (fun u=>u.track.home.length) (fun u=>u.choices.length) (fun _=>Nat.zero_lt_two) _ (const file 2) (totalize home_).length_.computes (copy file).second.length_.computes
  intro u;dsimp only;rw [show u.choices.length=2^((u.track.word u.j).length+1) from u.filled,u.track.length];exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
abbrev Branch:=Item t
def src:=key file (n:=t)
def trial (z:Branch):Trial:=⟨⟨z.1.track.p,z.1.track.home⟩,Code.field z.1.j z.2.val⟩
theorem path:Computes src (fun z:Branch=>[decide (z.1.track.p.accepts (Fields.word z.1.track.home) (Code.field z.1.j z.2.val))]):=by
  have top:Computes src (file∘Sigma.fst):=(copy src).computes.first
  have bits:=RowArgument.Query.field_bits src (Check.j∘Sigma.fst) (fun z:Branch=>z.2.val) (fun z=>z.2.isLt)
    (top.then_ (width.reindex Sigma.fst)) (copy src).computes.second
  have req:Computes src (Trial.raw∘trial):=(top.then_ (program.reindex Sigma.fst)).both ((top.then_ (home_.reindex Sigma.fst)).both bits)
  exact req.then_ (Trial.accepts.computes.reindex trial)
theorem all_ (u:Check):
    (∃i:Fin u.t,u.track.p.accepts (Fields.word u.track.home) (Code.field u.j i.val))↔u.track.p.acceptsWithin (Fields.word u.track.home) u.j:=by
  constructor
  · rintro ⟨i,h⟩;exact ⟨FiniteThreshold.digits _ _,h⟩
  · rintro ⟨f,h⟩;let i:Fin u.t:=⟨FiniteThreshold.number f,FiniteThreshold.number_lt f⟩
    have e:FiniteThreshold.digits u.j i.val=f:=FiniteThreshold.number_injective _ (FiniteThreshold.number_digits _ _ i.isLt)
    exact ⟨i,by rwa [Code.field,e]⟩
theorem last_:Computes file (fun u=>[u.saved]):=by
  let pred:=fun (u:Check) (i:Fin u.t)=>u.track.p.accepts (Fields.word u.track.home) (Code.field u.j i.val)
  have test:SparseLogic.Test src (fun z:Branch=>pred z.1 z.2):=by
    apply path.congr;intro z;apply congrArg (fun b:Bool=>[b]);apply Bool.eq_iff_iff.mpr;simp [SparseLogic.truth,pred]
  apply (SparseLogic.exists_ size_ pred test).congr
  intro u;apply congrArg (fun b:Bool=>[b]);apply Bool.eq_iff_iff.mpr
  simp only [SparseLogic.yes,saved,decide_eq_true_eq];exact u.all_
theorem compiled:Prints file (fun u=>[u.answer]):=by
  have inv:=Loops.choose last_ (constant file [false]).computes (constant file [true]).computes
  apply totalize ((Loops.choose (equals width ending) inv step_).congr _)
  intro u;change (if decide (u.j=u.track.end_) then (if u.saved then [false] else [true]) else _ )=[u.answer]
  by_cases e:u.j=u.track.end_ <;>cases b:u.saved <;>simp [answer,e,b]
end Check
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.Check.compiled

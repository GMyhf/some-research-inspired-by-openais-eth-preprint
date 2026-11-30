import Paper7.DegreeThreeExactVerifier
import Paper7.DegreeThreeInitialFile
import Paper7.DegreeThreeSequenceLoop

/-! The actual source is the original exact-one owner table. Every
request refers to a fixed numeric variable or clause signal label. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Compiler
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages
open scoped Classical
abbrev Input:=ExactVerifier.Target
def raw (p:Input):Word:=p.raw

def request (p:Input) (i:Fin (p.m*3)):Wired.Pair (Fin (Initial.L p.n p.m)):=
  let q:=finProdFinEquiv.symm i
  ⟨(Initial.labelIds p.n p.m (.inl (p.T.owner q.1 q.2)),Initial.labelIds p.n p.m (.inr q)),by
    intro eq
    have bad:Sum.inl (p.T.owner q.1 q.2)=Sum.inr q:=(Initial.labelIds p.n p.m).injective eq
    cases bad⟩

def initial (p:Input):Sequence.State:=
  ⟨Initial.record p.n p.m,Initial.sound p.n p.m,List.ofFn (request p)⟩

def chunk {l:ℕ} (p:Wired.Pair (Fin l)):Word:=
  pair (pair (tally p.val.1.val) (tally p.val.2.val)) []

theorem requests_flat {l:ℕ} (ps:List (Wired.Pair (Fin l))):
    Sequence.requests ps=(ps.map chunk).flatten:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    simp only [Sequence.requests,List.map_cons,List.flatten_cons,ih,chunk]
    change Fields.unary _++(_++_) =
      (Fields.unary _++(_++[]))++_
    simp only [List.append_nil,List.append_assoc]

end Paper7.DegreeThreeHamiltonian.Compiler
#print axioms Paper7.DegreeThreeHamiltonian.Compiler.requests_flat

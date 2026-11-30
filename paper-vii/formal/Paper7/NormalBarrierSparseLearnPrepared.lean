import Paper7.NormalBarrierSparseLearnInputSpan
import Paper7.NormalBarrierSparseLearnAccess

noncomputable section
namespace Paper7.NormalBarrier.SparseLearner.Loader
open CircuitEncoding LowWeight LowWeight.Physical NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Original where
 w:ℕ
 C:Circuit (Fin w)
 t:ℕ
def pending (p:Original):=pair (tally p.t) (envelope p.C p.t)
def start (p:Original):Case:=⟨p.w,p.C,SparsePhysical.radius p.w p.t,firstCursor p.w p.t⟩
theorem prepared:Prints pending (fun p=>state (start p)):=by
  have src:=copy pending
  have amount:Prints pending (fun p=>tally p.t):=src.first
  have source_:Prints pending (fun p=>info p.C p.t):=src.second.second
  have w:Prints pending (fun p=>tally p.w):=source_.first
  have k:Prints pending (fun p=>tally (SparsePhysical.radius p.w p.t)):=source_.second.first
  have numeral (j:Fin 5):Prints pending (fun p=>tally (numbers (start p) j)):=by
    fin_cases j
    · exact w
    · exact k
    · exact amount
    · exact constant pending []
    · exact constant pending []
  have empty:=empty_mask Original.w w
  exact assemble ⟨numeral,constant pending [true],constant pending [false],source_.second.second,empty,empty,constant pending []⟩

end Paper7.NormalBarrier.SparseLearner.Loader
#print axioms Paper7.NormalBarrier.SparseLearner.Loader.prepared

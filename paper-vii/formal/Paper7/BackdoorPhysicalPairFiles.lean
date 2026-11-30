import Paper7.CircuitOracleCompactPairGrid
import Paper7.AlgebraPermissionExposedPairFilter
import Paper7.QuadraticVerifierPhysicalRelayPrinter

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafFile
open NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open PermissionExposedPairStream

def pairs (m:ℤ→Bool) (a:ℕ):ℕ→List Pair_
  | 0=>[]
  | j+1=>(m a,m (a+1:ℕ))::pairs m (a+2) j
theorem pair_length (m:ℤ→Bool) (a n:ℕ):(pairs m a n).length=n:=by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>simp only [pairs,List.length_cons,ih]
theorem pair_view (m:ℤ→Bool) (a n:ℕ):view m a (raw (pairs m a n)).length=raw (pairs m a n):=by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>
    let tail_:=raw (pairs m (a+2) n)
    change view m a (tail_.length+1+1)=m a::m (a+1:ℕ)::tail_
    rw [view,view];exact congrArg (List.cons (m a)) (congrArg (List.cons (m (a+1:ℕ))) (ih (a+2)))

theorem selected_sites (R H:Term k) (f:Formula (k+3)) (v:Fin k→ℕ):
    (PairGrid.selection R H f).pairs v=sites ((PairGrid.base R H f).eval v) ((R.times H).eval v):=by
  unfold PairGrid.selection FamilyFile.Selection.pairs sites;apply List.map_congr_left;intro j _
  change ( (PairGrid.cell (PairGrid.base R H f).up (.var (Fin.last k)) 0).eval (extend v j),
    (PairGrid.cell (PairGrid.base R H f).up (.var (Fin.last k)) 1).eval (extend v j))=_
  simp only [PairGrid.cell,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,extend,Fin.lastCases_last,Nat.add_zero]
  rw [Nat.mul_comm j 2]

theorem pair_file (hk:k≤252) (F:Family k) (R H:Term k) (shape:Formula (k+3)):
    ∃D:Decider,∃o:Fin D.k,∃g:Input→Input,∃C e:ℕ,PrintsWithin D o g (fun n=>C*(n+1)^e) ∧
      ∀v xs,g (RawFamily.binarySource hk v xs)=Fields.word (FamilyFile.result F (PairGrid.selection R H shape) v (memory xs)):=by
  let A:=PairGrid.base R H shape;let length:=R.times H
  obtain ⟨D,o,g,C,e,run_,data_⟩:=PermissionExposedPairFilter.selected_file F hk A length
  refine ⟨D,o,g,C,e,run_,?_⟩;intro v xs;let m:=rows 0 (memory xs) (F.rows v);let ps:=pairs m (A.eval v) (length.eval v)
  have size_:ps.length=length.eval v:=pair_length ..
  have bits:=data_ v xs ps size_ (pair_view ..)
  have field:=PermissionExposedPairStream.printed m (A.eval v) ps (pair_view ..)
  rw [size_] at field
  have desired:Fields.bits (g (RawFamily.binarySource hk v xs))=FamilyFile.result F (PairGrid.selection R H shape) v (memory xs):=by
    rw [bits,FamilyFile.result,selected_sites];exact field.symm
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word desired)

end Paper7.QuadraticVerifier.BackdoorCount.LeafFile
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafFile.pair_file

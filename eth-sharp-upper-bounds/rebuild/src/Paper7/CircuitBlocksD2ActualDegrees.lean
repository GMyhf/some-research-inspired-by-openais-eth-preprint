import Paper7.NativeDfsRootFrame
import Paper7.NativeDfsBareGraphPayload
import Paper7.NativeGraphScoreSweep
import Paper7.NativeDfsFileTerms

noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsControl.Files NativeDfsNetwork.BareGraph
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators
def freq (f:Fin n→Fin h) (c:ℕ):=(Finset.univ.filter (fun j:Fin n=>(f j).val=c)).card
def peak (f:Fin n→Fin h):=Finset.univ.sup (fun i:Fin h=>freq f i.val)
def degree (g:Data):=max 1 (max (peak g.x) (peak g.y))
theorem freq_le (f:Fin n→Fin h) (c:ℕ):freq f c≤n:=(Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
theorem peak_le (f:Fin n→Fin h):peak f≤n:=Finset.sup_le (fun i _=>freq_le f i.val)
theorem room (g:Data):0<degree g ∧ degree g≤max 1 g.E:=by
  refine ⟨(by dsimp [degree];omega),max_le_max_left _ (max_le (peak_le _) (peak_le _))⟩
theorem extent (f:Fin n→Fin h) (j:Fin h):freq f j.val≤peak f:=Finset.le_sup (f:=fun i:Fin h=>freq f i.val) (Finset.mem_univ j)
theorem reaches (g:Data) (j:ℕ):j+1<degree g ↔ (∃i:Fin g.V,j+1<freq g.x i.val) ∨ (∃i:Fin g.H,j+1<freq g.y i.val):=by
  simp [degree,peak,Finset.lt_sup_iff]
theorem rank_freq (f:Fin n→Fin h) (c:ℕ) (flag:ℕ→Bool) (point:∀i:Fin n,flag i.val=decide ((f i).val=c)):
    PermissionExposedCompactRank.rank flag n=freq f c:=by
  change PermissionExposedCountShift.count flag n=_
  rw [PermissionExposedCountShift.count_sum,freq,Finset.card_filter]
  apply Finset.sum_congr rfl;intro i _;by_cases yes:(f i).val=c <;> simp [point i,yes]
def dims (g:Data):=NativeGraphMeasure.widths g.E g.V g.H 0
def real (g:Data):=Fields.bits (RawFamily.binarySource (by decide:7≤252) (dims g) g.raw)
def naked (g:Data):=Fields.bits (RawFamily.binarySource (by decide:4≤252) (NativeGraphMeasure.values g.E g.V g.H 0) g.raw)
theorem measure:Prints naked real:=by
  obtain ⟨D,o,f,A,e,run_,got⟩:=NativeGraphMeasure.output
  apply (copy naked).raw run_;intro g
  change Fields.bits (f (RawFamily.binarySource (by decide:4≤252) (NativeGraphMeasure.values g.E g.V g.H 0) g.raw))=_
  have full:=got g.E g.V g.H 0 g.x g.y g.Y g.X (by change 1≤g.E+1;omega)
  exact congrArg Fields.bits full

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.reaches
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.measure

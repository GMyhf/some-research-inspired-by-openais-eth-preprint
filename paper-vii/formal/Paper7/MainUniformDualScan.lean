import Paper7.MainUniformScanTests
import Paper7.MainUniformWorkTape

/-! Two ordinary passes over the actual local masks. The representative pass
ignores forced bits; the accumulation pass records the restricted fiber. -/
noncomputable section
namespace Paper7.MainUniform.ScanTests.Group
open NativeDfsControl NativeDfsControl.Files Numbers Labels ScanLayout FilterRank ScanEntries
open MeasurementFiles Characters MeasurementVector Scope MainMeasurements MainGroups MainScan WorkTape
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def firstTable (p:Group):Word:=List.ofFn p.hit
def secondTable (p:Group):Word:=List.ofFn p.eligible
def winner (p:Group):Option (Fin p.total):=(List.finRange p.total).find? p.hit
def answer (p:Group):Word:=pair (tally (firstCode p.hit)) (pair p.firstTable p.secondTable)
def bill (p:Group):ℕ:=p.input.length+p.total

theorem both_flags:Computes src (fun z=>[z.1.eligible z.2]):=by
  apply (Loops.choose hits fixing (constant src [false]).computes).congr;intro z;dsimp only [eligible]
  cases z.1.hit z.2 <;>rfl

theorem first_file:Computes padded firstTable:=physical_bits padded total Group.hit (fun p=>Nat.two_pow_pos p.h) (copy padded).computes.first hits
theorem second_file:Computes padded secondTable:=physical_bits padded total Group.eligible (fun p=>Nat.two_pow_pos p.h) (copy padded).computes.first both_flags
theorem from_work:Computes padded answer:=by
  have first_:=FilterRank.first_ padded total Group.hit (fun p=>Nat.two_pow_pos p.h) (copy padded).computes.first first_file
  exact first_.both (first_file.both second_file)
theorem ordinary:Priced bill input answer:=by
  have printed:=exponential input h height
  have saved:=preserve printed (fun p=>Nat.le_add_right ..)
  exact read_after saved (fun p=>Nat.le_add_right ..) from_work

def matrix (p:Group) (x:Finset (Fin p.h)):=let L:=layout p.c p.lo p.k p.t;measure L.C L.D L.norm p.g x
abbrev columns (p:Group):=p.c.copies*(badIDs p.c p.lo p.k).card

theorem measured (p:Group) (y:Fin p.columns→MainMeasurements.Bounded p.c.Size) (source_:p.target=encodeVector p.c.Size p.columns y)
    (i:Fin p.total):p.hit i=decide (p.matrix (p.assignment i)=y):=by
  change decide (encodeVector p.c.Size p.columns (p.matrix (p.assignment i))=p.target)=_
  simp only [source_,(injective p.c.Size p.columns).eq_iff]

theorem first_pass (p:Group) (y:Fin p.columns→MainMeasurements.Bounded p.c.Size) (source_:p.target=encodeVector p.c.Size p.columns y):
    p.winner.map p.assignment=(search (fun x=>decide (p.matrix x=y)) (enumeration p.h).rows).1:=by
  rw [search_result];change _=((List.finRange p.total).map p.assignment).find? _
  rw [List.find?_map];unfold winner
  congr 2;funext i;exact p.measured y source_ i

theorem second_pass (p:Group) (y:Fin p.columns→MainMeasurements.Bounded p.c.Size) (source_:p.target=encodeVector p.c.Size p.columns y) (i:Fin p.total):
    p.secondTable[i.val]?=some true↔p.matrix (p.assignment i)=y ∧ p.assignment i∈fixed (layout p.c p.lo p.k p.t) p.E p.g:=by
  have small:i.val<p.secondTable.length:=by simpa only [secondTable,List.length_ofFn] using i.isLt
  rw [List.getElem?_eq_getElem small];simp only [secondTable,List.getElem_ofFn,Option.some.injEq,eligible,Bool.and_eq_true,
    p.measured y source_ i,fixed_,decide_eq_true_eq]

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p:Group,
    let P:=A*(p.input.length+2^p.h+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word p.input) (Fields.word p.answer) t P ∧
    (firstCode p.hit=p.winner.elim 0 (fun i=>i.val+1)) ∧
    ∀y:Fin p.columns→MainMeasurements.Bounded p.c.Size,p.target=encodeVector p.c.Size p.columns y→
      p.winner.map p.assignment=(search (fun x=>decide (p.matrix x=y)) (enumeration p.h).rows).1 ∧
      ∀i:Fin p.total,p.secondTable[i.val]?=some true↔p.matrix (p.assignment i)=y ∧ p.assignment i∈fixed (layout p.c p.lo p.k p.t) p.E p.g:=by
  obtain ⟨D,o,A,e,go⟩:=ordinary;refine ⟨D,o,A,e,?_⟩;intro p;obtain ⟨t,ht,ok⟩:=go p
  exact ⟨t,ht,ok,rfl,fun y h=>⟨p.first_pass y h,p.second_pass y h⟩⟩
end Paper7.MainUniform.ScanTests.Group
#print axioms Paper7.MainUniform.ScanTests.Group.original

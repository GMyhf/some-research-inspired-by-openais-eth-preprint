import Paper7.AlgebraPermissionExposedEnvelopeFile
import Paper7.AlgebraPermissionExposedEnvelopeBudget
import Paper7.AlgebraPermissionExposedSeatNames

/-! Two fixed ordinary transducers implement the nonadaptive U2 word
reduction. All queries, true return words, original occurrence and
variable counts, and original-source bit clocks refer to one CNF. -/
namespace Paper7.PermissionExposedNativeReduction
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedNamedIncidence PermissionExposedGeometry
  PermissionTransferRank PermissionTransferTables NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
  CircuitLanguages Preparation ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {n:ℕ} (F:CNF (Fin n)) (small:∀x,Fintype.card (Fiber F x)≤3) (three:∀c∈F,c.length≤3)
local notation "h" => Fintype.card (Position F)
noncomputable def returned (full:Sample h→Bool) (j p P dt:ℕ):=PermissionExposedEnvelopeFields.wrap F
  (PermissionExposedEnvelopeCore.tail F (geometry F small three) full j p P dt)

theorem number:(PermissionExposedNativeQueries.list_ F small three).length=
    if h=0 ∨ []∈F then 0 else (h+1)^3:=by
  rw [←PermissionExposedNativeQueries.whole,←PermissionDiagonalOrder.measured,PermissionExposedDoubleWire.number,PermissionTransferSolver.nrows]

theorem ordinary (p P dt:ℕ):∃D:Decider,∃d:Fin D.k,∃pre:Input→Input,∃E:Decider,∃e:Fin E.k,∃post:Input→Input,
    ∃A b C s K r:ℕ,PrintsWithin D d pre (fun z=>A*(z+1)^b) ∧ PrintsWithin E e post (fun z=>C*(z+1)^s) ∧
    ∀(n:ℕ) (F:CNF (Fin n)) (small:∀x,Fintype.card (Fiber F x)≤3) (three:∀c∈F,c.length≤3),n≤(write F).length→
      Fields.bits (pre (Fields.word (write F)))=(PermissionExposedNativeQueries.list_ F small three).flatMap PermissionExposedDoubleWire.wire ∧
      ∀(full:Sample (Fintype.card (Position F))→Bool) (j:ℕ),let x:=returned F small three full j p P dt
        x.length≤K*((write F).length+1)^r ∧
        Fields.bits (post (Fields.word x))=BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  obtain ⟨D,d,pre,A,b,clock,queries⟩:=PermissionExposedNativeQueries.ordinary
  obtain ⟨E,e,post,C,s,time,answer⟩:=PermissionExposedEnvelopeFile.ordinary p P dt
  obtain ⟨K,r,size⟩:=PermissionExposedEnvelopeBudget.polynomial p P dt
  refine ⟨D,d,pre,E,e,post,A,b,C,s,K,r,clock,time,?_⟩
  intro n F small three vars
  refine ⟨queries n F small three vars,?_⟩;intro full j
  let g:=geometry F small three;let ys:=PermissionExposedEnvelopeCore.tail F g full j p P dt
  let x:=PermissionExposedEnvelopeFields.wrap F ys
  have bound:=PermissionExposedEnvelopeBudget.compact F g full j p P dt vars
  have room:n≤x.length:=by change n≤(PermissionExposedEnvelopeFields.wrap F ys).length;rw [PermissionExposedEnvelopeFields.size];omega
  exact ⟨bound.trans (size (write F).length),answer n F small three g full j room⟩

#print axioms ordinary
#print axioms number
end Paper7.PermissionExposedNativeReduction

import Paper7.AlgebraPermissionExposedEnvelopeCore
import Paper7.NativeMeasuredSliceFields

/-! A fixed ordinary return transducer reads its sole original formula
and the actual unpadded oracle transcript, measures the public header,
and emits exactly the ordinary model count on its standard output. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000
namespace Paper7.PermissionExposedEnvelopeFile
open NativeBinary DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedEnvelopeFields
  PermissionExposedGeometry PermissionExposedNamedIncidence PermissionTransferRank
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages
  Preparation ReductionLanguages
open scoped Classical

def Z:Term 1:=.var 0
def price:Term 1:=PermissionExposedEnvelopeCore.keep Z
def family (p P dt:ℕ):Family 1:=PermissionExposedEnvelopeMeasure.program (PermissionExposedEnvelopeCore.program p P dt) price
def ports:FamilyFile.Selection 1:=NativeMeasuredSlice.selection (PermissionExposedEnvelopeCore.cap Z) (PermissionExposedEnvelopeCore.dst Z)

theorem ordinary (p P dt:ℕ):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),(∀x,Fintype.card (Fiber F x)≤3)→(∀c∈F,c.length≤3)→
      ∀(geo:∀u:Sample (Fintype.card (Position F)),Geometry (core F u)) (full:Sample (Fintype.card (Position F))→Bool) (j:ℕ),
        let raw:=wrap F (PermissionExposedEnvelopeCore.tail F geo full j p P dt)
        n≤raw.length → Fields.bits (f (Fields.word raw))=BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  let Fm:=family p P dt
  obtain ⟨C,e,clock⟩:=FamilyFile.files Fm ports
  refine ⟨FamilyFile.transducer Fm ports,FamilyFile.output Fm ports,_,C,e,clock,?_⟩
  intro n F small three geo full j;dsimp only;intro vars
  let ys:=PermissionExposedEnvelopeCore.tail F geo full j p P dt;let x:=wrap F ys;let z:=x.length
  let v:Fin 1→ℕ:=fun _=>z;let w:=PermissionExposedEnvelopeMeasure.dim F ys;let m:=memory x
  let after_:=rows 0 m (Fm.rows v);let mid:=rows 0 m ((PermissionExposedEnvelopeCore.program p P dt).rows w)
  let a:=z+z+2;let b:=z+1
  change n≤z at vars
  have all_:=PermissionExposedEnvelopeMeasure.recovered F ys (PermissionExposedEnvelopeCore.program p P dt) price vars
  have old:agree (a+(b+b)) after_ mid:=all_
  have done:=PermissionExposedEnvelopeCore.computed F small three geo full j p P dt vars
  have sel:=NativeMeasuredSlice.readout (PermissionExposedEnvelopeCore.cap Z) (PermissionExposedEnvelopeCore.dst Z) v after_ (n+1)
    (by change n+1≤z+1;omega) (by
      intro i hi;change i<b at hi;exact (old (a+i) (by omega)).trans (done.1 i hi))
  have data:view after_ (a+b) (n+1)=view mid (a+b) (n+1):=by
    rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    apply old;have:=i.isLt;change _<a+(b+b);dsimp only [b];change n≤z at vars;omega
  rw [Fields.bits_word,FamilyFile.original,Fields.bits_word,FamilyFile.result]
  exact sel.trans (data.trans done.2)

#print axioms ordinary
end Paper7.PermissionExposedEnvelopeFile

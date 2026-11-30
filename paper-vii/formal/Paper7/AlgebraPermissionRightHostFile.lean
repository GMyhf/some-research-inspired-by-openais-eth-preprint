import Paper7.AlgebraPermissionRightPaddedNumbers
import Paper7.AlgebraPermissionRightDepthSlice
import Paper7.AlgebraPermissionRightPadSerializer
import Paper7.AlgebraPermissionRightReindex

/-! A single bare chronological signed CNF produces both parts of the
U1 source: its complete canonically widened ordinary formula and the
compact native address of every physical endpoint. -/
namespace Paper7.PermissionRightHostFile
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionRightBareParameters PermissionRightDepthPrepare
open PermissionRightPaddedNumbers PermissionRightBareGeometry PermissionExposedSourceLocation PermissionExposedWriting
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
noncomputable section
def layout:=source.up
def dst:=layout.end_
def H:=wire.up
def V:=layout.vars
def coreBytes:=PermissionRightPadSerializer.size_ digits layout.rows_ H fill
def next:=dst.plus coreBytes
def fields:=PermissionRightDensePorts.total aa.up cc.up ww.up
def fieldBytes:=fields.times bits.up
def cap:=next.plus fieldBytes
def size_:=coreBytes.plus fieldBytes
def form:=PermissionRightPadSerializer.program layout V H fill digits dst cap
def ports:=PermissionRightDensePorts.program H aa.up cc.up ww.up bits.up next
def program:Family 7:=.seq form ports
variable {n:ℕ} (F:CNF (Fin n))
def target:=PermissionRightNegativeRows.padded F (filler F)
def file:=write (target F)++geometry F

theorem computed (used:Function.Surjective (owner F)) (three:∀C∈F,C.length≤3):
    let v:=full F;view (rows 0 (initial F) (program.rows v)) (dst.eval v) (size_.eval v)=file F:=by
  let v:=full F;let m:=initial F
  have ready_:Ready F layout v m:=ready F three
  obtain ⟨hh,ha,hc,hw,hb,hm⟩:=numbers F
  have up (x:Term 6):x.up.eval v=x.eval (env F):=Term.lifted ..
  have h:H.eval v=PermissionDiagonalOrder.total F:=(up wire).trans (hh.trans (PermissionDiagonalOrder.measured F))
  have num:fields.eval v=M F:=by
    simp only [fields,PermissionRightDensePorts.total,Term.times_value,up,ha,hc,hw];exact hm
  have w:digits.eval v=width (n+fill.eval v) (F.length+fill.eval v):=by rw [filled];exact measured F
  have ff:fill.eval v=filler F:=filled F
  have c:coreBytes.eval v=(write (target F)).length:=by
    rw [target,PermissionRightPadSerializer.length_ F (filler F) (digits.eval v) (measured F)]
    simp only [coreBytes,PermissionRightPadSerializer.size_,Term.plus,Term.times_value,Term.eval,Bin.eval,
      h,ready_.rows_,ff];omega
  have g:fieldBytes.eval v=(geometry F).length:=by
    rw [fieldBytes,Term.times_value,num,up,hb,geometry,PermissionBareRecordTable.field_count]
  have nxt:next.eval v=dst.eval v+(write (target F)).length:=congrArg (dst.eval v+·) c
  have ct:cap.eval v=next.eval v+(geometry F).length:=congrArg (next.eval v+·) g
  let mid:=rows 0 m (form.rows v);let out:=rows 0 mid (ports.rows v)
  have first:Writes (cap.eval v) (dst.eval v) (write (target F)) m mid:=by
    have z:=PermissionRightPadSerializer.printed F used three layout V H fill digits dst cap v m ready_ ⟨ready_.vars,h⟩ w
      (le_refl _) (by change dst.eval v+coreBytes.eval v≤next.eval v+fieldBytes.eval v;change next.eval v≤next.eval v+_;omega)
    rw [filled] at z;exact z
  have poss:0<PermissionRightPageNumber.C (b F):=by unfold b PermissionUniversalSchedule.copies PermissionRightPageNumber.C;positivity
  have last:=PermissionRightDensePorts.computed H aa.up cc.up ww.up bits.up next v mid (space F) ((up wire).trans hh)
    ((up aa).trans ha) ((up cc).trans hc) ((up ww).trans hw) poss (by rw [hm,up,hb];exact compact F three)
  rw [up bits,hb,hm] at last
  have tail_:Writes (cap.eval v) (dst.eval v+(write (target F)).length) (geometry F) mid out:=by
    rw [←nxt];exact last
  have all_:=PermissionExposedWriting.append (cap.eval v) (dst.eval v) (write (target F)) (geometry F) m mid out
    (by omega) first tail_
  have fullSize:size_.eval v=(file F).length:=by change coreBytes.eval v+fieldBytes.eval v=_;rw [c,g,file,List.length_append]
  dsimp only;rw [fullSize]
  change view (rows 0 m (form.rows v++ports.rows v)) _ _=_
  rw [rows_append];exact all_.1

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    PrintsWithin D o f (fun l=>A*(l+1)^e) ∧ ∀(n:ℕ) (F:CNF (Fin n)),n≤(write F).length →
      Function.Surjective (owner F) → (∀c∈F,c.length≤3) →
      Fields.bits (f (Fields.word (write F)))=file F:=by
  obtain ⟨D,o,f,A,e,time,out⟩:=PermissionRightDepthSlice.ordinary program dst size_
  exact ⟨D,o,f,A,e,time,fun n F small used three=>(out n F small).trans (computed F used three)⟩

#print axioms ordinary
end
end Paper7.PermissionRightHostFile

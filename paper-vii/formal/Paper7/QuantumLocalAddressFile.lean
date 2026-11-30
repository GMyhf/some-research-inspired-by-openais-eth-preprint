import Paper7.NativeDfsLeafPortFile
import Paper7.NativeDfsFileOperations

/-! Read an actual padded MSB vertex field as an ordinary bounded
unary address. Both the numeric search limit and the whole field
width are charged to the input that supplies them. -/
noncomputable section
namespace Paper7.QuantumLocalAddress
open NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream NativeDfsControl.Files NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public PermissionBareRecordRelation PermissionBarePhysicalField
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Query where
  n:ℕ
  width:ℕ
  i:Fin n
  fits:n≤2^width
def Query.field (a:Query):=CircuitEncoding.Code.field a.width a.i.val
def Query.source (a:Query):=pair (tally a.n) a.field
def Query.env (a:Query):Fin 2→ℕ:=![a.n,a.width]
def N:Term 2:=.var 0
def W:Term 2:=.var 1
def U:Term 2:=(N.plus W).plus (.constant 1)
def test_:Rel 3:=.and (.pure_ (less index N.up)) (numeral W.up U.up (.constant 0) W.up index)
def plan:Plan 2:=select_ test_ (times index (literal [true]))
theorem read_ (a:Query):let v:=a.env;let m:=rows 0 (memory a.field) ((PermissionExposedPublicPowers.family W U).rows v)
    text_ (U.eval v) m ((PermissionExposedPublicPowers.top W U).eval v) plan v=tally a.i.val:=by
  let v:=a.env;let K:=U.eval v;let C:=(PermissionExposedPublicPowers.top W U).eval v
  let m:=rows 0 (memory a.field) ((PermissionExposedPublicPowers.family W U).rows v)
  have n:N.eval v=a.n:=rfl;have w:W.eval v=a.width:=rfl;have size:K=a.n+a.width+1:=rfl
  have len:a.field.length=a.width:=CircuitEncoding.Code.field_length ..
  obtain ⟨grid,keep⟩:=power_grid W U v (memory a.field)
  have roof:W.eval v≤C:=Nat.le_add_right .. 
  have actual:view m 0 a.width=a.field:=by
    rw [←len];exact (below_view _ _ _ _ _ keep (by rw [len,w,Nat.zero_add])).trans (memory_view _)
  have lt:=a.i.isLt
  have same (j:ℕ) (jk:j<K):test_.holds (extend v j) m C↔j=a.i.val:=by
    let u:=extend v j
    have pos:index.eval u=j:=index_value v j
    have ww:W.up.eval u=a.width:=(Term.lifted ..).trans w
    have ku:U.up.eval u=K:=Term.lifted ..
    have low:(less index N.up).holds u↔j<a.n:=by rw [less_,pos,Term.lifted,n]
    change ((less index N.up).holds u∧_)↔_;rw [low]
    by_cases inside:j<a.n
    · rw [and_iff_right inside]
      have tgt:=checked W.up U.up (.constant 0) W.up index u m C a.i.val
        (by simpa only [u,Term.lifted] using grid) (by rw [ww,ku];omega) (by rw [pos,ku];omega)
        (by change 0+W.up.eval u≤C;rw [Term.lifted,Nat.zero_add];exact roof)
        (by rw [ww];exact lt.trans_le a.fits) (by rw [ww,pos];exact inside.trans_le a.fits)
        (by rw [ww];exact actual)
      exact tgt.trans (pos ▸ eq_comm)
    · simp only [inside,false_and];exact (iff_false_intro (by omega)).symm
  dsimp only;rw [plan,selected_ _ _ _ _ _ a.i.val _ (by omega) same]
  rw [repeat_ _ _ _ _ _ _ (by rw [index_value];omega)]
  simp [literal_,←List.map_eq_flatMap,tally,index_value]
theorem ordinary:Prints Query.source (fun q=>tally q.i.val):=by
  let src:=copy Query.source
  have n:Prints Query.source (fun q=>tally q.n):=src.first
  have bits:Prints Query.source Query.field:=src.second
  have w:Prints Query.source (fun q=>tally q.width):=bits.length_.congr (fun q=>congrArg tally (CircuitEncoding.Code.field_length ..))
  have framed:=frame Query.source (by decide:2≤252) Query.env Query.field (by intro j;fin_cases j <;>first | exact n | exact w) bits
  obtain ⟨D,o,f,A,e,clock,out⟩:=NativePhysicalSlots.Stream.physical (by decide:2≤252)
    (PermissionExposedPublicPowers.family W U) plan U (PermissionExposedPublicPowers.top W U)
  exact framed.raw clock (fun q=>(out q.env q.field (show 0<q.n+q.width+1 by omega)).trans (read_ q))
#print axioms ordinary
end Paper7.QuantumLocalAddress
end

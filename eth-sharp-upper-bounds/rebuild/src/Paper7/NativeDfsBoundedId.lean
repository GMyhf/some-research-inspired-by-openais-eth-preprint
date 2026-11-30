import Paper7.NativeDfsFrameAccess
/-! Decode a real fixed-width, big-endian creation identifier that is
bounded by the original public directory width. The runtime measures
the field and tests each candidate against every recorded bit. -/
noncomputable section
namespace Paper7.NativeDfsControl.BoundedId
open Files NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream PermissionExposedPublicPowers NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter CircuitEncoding.Code
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def count:Term 1:=.var 0
def bound:Term 1:=count.plus (.constant 1)
def body:Plan 1:=select_ (numeral count.up bound.up (.constant 0) count.up index) (many index true)

theorem output (B p:ℕ) (small:p≤B):
    let v:=fun _:Fin 1=>B;let xs:=field B p
    let m:=rows 0 (memory xs) ((family count bound).rows v)
    text_ (B+1) m ((top count bound).eval v) body v=tally p:=by
  let v:=fun _:Fin 1=>B;let xs:=field B p;let C:=(top count bound).eval v;let m:=rows 0 (memory xs) ((family count bound).rows v)
  obtain ⟨grid,keep⟩:=power_grid count bound v (memory xs)
  have old:view m 0 B=xs:=by
    apply (below_view _ _ B 0 B keep (Nat.zero_add B).le).trans
    rw [←field_length B p];exact memory_view xs
  have room:B≤C:=Nat.le_add_right ..
  let cond:=numeral count.up bound.up (.constant 0) count.up index
  have ok (i:ℕ) (hi:i<B+1):cond.holds (extend v i) m C ↔ i=p:=by
    let s:=extend v i;have width_:count.up.eval s=B:=by rw [Term.lifted];rfl
    have u_:bound.up.eval s=B+1:=by rw [Term.lifted];rfl
    have test_:=checked count.up bound.up (.constant 0) count.up index s m C p
      (by simpa only [Term.lifted] using grid) (by rw [width_,u_];omega) (by rw [u_,index_value];omega)
      (by change 0+count.up.eval s≤C;rw [width_,Nat.zero_add];exact room)
      (by rw [width_];exact small.trans_lt Nat.lt_two_pow_self) (by rw [width_,index_value];exact (show i≤B by omega).trans_lt Nat.lt_two_pow_self)
      (by rw [width_];exact old)
    exact test_.trans (by rw [show index.eval s=i from index_value ..];exact eq_comm)
  have actual:=selected_ cond (many index true) (B+1) m C p v (by omega) ok
  apply actual.trans;rw [many_ _ _ _ _ _ _ (by rw [index_value];omega),index_value];rfl

theorem decoded {α:Type u} (width value:α→ℕ) (bounded:∀i,value i≤width i):
    Prints (fun i=>field (width i) (value i)) (fun i=>tally (value i)):=by
  let src:=fun i=>field (width i) (value i)
  have s:=copy src
  have prep:Prints src (fun i=>Fields.bits (RawFamily.binarySource (by decide:1≤252) (fun _=>width i) (src i))):=by
    apply Files.frame _ _ _ _ _ s;intro i;exact s.length_.congr (fun j=>congrArg tally (field_length ..))
  obtain ⟨D,o,F,A,e,clk,print⟩:=Stream.physical (by decide:1≤252) (family count bound) body bound (top count bound)
  exact prep.raw clk (fun i=>(print (fun _=>width i) (src i) (Nat.zero_lt_succ _)).trans (output _ _ (bounded i)))
end Paper7.NativeDfsControl.BoundedId
#print axioms Paper7.NativeDfsControl.BoundedId.decoded

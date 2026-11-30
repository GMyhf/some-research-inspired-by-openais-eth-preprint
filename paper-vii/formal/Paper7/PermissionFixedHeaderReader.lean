import Paper7.PermissionBareHeaderProgram
import Paper7.PermissionFixedRecordBytes

/-! Read a bare named-circuit header followed by its actual records and
public pin bits, using only the physically measured total byte count. -/
namespace Paper7.PermissionFixedHeaderReader
open PermissionBareHeader NativeBinary CircuitLanguages.Preparation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Interpreter BooleanTree ResidueSlices CircuitEncoding
def dims (c:Circuit (Fin w)) (bs:List Bool):Fin 4→ℕ:=![Code.width w c.gates,c.gates,(PermissionFixedRecordBytes.input c bs).length,w]
theorem parsed (c:Circuit (Fin w)) (bs:List Bool):
    let B:=Code.width w c.gates;let xs:=PermissionFixedRecordBytes.input c bs;let m:=memory xs
    (∀u,NativeUnaryHeader.headed m u↔u=B) ∧ B<xs.length ∧ c.gates≤xs.length ∧
    number m (B+1) B=w ∧ number m (B+1+B) B=c.gates:=by
  let B:=Code.width w c.gates;let tail:=Code.block B c.table++Code.field B (Code.address c.output)++bs
  let h:=delimiter B;let xs:=PermissionFixedRecordBytes.input c bs
  have src:xs=h++Code.field B w++(Code.field B c.gates++tail):=by
    simp only [xs,PermissionFixedRecordBytes.input,Code.write,h,delimiter,tail,B,List.append_assoc]
  have l:h.length=B+1:=by simp [h,delimiter]
  have room:=Code.room w c.gates
  have a:=slice_number h (Code.field B c.gates++tail) B w (by dsimp [B];omega)
  have b:=slice_number (h++Code.field B w) tail B c.gates (by dsimp [B];omega)
  rw [←src,l] at a
  have other:xs=(h++Code.field B w)++Code.field B c.gates++tail:=by rw [src];simp only [List.append_assoc]
  rw [←other,List.length_append,l,Code.field_length] at b
  have length_:xs.length=c.gates*(6+2*B)+4*B+1+bs.length:=by
    change (Code.write c++bs).length=_;rw [List.length_append,Code.size]
  have g:c.gates≤c.gates*(6+2*B):=Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_,by change B<xs.length;omega,by change c.gates≤xs.length;omega,a,b⟩
  intro u
  have first:xs=List.replicate B true++false::(Code.field B w++Code.field B c.gates++tail):=by
    rw [src];simp only [h,delimiter,List.append_assoc,List.cons_append,List.nil_append]
  change NativeUnaryHeader.headed (memory xs) u ↔ u=B
  rw [first];exact NativeUnaryHeader.unique_ .. 

set_option maxHeartbeats 600000 in
theorem from_bytes (c:Circuit (Fin w)) (bs:List Bool) (F:Family 4) (keep:Term 1)
    (small:w≤(PermissionFixedRecordBytes.input c bs).length):
    let xs:=PermissionFixedRecordBytes.input c bs;let v:Fin 1→ℕ:=fun _=>xs.length;let m:=memory xs
    agree (keep.eval v) (rows 0 m ((program F lengthTerm keep).rows v)) (rows 0 m (F.rows (dims c bs))):=by
  let xs:=PermissionFixedRecordBytes.input c bs;let L:=xs.length;let B:=Code.width w c.gates;let m:=memory xs
  let v:Fin 1→ℕ:=fun _=>L
  let v₁:=extend v B;let v₂:=extend v₁ w;let v₃:=extend v₂ c.gates
  obtain ⟨head_,wsmall,gsmall,A,G⟩:=parsed c bs
  let s:=lengthTerm
  have inside:(keep.eval v)<(floor_ keep).eval v:=by change _<keep.eval v+v 0+1;omega
  have fence:let U:=(NativeOneHotParameter.flagBase (first_ F s keep) (s.plus (.constant 1)) (floor_ keep)).eval v
      (floor_ keep).eval v<U:=NativeFieldChoice.live_bound .. 
  have selected:=NativeOneHotParameter.chosen (first_ F s keep) (s.plus (.constant 1)) (floor_ keep)
    (NativeUnaryHeader.test (index 1)) v m B (by change B<L+1;exact Nat.lt_succ_of_lt wsmall)
    (by intro u hu;apply NativeUnaryHeader.safe;have uu:(index 1).eval (extend v u)=u:=by rfl
        rw [uu];change u<v 0+1 at hu;change keep.eval v+v 0+1<_ at fence;omega)
    (by intro u _;apply Bool.eq_iff_iff.mpr;rw [NativeUnaryHeader.tested,decide_eq_true_eq];exact head_ u)
  have values:=NativePaddedParameter.selected (second F s keep) s.up ((index 1).plus (.constant 1)) (index 1)
    keep.up v₁ m w (by rw [Term.lifted];exact small) A
  have counts:=NativePaddedParameter.selected (rearrange F) s.up.up
    ((((index 1).up).plus (.constant 1)).plus (index 1).up) (index 1).up keep.up.up v₂ m c.gates
    (by rw [Term.lifted,Term.lifted];exact gsmall) G
  have lo:=NativeFieldChoice.live_bound (second F s keep) (NativePaddedParameter.count s.up) keep.up v₁
  have hi:=NativeFieldChoice.live_bound (rearrange F) (NativePaddedParameter.count s.up.up) keep.up.up v₂
  dsimp only;intro j hj
  calc
    _=rows 0 m ((first_ F s keep).rows v₁) j:=selected j (hj.trans (inside.trans fence))
    _=rows 0 m ((second F s keep).rows v₂) j:=values j (by rw [Term.lifted] at lo;exact hj.trans lo)
    _=rows 0 m ((rearrange F).rows v₃) j:=counts j (by simp only [v₂,v₁,Term.lifted] at hi;exact hj.trans hi)
    _=rows 0 m (F.rows (dims c bs)) j:=permutes F _ _ _ _ m j
#print axioms from_bytes
end Paper7.PermissionFixedHeaderReader

import Paper7.WordMemoryPublicOriginalPins

/-! The same raw-field formula applies to a real clock row and to a
padding slot. An idle/padding request contributes zero payload and
address, its own actual timestamp, and the high sentinel address bit. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
open Arithmetic Bitonic

def sourcePins (f : Fin n × SourcePin b B → Bool) (i : ℕ):Pins b B:=
  if h:i<n then fun p=>f (⟨i,h⟩,p) else fun _=>false
def lane (t tick : ℕ) (p : Pins b B) (j : ℕ):Bool:=
  if low:j<B then p .active && p (.word ⟨j,low⟩)
  else if j=B then p .active && p .write
  else if j<B+1+t then tick.testBit (j-(B+1))
  else if a:j-(B+1+t)<b then p .active && p (.addr ⟨_,a⟩) else !p .active

theorem idle_lane {t b B : ℕ} (tick : Fin (2^t)) (j : Fin (PackedLog.width b B t)):
    bits (.ofFin (encode tick (none:Option (Access b B)))) j=lane t tick.val (fun _ : SourcePin b B=>false) j.val:=by
  change bits (.ofFin (pack (idleKey b) tick false (0:BitVec B))) j=_
  rw [pack_bit]
  by_cases lo:j.val<B
  · simp [lane,lo,BitVec.getLsbD]
  by_cases flag:j.val=B
  · simp [lane,flag]
  by_cases stamp:j.val<B+1+t
  · simp [lane,lo,flag,stamp,BitVec.getLsbD]
  by_cases a:j.val-(B+1+t)<b
  · simp [lane,lo,flag,stamp,a,BitVec.getLsbD,idleKey,show b≠j.val-(B+1+t) by omega]
  · have high:j.val-(B+1+t)=b:=by have h:=j.isLt;unfold PackedLog.width at h;omega
    simp [lane,lo,flag,stamp,BitVec.getLsbD,idleKey,high]

theorem original_lane (f : Fin n × SourcePin b B → Bool) (r : Fin (slots t)) (j : Fin (PackedLog.width b B t)):
    (inputGate r j).run f ()=lane t r.val (sourcePins f r.val) j.val:=by
  by_cases inside:r.val<n
  · simp only [inputGate,dif_pos inside,lane,sourcePins]
    repeat' split
    all_goals rfl
  · simp only [inputGate,dif_neg inside,Block.run,sourcePins]
    exact idle_lane ⟨r.val,by simpa only [slots_pow] using r.isLt⟩ j

theorem row_fields (f : Fin n × SourcePin b B → Bool) (r : Fin (slots t)) (j : Fin (PackedLog.width b B t)):
    stimulus t (PackedLog.width b B t) (sourceRows t (actions f)) (r,j)=lane t r.val (sourcePins f r.val) j.val:=
  (inputGate_run f r j).symm.trans (original_lane f r j)

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing.row_fields

import Paper7.NativePhysicalStreamSource
import Paper7.NativePhysicalBinaryRead
import Paper7.NativePhysicalSlots
import Paper7.NativeOriginalMomentFile

/-! Iterate over the actual physical slots in increasing order and
emit only the selected rows. Binary indices are most-significant-bit
first, as in the input to the original moment machine. -/
noncomputable section
namespace Paper7.NativePhysicalSlots.Stream
open NativePhysicalSlots.File NativeBinary CircuitEncoding.Code
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open scoped Classical
attribute [local instance] Classical.propDecidable

theorem determined (b:Bool) (p:Prop) [Decidable p] (yes:p↔b=true):decide p=b:=Bool.eq_iff_iff.mpr ⟨fun a=>yes.mp (of_decide_eq_true a),fun a=>decide_eq_true (yes.mpr a)⟩

def interval (a n:Term k):Plan k:=times n (put (.read (a.up.plus index)))
def word (base lim w x:Term k):Plan k:=
  times w (put (magnitudeBit base.up lim.up ((w.up.minus (.constant 1)).minus index) x.up))
def maskedLoop (n:Term k) (c:Rel (k+1)) (p:Plan (k+1)):Plan k:=times n (.guard_ c p)

theorem flatten_range {A:Type} (n:ℕ) (f:ℕ→A):(List.range n).flatMap (fun i=>[f i])=List.ofFn (fun i:Fin n=>f i.val):=by
  rw [←List.map_eq_flatMap];apply List.ext_getElem
  · simp
  · intro j hj hk;simp

theorem interval_ (a n:Term k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (limit:n.eval v≤U)
    (room:a.eval v+n.eval v≤cap):text_ U m cap (interval a n) v=view m (a.eval v) (n.eval v):=by
  rw [interval,repeat_ _ _ _ _ _ _ limit,view_ofFn,←flatten_range (n.eval v) (fun j=>m (a.eval v+j:ℕ))]
  apply List.flatMap_congr;intro j hj;have small:=List.mem_range.mp hj
  rw [one_];congr 1
  let q:=(a.up.plus index).eval (extend v j)
  have loc:q=a.eval v+j:=by change a.up.eval (extend v j)+index.eval (extend v j)=_;rw [Term.lifted,index_value]
  apply determined;change (q<cap ∧ m (q:ℤ)=true)↔_
  rw [loc,and_iff_right (by omega)]

theorem word_ (base lim w x:Term k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (base.eval v) (lim.eval v) C) (window:w.eval v≤U) (limit:w.eval v≤lim.eval v)
    (bounded:x.eval v≤lim.eval v) (fits:x.eval v<2^w.eval v):
    text_ U m C (word base lim w x) v=field (w.eval v) (x.eval v):=by
  let W:=w.eval v;let X:=x.eval v
  have digits:CircuitEncoding.Code.field W X=(List.range W).flatMap (fun j=>[X.testBit (W-1-j)]):=by
    rw [flatten_range];apply congrArg List.ofFn;funext i;exact UniversalGenerator.digits_bit _ _ fits i
  rw [word,repeat_ _ _ _ _ _ _ window,digits]
  apply List.flatMap_congr;intro j hj;have small:=List.mem_range.mp hj
  rw [one_];congr 1
  let msk:=(w.up.minus (.constant 1)).minus index
  have position:msk.eval (extend v j)=w.eval v-1-j:=by
    change w.up.eval (extend v j)-1-index.eval (extend v j)=_;rw [Term.lifted,index_value]
  have h:=at_magnitude base.up lim.up msk x.up (extend v j) m C (by simpa only [Term.lifted] using grid)
    (by rw [position,Term.lifted];omega) (by simpa only [Term.lifted] using bounded)
  rw [position,Term.lifted] at h
  exact determined _ _ h

theorem masked_ (n:Term k) (c:Rel (k+1)) (p:Plan (k+1)) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (real:n.eval v=L) (limit:L≤U) (f:Fin L→Bool) (bytes:Fin L→List Bool)
    (active:∀i:Fin L,c.holds (extend v i.val) m C↔f i=true)
    (body:∀i:Fin L,f i=true→text_ U m C p (extend v i.val)=bytes i):
    text_ U m C (maskedLoop n c p) v=(slots f).flatMap bytes:=by
  rw [maskedLoop,repeat_ _ _ _ _ _ _ (real ▸ limit),real,←List.map_coe_finRange L,List.flatMap_map]
  let step:=fun i:Fin L=>if f i then bytes i else []
  have h:(List.finRange L).flatMap (fun i=>text_ U m C (.guard_ c p) (extend v i.val))=(List.finRange L).flatMap step:=by
    apply List.flatMap_congr;intro i _;change (if c.holds (extend v i.val) m C then _ else _)=_
    by_cases h:f i=true
    · rw [if_pos ((active i).mpr h),body i h];exact (if_pos h).symm
    · rw [if_neg (fun q=>h ((active i).mp q))];exact (if_neg h).symm
  apply h.trans;unfold slots;generalize List.finRange L=ls;induction ls with
  | nil=>rfl
  | cons i ls ih=>cases hi:f i <;>simp [step,hi,ih]

theorem slot_words (f:Fin L→Bool) (w:ℕ) (bounded:∀i:Fin L,i.val<2^w):
    (slots f).flatMap (fun i=>field w i.val)=NativeMoment.indexFile w (slots f).length (NativeMoment.natFile (fun i=>(physical f i).val)):=by
  rw [NativeMoment.indexFile,NativeMoment.blocks,←List.map_coe_finRange (slots f).length,List.flatMap_map]
  have rebuild:((List.finRange (slots f).length).map (physical f))=slots f:=by
    apply List.ext_getElem <;>simp [physical]
  conv_lhs=>rw [←rebuild,List.flatMap_map]
  apply List.flatMap_congr;intro j _
  rw [NativeMoment.natFile,dif_pos j.isLt,UniversalGenerator.big_list _ _ (bounded _)]
  rfl

theorem slot_flags (f:Fin L→Bool) (b:Fin L→Bool):(slots f).flatMap (fun i=>[b i])=
    NativeMoment.flagFile (slots f).length (NativeMoment.boolFile (fun i=>b (physical f i))):=by
  rw [←List.map_eq_flatMap]
  unfold NativeMoment.flagFile NativeMoment.boolFile
  apply List.ext_getElem <;>simp [physical]

end Paper7.NativePhysicalSlots.Stream
#print axioms Paper7.NativePhysicalSlots.Stream.masked_

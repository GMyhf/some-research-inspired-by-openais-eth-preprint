import Paper7.PermissionFixedHeaderReader
import Paper7.PermissionRecordChunkExecution
import Paper7.NativeMeasuredSliceFields
import Paper7.AlgebraPermissionExposedWidthRun
import Paper7.NativeFamilyAddressBounds

/-! One ordinary transducer reads the original C1 count and rounded
width, then serializes precisely the active result of a byte template. -/
namespace Paper7.PermissionFixedBareChunks
open PermissionRecordChunks PermissionFixedHeaderReader NativeFamilyBounds NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages CircuitLanguages.Preparation
open CircuitEncoding ReductionLanguages
def L:Term 1:=.var 0
def L4:Term 4:=.var 2
def lift4 (t:Term 1):Term 4:=Family.Window.term (fun _=>L4) t
def lift5 (t:Term 1):Term 5:=(lift4 t).up
def env (c:Circuit (Fin w)) (bs:List Bool) (s:Term 4):Fin 5→ℕ:=extend (dims c bs) (Nat.clog 2 (s.eval (dims c bs)))
def bound (s:Term 4):Term 1:=L.plus ((Term.constant 2).times (feeTerm L (termFee s)))
def cap (p:Chunk 5) (s:Term 4):Term 1:=feeTerm (bound s) (termFee (width_ p))
def start (p:Chunk 5) (s:Term 4):Term 1:=(L.plus (cap p s)).plus (.constant 1)
def keep (p:Chunk 5) (s:Term 4):Term 1:=(start p s).plus ((cap p s).plus (cap p s))
def write_ (p:Chunk 5):Family 5:=render p L4.up (L4.up.plus (width_ p))
def marked (p:Chunk 5) (s:Term 4):Family 5:=.seq (write_ p)
  (NativeMeasuredSlice.emit L4.up (width_ p) (lift5 (cap p s)) (lift5 (start p s)))
def staged (p:Chunk 5) (s:Term 4):Family 4:=PermissionExposedWidthRun.program (marked p s) L4 s (lift4 (keep p s))
def machine (p:Chunk 5) (s:Term 4):Family 1:=PermissionBareHeader.program (staged p s) L (keep p s)
def one (c:Circuit (Fin w)) (bs:List Bool):Fin 1→ℕ:=fun _=>(PermissionFixedRecordBytes.input c bs).length
theorem lift4_eq (c:Circuit (Fin w)) (bs:List Bool) (t:Term 1):(lift4 t).eval (dims c bs)=t.eval (one c bs):=by
  rw [lift4,Family.Window.term_value];rfl
theorem lift5_eq (c:Circuit (Fin w)) (bs:List Bool) (s:Term 4) (t:Term 1):(lift5 t).eval (env c bs s)=t.eval (one c bs):=by
  rw [lift5,env,Term.lifted,lift4_eq]
theorem enough (c:Circuit (Fin w)) (bs:List Bool) (s:Term 4) (p:Chunk 5) (fit:w≤(PermissionFixedRecordBytes.input c bs).length)
    (pos:0<s.eval (dims c bs)):(width_ p).eval (env c bs s)≤(cap p s).eval (one c bs):=by
  let v:=dims c bs;let u:=one c bs;let len:=L.eval u
  obtain ⟨_,width_,gates_,_,_⟩:=parsed c bs
  have pre:∀i:Fin 4,v i≤len:=by intro i;fin_cases i;exact width_.le;exact gates_;exact le_rfl;exact fit
  have sb:s.eval v≤(termFee s).eval len:=term_bound _ _ _ pre
  have lim:(bound s).eval u=len+2*(termFee s).eval len:=by simp only [bound,Term.plus,Term.eval,Bin.eval,Term.times_value,fee_term];rfl
  rw [cap,fee_term];apply term_bound
  intro i;rw [lim];refine Fin.lastCases ?_ (fun j=>?_ ) i
  · have low:Nat.clog 2 (s.eval v)≤2*s.eval v:=(PermissionExposedMeasuredWidth.bounded _ pos).1
    change Nat.clog 2 (s.eval v)≤_;omega
  · change extend v _ j.castSucc≤_;rw [extend,Fin.lastCases_castSucc];exact (pre j).trans (Nat.le_add_right ..)
set_option maxRecDepth 3000 in
theorem printed (p:Chunk 5) (s:Term 4):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    PrintsWithin D o f (fun l=>A*(l+1)^e) ∧ ∀(w:ℕ) (c:Circuit (Fin w)) (bs ys:List Bool),
      let xs:=PermissionFixedRecordBytes.input c bs
      w≤xs.length → 0<s.eval (dims c bs) → Spells (memory xs) xs.length p (env c bs s) ys →
      Fields.bits (f (Fields.word xs))=ys:=by
  let F:=machine p s;let sel:=NativeMeasuredSlice.selection (cap p s) (start p s)
  obtain ⟨A,e,run⟩:=FamilyFile.files F sel
  refine ⟨FamilyFile.transducer F sel,FamilyFile.output F sel,fun x=>Fields.word (FamilyFile.original F sel x),A,e,run,?_⟩
  intro w c bs ys xs fit pos spells
  let u:=one c bs;let v:=dims c bs;let z:=env c bs s
  let m:=memory xs;let pre:=rows 0 m ((PermissionExposedWidthRun.prepare L4 s).rows v)
  let out:=rows 0 m (F.rows u);let mid:=rows 0 pre ((write_ p).rows z);let tmp:=rows 0 pre ((marked p s).rows z)
  let b:=(start p s).eval u;let n:=(cap p s).eval u;let l:=ys.length
  have source:L4.up.eval z=xs.length:=by rw [show L4.up.eval z=L4.eval v from Term.lifted ..];rfl
  have width_:(width_ p).eval z=l:=(PermissionRecordChunks.length_ spells).symm
  have fit_:l≤n:=width_ ▸ enough c bs s p fit pos
  obtain ⟨saved,real_⟩:=PermissionExposedWidthRun.run (marked p s) L4 s (lift4 (keep p s)) v m pos
  have work:=PermissionRecordChunks.sound spells pre saved L4.up (L4.up.plus (PermissionRecordChunks.width_ p)) source.ge
    (by change _≤L4.up.eval z+(PermissionRecordChunks.width_ p).eval z;rw [width_])
  have data_:view mid xs.length l=ys:=by rw [←source];exact work.1
  have begin_:xs.length+l≤b:=by change xs.length+l≤xs.length+n+1;omega
  obtain ⟨flags,data⟩:=NativeMeasuredSlice.written L4.up (PermissionRecordChunks.width_ p) (lift5 (cap p s)) (lift5 (start p s)) z mid
    (by rw [source,width_,lift5_eq];exact begin_)
  have add (t:Term 1):(lift5 t).eval z=t.eval u:=lift5_eq c bs s t
  simp only [add,width_,source] at flags data
  have mask (j:ℕ) (hj:j<n):tmp (b+j:ℕ)=decide (j<l):=by change rows 0 pre (_++_) _=_;rw [rows_append];exact flags j hj
  have bytes:view tmp (b+n) l=ys:=by change view (rows 0 pre (_++_)) _ _=_;rw [rows_append];exact data.trans data_
  have head_:=from_bytes c bs (staged p s) (keep p s) fit
  have stay:agree (b+(n+n)) out tmp:=by
    intro j hj
    exact (head_ j hj).trans (real_ j (by rw [lift4_eq];exact hj.trans (Nat.lt_succ_self _)))
  have final_ (j:ℕ) (hj:j<n):out (b+j:ℕ)=decide (j<l):=(stay _ (by omega)).trans (mask j hj)
  rw [Fields.bits_word,FamilyFile.original,Fields.bits_word]
  change Guarded.fields out 0 (sel.pairs u)=_
  rw [NativeMeasuredSlice.readout _ _ _ out l fit_ final_]
  apply Eq.trans _ bytes;apply view_congr;intro j hj;exact stay _ (by omega)
#print axioms printed
end Paper7.PermissionFixedBareChunks


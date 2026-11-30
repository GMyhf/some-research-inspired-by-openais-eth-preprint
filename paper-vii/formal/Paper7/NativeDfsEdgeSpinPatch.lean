import Paper7.NativeDfsScatteredFile
import Paper7.NativePhysicalGraphBytes
/-! Rewrite the two spin cells of every compact graph record while
copying its original binary endpoint fields verbatim. The common
record width is measured from the actual parent file and edge count. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.SpinPatch
open NativeMoment NativeBinary NativePhysicalSlots.Stream NativePhysicalSlots.File
open NativeDfsControl.Files WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open scoped Classical
attribute [local instance] Classical.propDecidable

structure File where
  n:ℕ
  w:ℕ
  ptr:ℕ→List Bool
  widths:∀i,(ptr i).length=w
  old:ℕ→Bool×Bool
  Y:Fin n→Bool
  X:Fin n→Bool

def File.row (a:File) (i:ℕ):List Bool:=a.ptr i++[(a.old i).1,(a.old i).2]
def File.raw (a:File):List Bool:=blocks a.n a.row
def File.outRow (a:File) (i:ℕ):List Bool:=a.ptr i++[bitAt a.Y i,bitAt a.X i]
def File.out (a:File):List Bool:=blocks a.n a.outRow
def File.data (a:File):List Bool:=a.raw++(List.ofFn a.Y++List.ofFn a.X)
def File.source (a:File):List Bool:=pair (tally a.n) (pair a.raw (List.ofFn a.Y++List.ofFn a.X))
def File.dims (a:File):Fin 2→ℕ:=![a.n,a.raw.length]

theorem row_size (a:File) (i:ℕ):(a.row i).length=a.w+2:=by simp [File.row,a.widths]
theorem raw_size (a:File):a.raw.length=a.n*(a.w+2):=blocks_length _ _ _ (row_size a)

def edges:Term 2:=.var 0
def rawSize:Term 2:=.var 1
def limit:Term 2:=(edges.plus rawSize).plus (.constant 1)
def cap:Term 2:=(rawSize.plus edges).plus edges

def pointer (w i:Term k):Plan k:=interval ((w.plus (.constant 2)).times i) w
def row (w E L i:Term k):Plan k:=.seq (pointer w i) (.seq (put (.read (L.plus i))) (put (.read ((L.plus E).plus i))))
def layout:Plan 2:=select_ (.pure_ (.eq (edges.up.times (index.plus (.constant 2))) rawSize.up))
  (times edges.up (row index.up edges.up.up rawSize.up.up index))

theorem record_ (a:File) (i:Fin a.n) (w E L idx:Term k) (v:Fin k→ℕ) (U C:ℕ) (m:ℤ→Bool)
    (ww:w.eval v=a.w) (nn:E.eval v=a.n) (ll:L.eval v=a.raw.length) (ii:idx.eval v=i.val)
    (fits:a.w≤U) (cap_:a.raw.length+a.n+a.n≤C) (data_:view m 0 a.data.length=a.data):
    text_ U m C (row w E L idx) v=a.outRow i.val:=by
  obtain ⟨orig,bits⟩:=view_split m 0 a.raw (List.ofFn a.Y++List.ofFn a.X) data_
  rw [Nat.zero_add] at bits
  obtain ⟨ys,xs⟩:=view_split m a.raw.length (List.ofFn a.Y) (List.ofFn a.X) bits
  simp only [List.length_ofFn] at ys xs
  have Y:=view_field m a.raw.length a.n a.Y ys i;have X:=view_field m (a.raw.length+a.n) a.n a.X xs i
  let b:=(a.w+2)*i.val
  have length_:a.raw.length=a.n*(a.w+2):=raw_size a
  have block:view m b (a.row i.val).length=a.row i.val:=by
    rw [row_size];have pr:=blocks_field (a.w+2) a.n 0 i.val a.row (row_size a) m i.isLt (length_ ▸ orig)
    simpa only [Nat.zero_add,b] using pr
  have ptr:= (view_split m b (a.ptr i.val) [(a.old i.val).1,(a.old i.val).2] block).1
  rw [a.widths] at ptr
  have used: b+(a.w+2)≤a.raw.length:=by rw [length_,Nat.mul_comm a.n,←Nat.mul_succ];exact Nat.mul_le_mul_left _ i.isLt
  have start:((w.plus (.constant 2)).times idx).eval v=b:=by rw [Term.times_value,ii];change (w.eval v+2)*i.val=b;rw [ww]
  have cp:=interval_ ((w.plus (.constant 2)).times idx) w U v m C (ww ▸ fits) (by rw [start,ww];omega)
  rw [start,ww,ptr] at cp
  have take (t:Term k) (b:Bool) (room:t.eval v<C) (cell:m (t.eval v)=b):text_ U m C (put (.read t)) v=[b]:=by
    rw [one_];congr 1;apply determined;change (t.eval v<C ∧ m (t.eval v)=true) ↔ b=true;rw [and_iff_right room,cell]
  have yi:(L.plus idx).eval v=a.raw.length+i.val:=by change L.eval v+idx.eval v=_;rw [ll,ii]
  have xi:((L.plus E).plus idx).eval v=a.raw.length+a.n+i.val:=by change L.eval v+E.eval v+idx.eval v=_;rw [ll,nn,ii]
  have left_:=take (L.plus idx) (a.Y i) (by rw [yi];have:=i.isLt;omega) (by rw [yi];exact Y)
  have right_:=take ((L.plus E).plus idx) (a.X i) (by rw [xi];have:=i.isLt;omega) (by rw [xi];exact X)
  change text_ U m C (interval _ _) v++(text_ U m C _ v++text_ U m C _ v)=_
  rw [cp,left_,right_];simp only [File.outRow,bitAt,dif_pos i.isLt,List.cons_append,List.nil_append]
end Paper7.NativeDfsNetwork.SpinPatch
#print axioms Paper7.NativeDfsNetwork.SpinPatch.record_

import Paper7.AlgebraPermissionExposedWriteLoop
import Paper7.AlgebraPermissionExposedReplySlice

/-! Materialize every bit address for a word in advance. Each occupied
record contains its complete MSB-first index field and its enable bit.
The enabled records form exactly the required range, in order. -/
namespace Paper7.PermissionExposedIndexMenu
open CircuitEncoding.Code NativeBinary PermissionExposedWriting PermissionExposedWriteLoop
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation.ResidueSlices

def record (w n i:ℕ):List Bool:=decide (i<n)::field w i
def table (w n limit:ℕ):=tape (record w n) limit
theorem length_ (w n k:ℕ):(table w n k).length=k*(1+w):=by
  induction k with
  | zero=>simp only [table,tape,List.range_zero,List.flatMap_nil,List.length_nil,Nat.zero_mul]
  | succ k ih=>rw [table,extend_,List.length_append];change (table w n k).length+(record w n k).length=_
               rw [ih,record,List.length_cons,field_length,Nat.succ_mul];omega

def span (w:Term d):=(Term.constant 1).plus w
def room (w limit dst:Term d):=dst.plus (limit.times (span w))
def start (w dst j:Term d):=dst.plus (j.times (span w))
def flag (j n a:Term d):Family d:=.branch ((j.plus (.constant 1)).minus n) (.constant 0)
  (single (.constant 0) a (fun _=>true)) (single (.constant 0) a (fun _=>false))
def one (w n j dst stop:Term d):Family d:=.seq (flag j n dst)
  (PermissionExposedWriteField.write w j (dst.plus (.constant 1)) stop)
def program (w n limit dst:Term d):Family d:=.each limit
  (one w.up n.up (index d) (start w.up dst.up (index d)) (room w limit dst).up)

theorem bit_ (j n a:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ):
    Writes cap (a.eval v) [decide (j.eval v<n.eval v)] m (rows 0 m ((flag j n a).rows v)):=by
  have zero:((j.plus (.constant 1)).minus n).eval v=(Term.constant 0:Term d).eval v ↔ j.eval v<n.eval v:=by
    change j.eval v+1-n.eval v=0 ↔ _;omega
  by_cases hi:j.eval v<n.eval v
  · rw [flag,Family.rows,if_pos (zero.mpr hi),decide_eq_true hi];exact bit _ _ _ _ _ _
  · rw [flag,Family.rows,if_neg (fun h=>hi (zero.mp h)),decide_eq_false hi];exact bit _ _ _ _ _ _

theorem written (w n limit dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (fit:limit.eval v≤2^(w.eval v)):
    Writes ((room w limit dst).eval v) (dst.eval v) (table (w.eval v) (n.eval v) (limit.eval v)) m
      (rows 0 m ((program w n limit dst).rows v)):=by
  let b:=dst.eval v;let cap:=(room w limit dst).eval v;let W:=w.eval v
  have e:cap=b+limit.eval v*(1+W):=by
    change b+(limit.times (span w)).eval v=_;rw [Term.times_value];rfl
  apply printed limit _ v m 0 b cap _ (Nat.zero_le _)
  · change b+(table W (n.eval v) (limit.eval v)).length≤cap;rw [length_,e]
  · intro i hi s _;let u:=extend v i;let a:=start w.up dst.up (index d);let capT:=(room w limit dst).up
    have loc:a.eval u=b+i*(1+W):=by
      change dst.up.eval u+((index d).times (span w.up)).eval u=_
      rw [Term.lifted,Term.times_value,PermissionExposedReplySlice.index_eval];change b+i*(1+w.up.eval u)=_;rw [Term.lifted]
    have end_:b+(i+1)*(1+W)≤cap:=e ▸ Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
    have ct:capT.eval u=cap:=Term.lifted ..
    let p:=rows 0 s ((flag (index d) n.up a).rows u)
    have label:=bit_ (index d) n.up a u s cap
    rw [PermissionExposedReplySlice.index_eval,Term.lifted] at label
    have payload:=field_ w.up (index d) (a.plus (.constant 1)) capT u p
      (by rw [ct,Term.lifted];change a.eval u+1+W≤cap;rw [loc,Nat.succ_mul] at *;omega)
      (by rw [Term.lifted,PermissionExposedReplySlice.index_eval];exact hi.trans_le fit)
    rw [ct,Term.lifted,PermissionExposedReplySlice.index_eval] at payload
    have combined:=PermissionExposedWriting.append cap (a.eval u) [decide (i<n.eval v)] (field W i) s p _
      (by change a.eval u+1≤cap;rw [loc,Nat.succ_mul] at *;omega) label payload
    change Writes cap (b+(table W (n.eval v) i).length) _ s _
    rw [length_,←loc];change Writes cap (a.eval u) _ s (rows 0 s (_++_));rw [rows_append];exact combined

theorem active (w n limit:ℕ) (fits:n≤limit) (room_:limit≤2^w):
    (List.range limit).filter (fun i=>decide (i<n))=List.range n ∧
      ∀i<n,∀rest,readNumber w ((record w n i).tail++rest)=some (i,rest):=
  ⟨NativeMeasuredSlice.smaller n limit fits,fun i hi rest=>read_field w i (hi.trans_le (fits.trans room_)) rest⟩

#print axioms written
#print axioms active
end Paper7.PermissionExposedIndexMenu

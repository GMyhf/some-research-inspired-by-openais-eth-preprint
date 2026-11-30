import Paper7.NativeMersenneCEPinLookup
import Paper7.NativeGraphMeasuredFields

/-! Spell each original matching record using its original two vertex
names and the two bits computed from its measured physical location. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst.PinFile
open NativeBinary NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open ModeLabels NativePhysicalSlots.Packing NativeGraphTrial NativeMoment

def record_ (T:Params d) (e:Term d):Plan d:=
  let name:=word T.limit T.limit T.edgeWidth e
  .seq name (.seq name (.seq (put (flag true T e)) (put (flag false T e))))
def emit (T:Params d):Plan d:=times T.edges (record_ T.up index)

theorem original_records (s:ℕ) (T:Params d) (v:Fin d→ℕ) (m:ℤ→Bool) (C:ℕ) (known:Seen s T v m C):
    text_ (T.limit.eval v) m C (emit T) v=records s (rowSpin s) (colSpin s):=by
  classical
  let E:=Scale.edges s;let U:=T.limit.eval v
  let L:=endpoints (id:Fin E→Fin E) id
  have b:=known.budgets
  have small:E≤U:=by dsimp only [E,U];omega
  rw [emit,repeat_ _ _ _ _ _ _ (known.edge ▸ small),known.edge]
  change _=(List.range E).flatMap (edgeRow L (rowSpin s) (colSpin s))
  apply List.flatMap_congr
  intro i hi;let j:Fin E:=⟨i,List.mem_range.mp hi⟩
  let h:=known.lifted i;let z:=extend v i
  let name:=word T.up.limit T.up.limit T.up.edgeWidth (index:Term (d+1))
  have nv :T.up.limit.eval z=U:=Term.lifted ..
  have id_:index.eval z=i:=index_value ..
  have width_:T.up.edgeWidth.eval z=E.size:=h.width
  have es:E.size≤E:=Nat.size_le.mpr Nat.lt_two_pow_self
  have ss:i<E:=j.isLt
  have named_:text_ U m C name z=CircuitEncoding.Code.field E.size i:=by
    apply (word_ T.up.limit T.up.limit T.up.edgeWidth index U z m C h.grid (width_ ▸ es.trans small)
      (by rw [nv,width_];omega) (by rw [nv,id_];omega) (by rw [width_,id_];exact ss.trans (Nat.size_le.mp le_rfl))).trans
    rw [width_,id_]
  change text_ U m C name z++(text_ U m C name z++(text_ U m C (put (flag true T.up index)) z++
    text_ U m C (put (flag false T.up index)) z))=_
  rw [named_,one_,one_]
  have yy:=determined (rowSpin s j) _ (flag_ s T.up index z m C h j id_ true)
  have xx:=determined (colSpin s j) _ (flag_ s T.up index z m C h j id_ false)
  rw [yy,xx]
  simp only [edgeRow,edgeIndex,bitAt,dif_pos ss,Bool.false_eq_true,if_false,if_true]
  rfl

def room (M a P:Term d):Term d:=
  (((M.times ((P.plus a).plus (.constant 2))).plus ((P.times a).times (.constant 12))).plus
  ((M.plus a).plus P)).plus (.constant 128)
def raw (s:ℕ):Fin 3→ℕ:=![Scale.edges s,Scale.a s,totalPackets s]
def limit:Term 3:=room (.var 0) (.var 1) (.var 2)
def count (s:ℕ):=limit.eval (raw s)

theorem budget (s:ℕ):
    (bytes s).length≤count s ∧ max (max (Scale.edges s) (totalPackets s)) (max 64 (2^(Scale.a s)))<count s ∧
    Scale.a s<count s ∧ Scale.sq s<count s ∧ Scale.k s<count s:=by
  let E:=Scale.edges s;let a:=Scale.a s;let P:=totalPackets s;let K:=Scale.side s
  have eq:count s=E*(P+a+2)+P*a*12+(E+a+P)+128:=by
    simp only [count,limit,room,Term.times_value,Term.plus,Term.eval,Bin.eval];rfl
  have plen:P.size≤P:=Nat.size_le.mpr Nat.lt_two_pow_self
  have len:(bytes s).length=E*(P.size+a+2)+P*(2*a)*6:=by
    rw [bytes,List.length_append,old,codes,graph_length,words_length];rfl
  have pp:0<Scale.allPackets s:=by
    have h:(Scale.allPackets s)*K=E:=(Scale.counts s).2
    have pos:0<E:=Nat.two_pow_pos _
    by_contra! bad
    have zero:Scale.allPackets s=0:=Nat.eq_zero_of_le_zero bad
    rw [zero,Nat.zero_mul] at h
    omega
  have kfit:K≤E:=by
    have x:(Scale.allPackets s)*K=E:=(Scale.counts s).2
    exact (Nat.le_mul_of_pos_left K pp).trans_eq x
  have sk:=Scale.scaled s
  have root:Scale.sq s≤a:=by
    have q:=Scale.growth s;change Scale.sq s≤2*(Scale.sq s)^2;nlinarith only [Nat.le_mul_self (Scale.sq s)]
  have kk:Scale.k s≤K:=by have h:2*Scale.k s≤K:=sk.2.2.2;omega
  have width_:E*(P.size+a+2)≤E*(P+a+2):=Nat.mul_le_mul_left E (by omega)
  have w:P*(2*a)*6=P*a*12:=by ring
  change _ ∧ max (max E P) (max 64 K)<_ ∧ a<_ ∧ _<_ ∧ _<_
  rw [eq,len,w];omega

end Paper7.NativeMersenne.GraphFirst.PinFile
#print axioms Paper7.NativeMersenne.GraphFirst.PinFile.original_records
#print axioms Paper7.NativeMersenne.GraphFirst.PinFile.budget

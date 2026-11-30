import Paper7.NativeDfsScheduleNumbers
import Paper7.NativeGraphPrefixSweep

/-! Two bounded registers occupy successive one-hot rows. The second
register reads the same preceding prefix as the first. Every earlier
row is kept for the recursion's preparation and return phases. -/
namespace Paper7.NativeDfsSchedule
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter BooleanTree
open PermissionBarePhysicalField PermissionBareRecordRelation NativeGraphCounter
attribute [local instance] Classical.propDecidable
def plus1 (x:Term k):Term k:=x.plus (.constant 1)
def line (m:ℤ→Bool) (b n v:ℕ):Prop:=∀i≤n,m (b+i:ℕ)=decide (i=v)
def readLine (b n:Term k):PermissionBarePhysicalField.Field k:=
  ⟨plus1 n,.and (.pure_ (less index (plus1 n.up))) (.read (b.up.plus index))⟩
theorem reading (b n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap x:ℕ) (lo:x≤n.eval v)
    (room:b.eval v+n.eval v<cap) (data:line m (b.eval v) (n.eval v) x):Exact (readLine b n) v m cap x:=by
  refine ⟨Nat.lt_succ_of_le lo,?_⟩;intro i
  simp only [readLine,plus1,Rel.holds,less_,Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
  by_cases small:i≤n.eval v
  · rw [and_iff_right (by omega:i<n.eval v+1),and_iff_right (by omega:b.eval v+i<cap),data _ small,decide_eq_true_eq]
  · exact iff_of_false (fun h=>small (Nat.le_of_lt_succ h.1)) (fun h=>small (h ▸ lo))

def pair (n b:Term k) (l r:PermissionBarePhysicalField.Field k):Family k:=
  .seq (fill (plus1 n) b b l.test) (fill (plus1 n) (b.plus (plus1 n)) b r.test)
def Lines (m:ℤ→Bool) (b n x y:ℕ):Prop:=line m b n x ∧ line m (b+(n+1)) n y

theorem written (n b:Term k) (l r:PermissionBarePhysicalField.Field k) (v:Fin k→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (hx:Exact l v m (b.eval v) x) (hy:Exact r v m (b.eval v) y):
    let out:=rows 0 m ((pair n b l r).rows v)
    agree (b.eval v) out m ∧ Lines out (b.eval v) (n.eval v) x y:=by
  let N:=n.eval v;let B:=b.eval v;let c:=b.plus (plus1 n);let mid:=rows 0 m ((fill (plus1 n) b b l.test).rows v)
  have len:(plus1 n).eval v=N+1:=rfl
  have addr:c.eval v=B+(N+1):=rfl
  obtain ⟨keep,one⟩:=filled (plus1 n) b b l.test v m le_rfl
  obtain ⟨saved,two⟩:=filled (plus1 n) c b r.test v mid (show b.eval v≤c.eval v from Nat.le_add_right ..)
  dsimp only;simp only [pair,Family.rows,rows_append]
  refine ⟨fun i hi=>(saved i (hi.trans_le (Nat.le_add_right ..))).trans (keep i hi),?_,?_⟩
  · intro i hi
    have low:B+i<c.eval v:=by rw [addr];omega
    apply (saved _ low).trans;apply (one _ (len ▸ Nat.lt_succ_of_le hi)).trans
    apply Bool.eq_iff_iff.mpr;simpa only [decide_eq_true_eq] using hx.2 i
  · intro i hi
    have fr:=PermissionExposedResponseRows.freeze r.test b.up (extend v i) m mid
    simp only [Term.lifted] at fr
    apply (two _ (len ▸ Nat.lt_succ_of_le hi)).trans
    apply Bool.eq_iff_iff.mpr;simpa only [decide_eq_true_eq] using (fr keep).trans (hy.2 i)

def startAt (base n j:Term k):Term k:=base.plus (((plus1 n).times (.constant 2)).times j)
def at_ (base n j:ℕ):ℕ:=base+((n+1)*2)*j
theorem place (base n j:Term k) (v:Fin k→ℕ):(startAt base n j).eval v=at_ (base.eval v) (n.eval v) (j.eval v):=by
  simp only [startAt,at_,plus1,Term.plus,Term.eval,Bin.eval,Term.times_value]
theorem after (base n j:ℕ):at_ base n (j+1)=at_ base n j+(n+1)*2:=by unfold at_;ring
end Paper7.NativeDfsSchedule
#print axioms Paper7.NativeDfsSchedule.written

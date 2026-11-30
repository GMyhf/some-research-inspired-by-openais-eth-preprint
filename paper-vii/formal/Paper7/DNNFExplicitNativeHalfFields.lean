import Paper7.DNNFExplicitNativeChartState
import Paper7.PermissionBareHalfTable

/-! Compact-field searches on the original signed graph return the
actual full baseline class/slot serial for every original occurrence
and every auxiliary wire. -/
namespace Paper7.DNNF.Explicit.CanonicalHost.HalfFields
open NativeLayout PermissionBareRecordRelation PermissionBareHalfTable PermissionBareRecordState
open PermissionBareVacantProgram PermissionBareVacancyLookup PermissionBareVacantRows
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareWholeSlots PermissionBareWireReads
open CanonicalHost

def outer (e:Term 7):Term 9:=e.up.up
def args (v:Fin 7→ℕ) (r y:ℕ):=extend (extend v r) y
def row:Term 9:=(index (k:=7)).up
def value:Term 9:=index
theorem lift_ (e:Term 7) (v:Fin 7→ℕ) (r y:ℕ):(outer e).eval (args v r y)=e.eval v:=by simp only [outer,args,Term.lifted]
theorem indices (v:Fin 7→ℕ) (r y:ℕ):row.eval (args v r y)=r ∧ value.eval (args v r y)=y:=by simp only [row,value,args,Term.lifted,index_value,and_self]
def oldBit (b:Bool):Rel 9:=old (outer start) (outer count) (outer bins) (outer slots) (outer doubled) row value b
def freshBit (b:Bool):Rel 9:=fresh (outer count) (outer padsT) (outer second) (outer n₁) row value b
def predicate:Rel 9:=.or (.or (oldBit false) (oldBit true)) (.or (freshBit false) (freshBit true))

variable (N:ℕ) [NeZero N] (z:Variable N→Bool)
theorem hard (r y:ℕ) (b:Bool):
    (oldBit b).holds (args (values N z) r y) (state N z) (top.eval (values N z)) ↔
      ∃e:Wire N,r=(edgeIndex N (.inl (e,b))).val ∧ y=(halfID N (seats N (.inl (e,b)))).val:=by
  let v:=values N z;let e:=args v r y;let m:=state N z;let es:=endpointPair N
  obtain ⟨K,Q,R,_,_,_,_⟩:=measured N z
  obtain ⟨run,_,_⟩:=(loaded N z).1
  have cols:(outer bins).eval e=buckets N:=(lift_ ..).trans Q
  have rk:(outer slots).eval e=NativeLayout.capacity N:=(lift_ ..).trans R
  have count_:(outer count).eval e=wires N:=(lift_ ..).trans K
  have A:(outer start).eval e=start.eval v:=lift_ ..
  have H:(outer doubled).eval e=NativeLayout.capacity N+NativeLayout.capacity N:=(lift_ ..).trans (congrArg (fun a=>a+a) R)
  have limit:cut ((outer start).eval e) ((outer count).eval e) (buckets N) ((outer slots).eval e)≤top.eval v:=by
    rw [A,lift_,←Q,lift_,←(sizes v).1]
    exact (frontiers v).1.trans (frontiers v).2
  have data_:NativeLayout.returned ((outer slots).eval e) ((outer count).eval e) ((outer start).eval e) es m:=by
    rw [rk,count_,A];exact run
  have fact:=old_iff (outer start) (outer count) (outer bins) (outer slots) (outer doubled) row value b e m
    (top.eval v) (buckets N) es cols limit data_ (by
      rw [rk,count_];intro i;exact fitsOld N i b)
  rw [count_,rk,H,(indices v r y).1,(indices v r y).2] at fact
  apply fact.trans
  constructor
  · rintro ⟨i,le,at_⟩;let w:Wire N:=(wireId N).symm i
    have wi:wireId N w=i:=(wireId N).apply_symm_apply _
    exact ⟨w,by rw [old_number,wi];exact le,by rw [old_id,wi];exact at_⟩
  · rintro ⟨w,h,g⟩;exact ⟨wireId N w,h.trans (old_number N w b),g.trans (old_id N w b)⟩

theorem filler (r y:ℕ) (b:Bool):
    (freshBit b).holds (args (values N z) r y) (state N z) (top.eval (values N z)) ↔
      ∃p:Fin (pads N),r=(edgeIndex N (.inr (p,b))).val ∧ y=(halfID N (seats N (.inr (p,b)))).val:=by
  let v:=values N z;let e:=args v r y;let m:=state N z
  obtain ⟨K,_,_,_,n₁_,pp,_⟩:=measured N z
  have table:=((loaded N z).1).2.2
  have count_:(outer count).eval e=wires N:=(lift_ ..).trans K
  have pad_:(outer padsT).eval e=pads N:=(lift_ ..).trans pp
  have n_:(outer n₁).eval e=arraySize (buckets N) (NativeLayout.capacity N+NativeLayout.capacity N):=
    (lift_ ..).trans (n₁_.trans (array_double N).symm)
  have basis:Table ((outer second).eval e) ((outer n₁).eval e) m (baseFlags N):=by rw [lift_,lift_];exact table
  have rank_:PermissionExposedCompactRank.rank (baseFlags N) ((outer n₁).eval e)=holeNum N:=by rw [n_];rfl
  have fact:=fresh_iff (outer count) (outer padsT) (outer second) (outer n₁) row value b e m (top.eval v) (baseFlags N)
    basis (by rw [lift_,lift_];exact (sizes v).2.2.2.2.le) (by
      rw [pad_,rank_];intro j hj;change j<holeNum N/2 at hj;have bit:b.toNat≤1:=by cases b <;>decide
      omega)
  rw [count_,pad_,n_,(indices v r y).1,(indices v r y).2] at fact
  exact fact.trans ⟨fun ⟨p,le,at_⟩=>⟨p,le.trans (pad_number N p b).symm,at_.trans (pad_id N p b).symm⟩,
    fun ⟨p,le,at_⟩=>⟨p,le.trans (pad_number N p b),at_.trans (pad_id N p b)⟩⟩

theorem unique_ (r y:ℕ) (hr:r<2*S N):
    predicate.holds (args (values N z) r y) (state N z) (top.eval (values N z)) ↔ y=halfSerial N r:=by
  let goal:=fun e:HalfEdge N=>r=(edgeIndex N e).val ∧ y=(halfID N (seats N e)).val
  have all_:(predicate.holds (args (values N z) r y) (state N z) (top.eval (values N z))) ↔ ∃e,goal e:=by
    simp only [predicate,Rel.holds,hard,filler]
    constructor
    · rintro ((⟨e,h⟩|⟨e,h⟩)|(⟨p,h⟩|⟨p,h⟩))
      · exact ⟨.inl (e,false),h⟩
      · exact ⟨.inl (e,true),h⟩
      · exact ⟨.inr (p,false),h⟩
      · exact ⟨.inr (p,true),h⟩
    · rintro ⟨⟨e,b⟩|⟨p,b⟩,at_⟩
      · cases b
        · exact .inl (.inl ⟨_,at_⟩)
        · exact .inl (.inr ⟨_,at_⟩)
      · cases b
        · exact .inr (.inl ⟨_,at_⟩)
        · exact .inr (.inr ⟨_,at_⟩)
  apply all_.trans
  constructor
  · rintro ⟨e,where_,yes⟩;rw [where_,serial];exact yes
  · intro yes;let w:Fin (2*S N):=⟨r,hr⟩;let e:HalfEdge N:=(edgeIndex N).symm w
    have numbered:edgeIndex N e=w:=(edgeIndex N).apply_symm_apply w
    exact ⟨e,(congrArg Fin.val numbered).symm,yes.trans ((congrArg (halfSerial N) (congrArg Fin.val numbered)).symm.trans (serial N e))⟩

end Paper7.DNNF.Explicit.CanonicalHost.HalfFields
#print axioms Paper7.DNNF.Explicit.CanonicalHost.HalfFields.unique_

import Paper7.QuantumMatrixSource
import Paper7.QuantumEndpointBank
import Paper7.QuantumEndpointCriterion
import Paper7.PermissionBarePhysicalArithmetic
import Paper7.NativePhysicalStreamSource

/-! Physical Boolean formulas for both sides of an original gate,
prefix ranks, and absence of any intervening use of a named wire.
The compact graph is read from this one computed bank. -/
namespace Paper7.QuantumEndpointScan
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumIncidenceBank QuantumGateFlags
open QuantumEndpointFile QuantumEndpointBank NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionBarePhysicalField
structure Ready (gs:List (Gate n)) (l c:ℕ) (m:ℤ→Bool):Prop where
  count:gs.length≤l
  ranks:∀(t r:ℕ),t ≤ l → r ≤ l → l+atCount l t r<c ∧ m (l+atCount l t r:ℕ)=decide (r=stages (gs.take t))
  marks:∀(t:ℕ),t<l→∀(i:Fin n)(s:Bool),
    let a:=l+(boundary.eval (fun _:Fin 1=>l)+cell l t s.toNat i.val)
    a<c ∧ m a=mark gs t s i.val
theorem original (gs:List (Gate n)) (x z:Basis n):
    let l:=(write gs x z).length
    Ready gs l (bound.eval (fun _:Fin 1=>l)) (readM gs x z):=by
  let l:=(write gs x z).length;let v:=fun _:Fin 1=>l
  obtain ⟨_,r,m⟩:=content gs x z
  refine ⟨(QuantumMatrixPass.bounds gs x z).2,?_,?_⟩
  · intro t k ht hk;refine ⟨?_,r _ _ ht hk⟩
    have room:=covered l t k ht hk
    change l+atCount l t k<l+(boundary.eval v+cap.eval v);exact Nat.add_lt_add_left (room.trans_le (Nat.le_add_right _ _)) _
  · intro t ht i s;have room:=safe gs x z t ht s i
    refine ⟨?_,m t ht s i⟩
    change l+(boundary.eval v+cell l t s.toNat i.val)<l+(boundary.eval v+cap.eval v)
    exact Nat.add_lt_add_left (Nat.add_lt_add_left room _) _
def inc (t:Term k):=t.plus (.constant 1)
def lt_ (a b:Term k):Rel k:=.pure_ (less a b)
def same (a b:Term k):Rel k:=.pure_ (.eq a b)
def rank (l t r:Term k):Rel k:=.read (rank_ l t r)
def markP (l t i:Term k) (s:Bool):Rel k:=.read (mark_ l t i s)
def any_ (l t i:Term k):Rel k:=.or (markP l t i false) (markP l t i true)
def before (l t d i:Term k):Rel k:=.not (.ex l (.and (lt_ t.up index) (.and (lt_ index d.up) (any_ l.up index i.up))))
theorem rank_ok {gs:List (Gate n)} (l t r:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ) (ready:Ready gs (l.eval v) c m)
    (ht:t.eval v≤l.eval v) (hr:r.eval v≤l.eval v):
    (rank l t r).holds v m c↔r.eval v=stages (gs.take (t.eval v)):=by
  obtain ⟨room,eq⟩:=ready.ranks _ _ ht hr
  change ( _<c ∧ m _=true)↔_;rw [rank_address,eq,decide_eq_true_eq,and_iff_right room]
theorem mark_ok {gs:List (Gate n)} (l t u:Term k) (s:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ) (ready:Ready gs (l.eval v) c m)
    (ht:t.eval v<l.eval v) (i:Fin n) (hi:u.eval v=i.val):
    (markP l t u s).holds v m c↔mark gs (t.eval v) s i.val=true:=by
  obtain ⟨room,eq⟩:=ready.marks _ ht i s
  change (_<c ∧ m _=true)↔_;rw [mark_address,hi,eq,and_iff_right room]
theorem any_ok {gs:List (Gate n)} (l t u:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ) (ready:Ready gs (l.eval v) c m)
    (ht:t.eval v<l.eval v) (i:Fin n) (hi:u.eval v=i.val):
    (any_ l t u).holds v m c↔active gs (t.eval v) i:=by
  change (_∨_)↔∃s:Bool,_
  rw [mark_ok l t u false v m c ready ht i hi,mark_ok l t u true v m c ready ht i hi,Bool.exists_bool]
theorem stages_le (gs:List (Gate n)):stages gs≤gs.length:=by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>cases g <;>simp only [stages,List.length_cons] <;>omega
theorem before_ok {gs:List (Gate n)} (l t d u:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ)
    (ready:Ready gs (l.eval v) c m) (i:Fin n) (hi:u.eval v=i.val):
    (before l t d u).holds v m c ↔ ∀j,t.eval v<j→j<d.eval v→¬active gs j i:=by
  let f:=fun j=>(lt_ t.up index).holds (extend v j) m c ∧ (lt_ index d.up).holds (extend v j) m c ∧ (any_ l.up index u.up).holds (extend v j) m c
  change (¬∃j<l.eval v,f j)↔_
  have form (j:ℕ) (hj:j<l.eval v):f j↔t.eval v<j ∧ j<d.eval v ∧ active gs j i:=by
    have R:Ready gs (l.up.eval (extend v j)) c m:=by rwa [Term.lifted]
    have at_:=any_ok l.up index u.up (extend v j) m c R (by rw [index_value,Term.lifted];exact hj) i (by rw [Term.lifted];exact hi)
    simpa only [f,lt_,Rel.holds,less_,Term.lifted,index_value] using and_congr_right (fun _:t.eval v<j=>and_congr_right (fun _:j<d.eval v=>at_))
  constructor
  · intro no j lo end_ live
    have small: j<l.eval v:=(active_lt gs j i live).trans_le ready.count
    exact no ⟨j,small,(form j small).mpr ⟨lo,end_,live⟩⟩
  · rintro h ⟨j,hj,yes⟩;obtain ⟨lo,hi_,live⟩:=(form j hj).mp yes;exact h j lo hi_ live
#print axioms before_ok
end Paper7.QuantumEndpointScan

import Paper7.BackdoorPhysicalCountState

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches.State
open Explicit Explicit.Scan CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat Public PermissionBareRecordRelation
open NativePhysicalSlots.Stream RankReduction.Physical.GateQueries

def ordinalCell (A N i j:Term k):Term k:=(A.plus (i.times (wide N))).plus j
def on_ (N A i:Term k):Rel k:=
  .and (.read i) (.ex (wide N) (.and (.read (ordinalCell A.up N.up i.up index)) (.read (N.up.plus index))))

theorem digit (m:ℤ→Bool) (a w value:ℕ) (known:view m a w=BitStream.low w value []) (i:ℕ) (hi:i<w):m (a+i:ℕ)=value.testBit i:=by
  rw [view_ofFn,low_digits,List.ofFn_inj] at known;exact congrFun known ⟨i,hi⟩

theorem indicated {B:Support n} {j:ℕ} (N A i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (mask:Line m 0 n (memAt B)) (bits:view m n (n+1)=BitStream.low (n+1) j [])
    (order_:RankBoard m (A.eval v) n (memAt B)) (nv:N.eval v=n) (a:Fin n) (at_:i.eval v=a.val)
    (room:A.eval v+(n+1)*(n+1)≤cap) (low:n+(n+1)≤cap):
    (on_ N A i).holds v m cap ↔ a∈pick B j:=by
  let rank_:=CompactRank.count (memAt B) a.val
  have h:=mask a.val a.isLt;rw [Nat.zero_add,mem_at] at h
  have size_:rank_<n+1:=Nat.lt_succ_of_le ((Ordinal.bound (memAt B) a.val).trans a.isLt.le)
  have mn:a.val<cap:=by have:=a.isLt;omega
  have val_ (p:ℕ) (hp:p<n+1):
      ((ordinalCell A.up N.up i.up index).eval (extend v p)<cap ∧ m ((ordinalCell A.up N.up i.up index).eval (extend v p))=true) ∧
      ((N.up.plus index).eval (extend v p)<cap ∧ m ((N.up.plus index).eval (extend v p))=true)
      ↔ rank_=p ∧ j.testBit p=true:=by
    have addr:(ordinalCell A.up N.up i.up index).eval (extend v p)=A.eval v+a.val*(n+1)+p:=by
      change (A.up.eval (extend v p)+(i.up.times (wide N.up)).eval (extend v p))+index.eval (extend v p)=_
      rw [Term.times_value,Term.lifted,Term.lifted,index_value];change _+i.eval v*(N.up.eval (extend v p)+1)+_=_
      rw [Term.lifted,nv,at_]
    have dat:(N.up.plus index).eval (extend v p)=n+p:=by change N.up.eval (extend v p)+index.eval (extend v p)=_;rw [Term.lifted,index_value,nv]
    have below:= (within (A.eval v) (n+1) (n+1) a.val p (Nat.lt_succ_of_lt a.isLt) hp).trans_le room
    rw [addr,dat,order_ a.val (Nat.lt_succ_of_lt a.isLt) p hp,digit m n (n+1) j bits p hp,decide_eq_true_eq]
    exact ⟨fun h=>⟨h.1.2,h.2.2⟩,fun h=>⟨⟨below,h.1⟩,⟨by omega,h.2⟩⟩⟩
  change (i.eval v<cap ∧ m (i.eval v)=true) ∧ (∃p<(wide N).eval v,_) ↔ _
  rw [selected,at_,h,decide_eq_true_eq,and_iff_right mn]
  apply and_congr_right;intro _
  change (∃p<N.eval v+1,_) ↔ _;rw [nv]
  constructor
  · rintro ⟨p,hp,yes⟩;obtain ⟨eq,one⟩:=(val_ p hp).mp yes;change j.testBit rank_=true;rw [eq];exact one
  · intro yes;exact ⟨rank_,size_,(val_ _ size_).mpr ⟨rfl,yes⟩⟩

end Paper7.QuadraticVerifier.BackdoorCount.Branches.State
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.State.indicated


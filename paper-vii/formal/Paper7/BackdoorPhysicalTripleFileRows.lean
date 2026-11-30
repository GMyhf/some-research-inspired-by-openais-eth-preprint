import Paper7.BackdoorPhysicalTripleFileOrder

namespace Paper7.QuadraticVerifier.BackdoorCount.TripleFile
open NativeBinary CircuitLanguages CircuitLanguages.Preparation NativePhysicalSlots.Stream PermissionBareRecordRelation PermissionBarePhysicalField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def encoding (q:Record n):List Bool:=Fields.unary q.1.val++(Fields.unary q.2.1.val++Fields.unary q.2.2.val)
def unaryPlan (i:Term k):Plan k:=.seq (many i true) (literal [false])
def record_ (i j h:Term k):Plan k:=.seq (unaryPlan i) (.seq (unaryPlan j) (unaryPlan h))
def bit (T i:Term k):Rel k:=.read (T.plus i)
def follows (T i j:Term k):Rel k:=.and (.pure_ (less i j)) (bit T j)
def thirds (N T i j:Term k):Plan k:=times N (.guard_ (follows T.up j.up index) (record_ i.up j.up index))
def seconds (N T i:Term k):Plan k:=times N (.guard_ (follows T.up i.up index) (thirds N.up T.up i.up index))
def rows_ (N T:Term k):Plan k:=times N (.guard_ (bit T.up index) (seconds N.up T.up index))

theorem unary (i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (size:i.eval v≤U):
    text_ U m C (unaryPlan i) v=Fields.unary (i.eval v):=by rw [unaryPlan,text_,many_ _ _ _ _ _ _ size,literal_];rfl

theorem loop (N:Term k) (p:Plan (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (f:Fin n→List Bool) (nv:N.eval v=n) (lim:n≤U)
    (go:∀i:Fin n,text_ U m C p (extend v i.val)=f i):
    text_ U m C (times N p) v=(List.finRange n).flatMap f:=by
  rw [repeat_ _ _ _ _ _ _ (nv ▸ lim),nv,←List.map_coe_finRange n,List.flatMap_map]
  exact List.flatMap_congr (fun i _=>go i)

def Row (m:ℤ→Bool) (a C:ℕ) (U:Support n):Prop:=a+n≤C ∧ ∀i:Fin n,m (a+i.val:ℕ)=decide (i∈U)
theorem at_ (T j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (U:Support n) (i:Fin n) (jv:j.eval v=i.val)
    (row:Row m (T.eval v) C U):(bit T j).holds v m C ↔ i∈U:=by
  change T.eval v+j.eval v<C ∧ m (T.eval v+j.eval v:ℕ)=true ↔ _
  rw [jv,row.2 i,decide_eq_true_eq,and_iff_right (by have h:=row.1;omega)]
theorem after_ (T i j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (U:Support n) (a b:Fin n) (iv:i.eval v=a.val) (jv:j.eval v=b.val)
    (row:Row m (T.eval v) C U):(follows T i j).holds v m C ↔ a<b ∧ b∈U:=by
  change (less i j).holds v ∧ (bit T j).holds v m C ↔ _;rw [less_,at_ T j v m C U b jv row,iv,jv];rfl

def thirdWords (U:Support n) (a b:Fin n):List Bool:=(List.finRange n).flatMap (fun h=>if b<h ∧ h∈U then encoding (a,b,h) else [])
def secondWords (U:Support n) (a:Fin n):List Bool:=(List.finRange n).flatMap (fun b=>if a<b ∧ b∈U then thirdWords U a b else [])
def rowWords (U:Support n):List Bool:=(List.finRange n).flatMap (fun a=>if a∈U then secondWords U a else [])

theorem third_ (N T i j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C H:ℕ) (U:Support n) (a b:Fin n) (nv:N.eval v=n) (iv:i.eval v=a.val) (jv:j.eval v=b.val)
    (row:Row m (T.eval v) C U) (room:n≤H):text_ H m C (thirds N T i j) v=thirdWords U a b:=by
  classical
  apply loop _ _ _ _ _ _ _ nv room;intro g;let y:=extend v g.val;let h:Term (k+1):=index
  have bv:j.up.eval y=b.val:=(Term.lifted ..).trans jv;have av:i.up.eval y=a.val:=(Term.lifted ..).trans iv
  have gh:h.eval y=g.val:=index_value ..
  have agg:Row m (T.up.eval y) C U:=by rw [show T.up.eval y=T.eval v from Term.lifted ..];exact row
  have check:=after_ T.up j.up h y m C U b g bv gh agg
  change (if (follows T.up j.up h).holds y m C then text_ H m C (record_ i.up j.up h) y else [])=_
  by_cases live:b<g ∧ g∈U
  · rw [if_pos (check.mpr live),if_pos live,record_,text_,text_,unary _ _ _ _ _ (by rw [av];omega),unary _ _ _ _ _ (by rw [bv];omega),unary _ _ _ _ _ (by rw [gh];omega),av,bv,gh];rfl
  · rw [if_neg (fun z=>live (check.mp z)),if_neg live]

theorem second_ (N T i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C H:ℕ) (U:Support n) (a:Fin n) (nv:N.eval v=n) (iv:i.eval v=a.val)
    (row:Row m (T.eval v) C U) (room:n≤H):text_ H m C (seconds N T i) v=secondWords U a:=by
  classical
  apply loop _ _ _ _ _ _ _ nv room;intro b;let y:=extend v b.val;let j:Term (k+1):=index
  have av:i.up.eval y=a.val:=(Term.lifted ..).trans iv;have bv:j.eval y=b.val:=index_value ..
  have agg:Row m (T.up.eval y) C U:=by rw [show T.up.eval y=T.eval v from Term.lifted ..];exact row
  have check:=after_ T.up i.up j y m C U a b av bv agg
  change (if (follows T.up i.up j).holds y m C then text_ H m C (thirds N.up T.up i.up j) y else [])=_
  by_cases live:a<b ∧ b∈U
  · rw [if_pos (check.mpr live),if_pos live];exact third_ N.up T.up i.up j y m C H U a b ((Term.lifted ..).trans nv) av bv agg room
  · rw [if_neg (fun z=>live (check.mp z)),if_neg live]

theorem row_ (N T:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C H:ℕ) (U:Support n) (nv:N.eval v=n) (row:Row m (T.eval v) C U) (room:n≤H):
    text_ H m C (rows_ N T) v=rowWords U:=by
  classical
  apply loop _ _ _ _ _ _ _ nv room;intro a;let y:=extend v a.val;let i:Term (k+1):=index
  have av:i.eval y=a.val:=index_value ..
  have agg:Row m (T.up.eval y) C U:=by rw [show T.up.eval y=T.eval v from Term.lifted ..];exact row
  have check:=at_ T.up i y m C U a av agg
  change (if (bit T.up i).holds y m C then text_ H m C (seconds N.up T.up i) y else [])=_
  by_cases live:a∈U
  · rw [if_pos (check.mpr live),if_pos live];exact second_ N.up T.up i y m C H U a ((Term.lifted ..).trans nv) av agg room
  · rw [if_neg (fun z=>live (check.mp z)),if_neg live]

end Paper7.QuadraticVerifier.BackdoorCount.TripleFile
#print axioms Paper7.QuadraticVerifier.BackdoorCount.TripleFile.row_


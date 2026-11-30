import Paper7.QuadraticVerifierPhysicalWalshStores
import Paper7.QuadraticVerifierPhysicalLayout

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter

def slot (base full p : ℕ):ℕ:=base+p*(polyCells full+(full+1))
def room (base full p : ℕ):ℕ:=slot base full p+polyCells full
theorem following (a f p : ℕ):slot a f (p+1)=room a f p+(f+1):=by simp [slot,room,Nat.succ_mul,Nat.add_assoc]
theorem slot_le (a f p : ℕ):slot a f p≤slot a f (p+1):=by rw [following,room];omega

def slotT (A F p : Term k):=A.plus (p.times ((widthT F).plus (successor F)))
def roomT (A F p : Term k):=(slotT A F p).plus (widthT F)
theorem slot_eq (A F p : Term k) (v : Fin k→ℕ):(slotT A F p).eval v=slot (A.eval v) (F.eval v) (p.eval v):=by
  simp only [slotT,slot,successor,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value]
theorem room_eq (A F p : Term k) (v : Fin k→ℕ):(roomT A F p).eval v=room (A.eval v) (F.eval v) (p.eval v):=by
  change (slotT A F p).eval v+(widthT F).eval v=_;rw [slot_eq,width_value];rfl

structure State (m : ℤ→Bool) (a f p : ℕ) (q : Poly n) (w : Power):Prop where
  row : Stored m (slot a f (p+1)) (slot a f p) q
  weight : Bits m (slot a f (p+1)) (room a f p) (f+1) w

def stage (A F p : Term k):Family k:=
  let u:=successor p;let M:=F.minus u;let src:=slotT A F p;let dest:=slotT A F u
  .seq (writeNext M src dest) (writeWeight (successor F) M src (roomT A F p) (roomT A F u))

theorem performed (A F P : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (a full p : ℕ) (q : Poly (n+1)) (w : Power)
    (base:A.eval v=a) (fv:F.eval v=full) (pv:P.eval v=p) (total:p+(n+1)=full) (initial:State old a full p q w):
    let out:=rows 0 old ((stage A F P).rows v)
    State out a full (p+1) (next q) (advance (gain q) w) ∧ agree (slot a full (p+1)) out old:=by
  let U:=successor P;let M:=F.minus U;let src:=slotT A F P;let dest:=slotT A F U
  let mag:=roomT A F P;let target:=roomT A F U;let W:=successor F
  have post:U.eval v=p+1:=old_dim P v pv
  have dim:M.eval v=n:=by change F.eval v-U.eval v=n;rw [fv,post];omega
  have sz:W.eval v=full+1:=old_dim F v fv
  have s:src.eval v=slot a full p:=by rw [slot_eq,base,fv,pv]
  have t:dest.eval v=slot a full (p+1):=by rw [slot_eq,base,fv,post]
  have g:mag.eval v=room a full p:=by rw [room_eq,base,fv,pv]
  have e:target.eval v=room a full (p+1):=by rw [room_eq,base,fv,post]
  have nextEnd:target.eval v+W.eval v=slot a full ((p+1)+1):=by rw [e,sz,following]
  have enough:dest.eval v+polyCells n≤target.eval v:=by rw [t,e,room];exact Nat.add_le_add_left (Layout.monotone (by omega)) _
  have later:dest.eval v≤target.eval v:=by omega
  let mid:=rows 0 old ((writeNext M src dest).rows v)
  have first:=write_next M src dest v old q dim (by rw [s,t];exact initial.row)
  have r:Stored mid (target.eval v) (src.eval v) q:=lift_stored (by rw [s,t];exact initial.row)
    (fun i h=>(first.2 i h).symm) later
  have d:Bits mid (target.eval v) (mag.eval v) (W.eval v) w:=retain (by rw [g,t,sz];exact initial.weight)
    (fun i h=>(first.2 i h).symm) later
  let end_:=rows 0 mid ((writeWeight W M src mag target).rows v)
  have second:=write_weight W M src mag target v mid q w r d dim
  have newRow:Stored end_ (slot a full ((p+1)+1)) (slot a full (p+1)) (next q):=by
    rw [←t,←nextEnd];apply lift_stored first.1
    · exact fun i h=>(second.2 i (h.trans_le enough)).symm
    · omega
  have digits:=second.1;rw [nextEnd,e,sz] at digits
  have keep:agree (slot a full (p+1)) end_ old:=by
    intro i hi;have h:i<dest.eval v:=hi.trans_eq t.symm
    exact (second.2 i (h.trans_le later)).trans (first.2 i h)
  have all_:State end_ a full (p+1) (next q) (advance (gain q) w) ∧ agree (slot a full (p+1)) end_ old:=⟨⟨newRow,digits⟩,keep⟩
  simpa only [stage,Family.rows,Flat.rows_append] using all_

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.performed


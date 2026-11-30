import Paper7.CircuitBlocksBoundaryLinkBank
import Paper7.CircuitBlocksBoundaryEndpoints
import Paper7.NativeGraphQueryPortion
import Paper7.NativePhysicalStreamFile

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF NativeBinary CircuitLanguages.Relativized
open NativePhysicalSlots.Stream NativePhysicalSlots.File NativeGraphQuery PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.GateQueries

def succT (x : Term k):=x.plus (.constant 1)
def lookup (base n t : Term k):Rel (k+1):=.read (numbered base.up (succT n).up t.up index)
def bindRank (base n t : Term k) (rest : Plan (k+1)):Plan k:=bind_ (succT n) (lookup base n t) rest

theorem rank_bind (base n t : Term k) (rest : Plan (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) (cap U : ℕ) (f : ℕ→Bool)
    (small:t.eval v≤n.eval v) (room:n.eval v+1≤U) (fits:base.eval v+(n.eval v+1)*(n.eval v+1)≤cap)
    (book:RankBoard m (base.eval v) (n.eval v) f):
    text_ U m cap (bindRank base n t rest) v=text_ U m cap rest (extend v (CompactRank.count f (t.eval v))):=by
  apply bound_choice (succT n) (lookup base n t) rest
  · have:=Ordinal.bound f (t.eval v);change _<n.eval v+1;omega
  · exact room
  · intro j hj;change j<n.eval v+1 at hj
    let z:=extend v j;let addr:=numbered base.up (succT n).up t.up index
    have where_:addr.eval z=base.eval v+t.eval v*(n.eval v+1)+j:=by simp only [addr,z,numbered_value,Term.lifted,index_value];rfl
    change (addr.eval z<cap∧m (addr.eval z)=true)↔j=CompactRank.count f (t.eval v)
    have safe:base.eval v+t.eval v*(n.eval v+1)+j<cap:=(within _ (n.eval v+1) _ _ _ (by omega) hj).trans_le fits
    rw [where_,and_iff_right safe,book _ (by omega) _ hj,decide_eq_true_eq];exact eq_comm

def bindWidth (pow lim x : Term k) (rest : Plan (k+1)):Plan k:=bind_ (succT lim) (widthAt pow.up lim.up x.up index) rest
theorem width_bind (pow lim x : Term k) (rest : Plan (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) (cap U : ℕ)
    (book:Powers m (pow.eval v) (lim.eval v) cap) (bound:x.eval v≤lim.eval v) (room:lim.eval v+1≤U):
    text_ U m cap (bindWidth pow lim x rest) v=text_ U m cap rest (extend v (x.eval v).size):=by
  apply bound_choice (succT lim) (widthAt pow.up lim.up x.up index) rest
  · change (x.eval v).size<lim.eval v+1;have h: (x.eval v).size≤x.eval v:=Nat.size_le.mpr Nat.lt_two_pow_self;omega
  · exact room
  · intro i hi;change i<lim.eval v+1 at hi
    simpa only [Term.lifted,index_value] using measured_width pow.up lim.up x.up index (extend v i) m cap
      (by simpa only [Term.lifted] using book) (by rw [index_value,Term.lifted];omega) (by simpa only [Term.lifted] using bound)

def modRel (x b : Term k):Rel (k+1):=.ex ((succT x).up) (.pure_ (.eq (index.up.plus (index.times b.up.up)) x.up.up))
def bindMod (x b : Term k) (rest : Plan (k+1)):Plan k:=bind_ b (modRel x b) rest

theorem mod_bind (x b : Term k) (rest : Plan (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) (cap U : ℕ)
    (nz:0<b.eval v) (room:b.eval v≤U):
    text_ U m cap (bindMod x b rest) v=text_ U m cap rest (extend v (x.eval v%b.eval v)):=by
  apply bound_choice b (modRel x b) rest _ _ _ _ _ (Nat.mod_lt _ nz) room;intro i hi
  simp only [modRel,Rel.holds,Test.holds,Term.lifted,Term.plus,Term.eval,Bin.eval,Term.times_value,index_value]
  change (∃q<x.eval v+1,i+q*b.eval v=x.eval v)↔i=x.eval v%b.eval v
  constructor
  · rintro ⟨q,_,eq⟩;rw [←eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
  · rintro rfl;exact ⟨x.eval v/b.eval v,Nat.lt_succ_of_le (Nat.div_le_self ..),by rw [Nat.mul_comm,Nat.mod_add_div]⟩

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.rank_bind
#print axioms Paper7.CircuitBlocks.Boundary.Emit.width_bind


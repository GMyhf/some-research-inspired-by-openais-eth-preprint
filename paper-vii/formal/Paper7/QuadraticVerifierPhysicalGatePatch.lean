import Paper7.QuadraticVerifierPhysicalGateLabels
import Paper7.QuadraticVerifierPhysicalGateMarking
import Paper7.QuadraticVerifierPhysicalGateSpelling
import Paper7.QuadraticVerifierPhysicalArrays

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SharedCircuit TruthCNF CircuitEncoding NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def numbered (mat G s j : Term k):=(mat.plus (s.times G)).plus j
theorem numbered_value (mat G s j : Term k) (v : Fin k→ℕ):(numbered mat G s j).eval v=mat.eval v+s.eval v*G.eval v+j.eval v:=by
  simp only [numbered,Term.plus,Term.eval,Bin.eval,Term.times_value]
theorem within (b T G i j : ℕ) (hi:i<T) (hj:j<G):b+i*G+j<b+T*G:=by
  have v:=Nat.mul_le_mul_right G hi;rw [Nat.succ_mul] at v;omega

def sparse (a b j : Term k):Formula k:=binary (· ^^ ·) (eqBit a j) (eqBit b j)
theorem sparse_value (a b j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (dst : ℕ):
    (sparse a b j).Yields v m dst (light (a.eval v) (b.eval v) (j.eval v)):=
  binary_results _ _ _ (equality ..) (equality ..)

def scan (T G mat row gate : Term k) (field : Formula (k+1)):Formula k:=
  let s:=last k
  Formula.any T (binary (· && ·) (.bit (numbered mat.up G.up s gate.up)) (whenEq s row.up (.fixed false) field))

def Ranked (m : ℤ→Bool) (mat T G : ℕ) (id_ : ℕ→ℕ):Prop:=
  ∀s<T,∀j<G,m (mat+s*G+j:ℕ)=decide (id_ s=j)

theorem scanned (T G mat row gate : Term k) (field : Formula (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool)
    (dst : ℕ) (id_ : ℕ→ℕ) (q : ℕ→Bool) (fit : mat.eval v+T.eval v*G.eval v≤dst)
    (raw : Ranked m (mat.eval v) (T.eval v) (G.eval v) id_) (h : gate.eval v<G.eval v)
    (val_ : ∀s<T.eval v,field.Yields (CounterCode.Stmt.Emitter.extend v s) m dst (q s)):
    (scan T G mat row gate field).Yields v m dst (aggregate (T.eval v) id_ (row.eval v) (gate.eval v) q):=by
  apply any_results;intro s hs
  let v':=CounterCode.Stmt.Emitter.extend v s
  have idx:(numbered mat.up G.up (last k) gate.up).eval v'=mat.eval v+s*G.eval v+gate.eval v:=by
    simp only [numbered_value,v',Term.lifted,last_value]
  apply binary_results
  · exact bit_yields _ _ _ (idx ▸ (within _ _ _ _ _ hs h).trans_le fit) (idx ▸ raw s hs _ h)
  · simpa only [v',last_value,Term.lifted] using lift_eq (last k) row.up (.fixed false) field
       (fixed_yields false v' m dst) (val_ s hs)

def changed (T G W B mat from_ row a b gate j : Term k):Formula k:=
  let stride:=(.constant 6:Term k).plus ((.constant 2:Term k).times B)
  let hit:=scan T G mat row gate (.fixed true)
  let data:=scan T G mat row gate (sparse a.up b.up (W.up.plus (last k)))
  choose hit (whenEq j (.constant 2) data (.fixed false)) (.bit (numbered from_ stride gate j))

theorem patched (T G W B mat from_ row a b gate j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (dst : ℕ) (c : Fin g→Bool) (q : Fin g) (old : List Bool)
    (t : T.eval v=SelectedIndex.count c) (g_ : G.eval v=g) (gate_ : gate.eval v=q.val)
    (fit : mat.eval v+T.eval v*G.eval v≤dst) (raw : Ranked m (mat.eval v) (T.eval v) (G.eval v) (name c))
    (loc : from_.eval v+G.eval v*(6+2*B.eval v)≤dst) (bit : j.eval v<6+2*B.eval v)
    (data_ : m (from_.eval v+q.val*(6+2*B.eval v)+j.eval v:ℕ)=byte old (j.eval v)):
    let d:=fun s=>light (a.eval v) (b.eval v) (W.eval v+s)
    (changed T G W B mat from_ row a b gate j).Yields v m dst (byte (match replacement c d (row.eval v) q with
      | none=>old | some x=>constantPage (B.eval v) x) (j.eval v)):=by
  let d:=fun s=>light (a.eval v) (b.eval v) (W.eval v+s)
  let D:=sparse a.up b.up (W.up.plus (last k))
  have hg:gate.eval v<G.eval v:=gate_ ▸ g_ ▸ q.isLt
  have y:=scanned T G mat row gate (.fixed true) v m dst (name c) (fun _=>true) fit raw hg (fun _ _=>fixed_yields ..)
  have z:=scanned T G mat row gate D v m dst (name c) d fit raw hg (fun s _=>by
    simpa only [D,d,Term.plus,Term.eval,Bin.eval,last_value,Term.lifted] using sparse_value a.up b.up (W.up.plus (last k)) (CounterCode.Stmt.Emitter.extend v s) m dst)
  rw [t,gate_,active c q (row.eval v) d] at y;rw [t,gate_,aggregated] at z
  have cond:=lift_eq j (.constant 2) _ (.fixed false) z (fixed_yields false v m dst)
  let stride:=(.constant 6:Term k).plus ((.constant 2:Term k).times B)
  have idx:(numbered from_ stride gate j).eval v=from_.eval v+q.val*(6+2*B.eval v)+j.eval v:=by
    rw [numbered_value,gate_];simp only [stride,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have origin:=bit_yields (numbered from_ stride gate j) v m (dst:=dst)
    (idx ▸ (within _ _ _ _ _ (g_ ▸ q.isLt) bit).trans_le loc) (idx ▸ data_)
  have all_:=choose_yields _ _ _ y cond origin
  change (changed T G W B mat from_ row a b gate j).Yields v m dst _ at all_
  change (changed T G W B mat from_ row a b gate j).Yields v m dst (byte (match replacement c d (row.eval v) q with | none=>old | some x=>constantPage (B.eval v) x) (j.eval v))
  cases h:replacement c d (row.eval v) q with
  | none=>simpa [h] using all_
  | some x=>simpa [h,Term.eval,constant_byte] using all_

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.patched

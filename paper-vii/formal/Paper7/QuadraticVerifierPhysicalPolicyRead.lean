import Paper7.QuadraticVerifierPhysicalPolicyRecords
import Paper7.QuadraticVerifierPhysicalGateState
import Paper7.QuadraticVerifierPhysicalGatePatch

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

structure Read (m : ℤ→Bool) (a B : ℕ) (r : Record):Prop where
  head_ : view m a 6=r.header
  left_ : ExplicitAddress.numeric m (a+6) B=r.l
  right_ : ExplicitAddress.numeric m (a+6+B) B=r.r

theorem small (p : Program (Gate (Fin w)) n) (i : Fin n):(info p i).l<w+n ∧ (info p i).r<w+n:=by
  induction p with
  | empty=>exact i.elim0
  | @push n p g ih=>cases i using Fin.cases with
    | zero=>cases g with
      | input j=>exact ⟨by change j.val<w+(n+1);omega,by change 0<w+(n+1);omega⟩
      | constant _=>exact ⟨by change 0<w+(n+1);omega,by change 0<w+(n+1);omega⟩
      | binary _ a b=>exact ⟨by change w+a.val<w+(n+1);omega,by change w+b.val<w+(n+1);omega⟩
    | succ j=>exact ⟨(ih j).1.trans_le (by omega),(ih j).2.trans_le (by omega)⟩

theorem read (p : Program (Gate (Fin w)) n) (i : Fin n) (m : ℤ→Bool) (a B : ℕ)
    (capacity : w+n≤2^B) (raw : view m a (n*(6+2*B))=Code.block B (table p (fun _=>none))):
    Read m (a+i.val*(6+2*B)) B (info p i):=by
  let b:=a+i.val*(6+2*B);let r:=info p i
  have page_:=((pages B (table p (fun _=>none)) m a).mp raw) i;rw [spelling] at page_
  have length_:(r.spell B).length=6+2*B:=by simp [Record.spell,Record.header,Code.field_length];omega
  have full_:view m b (r.header++(Code.field B r.l++Code.field B r.r)).length=(r.header++(Code.field B r.l++Code.field B r.r)):=by
    change view m b (r.spell B).length=r.spell B;rw [length_];exact page_
  obtain ⟨h,t⟩:=view_split m b r.header _ full_
  have len:r.header.length=6:=rfl
  rw [len] at h t;obtain ⟨l,r'⟩:=view_split m (b+6) (Code.field B r.l) (Code.field B r.r) t
  rw [Code.field_length] at l;rw [Code.field_length,Code.field_length] at r'
  exact ⟨h,ExplicitFile.numeric_field _ _ _ _ l ((small p i).1.trans_le capacity),ExplicitFile.numeric_field _ _ _ _ r' ((small p i).2.trans_le capacity)⟩

def atByte (a : Term k) (n : ℕ):Formula k:=.bit (a.plus (.constant n))
def flag (a : Term k):Formula k:=binary (· && ·) (atByte a 0)
  (binary (· ^^ ·) (binary (· ^^ ·) (atByte a 2) (atByte a 3)) (binary (· ^^ ·) (atByte a 4) (atByte a 5)))

theorem record_byte (a : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (r : Record) (B dst : ℕ)
    (loaded : Read m (a.eval v) B r) (space : a.eval v+6≤dst) (i : ℕ) (hi : i<6):
    (atByte a i).Yields v m dst (byte r.header i):=
  bit_yields _ _ _ (by change a.eval v+i<dst;omega) (byte_view _ _ _ _ loaded.head_ i hi)

theorem flag_value (a : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (r : Record) (B dst : ℕ)
    (loaded : Read m (a.eval v) B r) (space : a.eval v+6≤dst):(flag a).Yields v m dst r.nl:=by
  let one:=record_byte a v m r B dst loaded space
  exact binary_results _ _ _ (one 0 (by decide)) (binary_results _ _ _ (binary_results _ _ _ (one 2 (by decide)) (one 3 (by decide)))
    (binary_results _ _ _ (one 4 (by decide)) (one 5 (by decide))))

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.read


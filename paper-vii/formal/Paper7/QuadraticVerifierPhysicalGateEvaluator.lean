import Paper7.QuadraticVerifierPhysicalGatePatch

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SharedCircuit CircuitEncoding TruthCNF NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter

theorem decoded (p : Program (Op (Fin w)) g) (m : ℤ→Bool) (B first_ : ℕ) (room : w+g≤2^B)
    (bytes_ : view m first_ (g*(6+2*B))=Code.block B p):
    ExplicitFile.decode w (ExplicitFile.source m g B first_) g=some p:=by
  have read_:=ExplicitFile.read_table m w g B first_ g le_rfl []
  simp only [Nat.sub_self,Nat.zero_mul,Nat.add_zero,bytes_] at read_
  rw [Code.block_roundtrip B p room []] at read_
  cases e:ExplicitFile.decode w (ExplicitFile.source m g B first_) g with
  | none=>simp [e] at read_
  | some q=>simpa only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq,and_true] using read_.symm

theorem gateIndex_lt (base g : ℕ) (j : Fin g):ExplicitFile.index_ base g j.val<base+6*g:=by
  have prior:g-(j.val+1)<g:=by have:=j.isLt;omega
  unfold ExplicitFile.index_;omega

theorem executed (W G B base y first_ : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (p : Program (Op (Fin w)) g) (x : Fin w→Bool)
    (w_ : W.eval v=w) (g_ : G.eval v=g) (room : w+g≤2^(B.eval v))
    (inputs : y.eval v+w≤base.eval v) (fit : first_.eval v+g*(6+2*B.eval v)≤base.eval v)
    (raw : view m (first_.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) p)
    (file_ : ∀i : Fin w,m (y.eval v+i.val:ℕ)=x i):
    let out:=rows 0 m ((ExplicitFile.process W G B base y first_).rows v)
    (∀j : Fin g,out (ExplicitFile.index_ (base.eval v) g j.val)=(p.run (Op.value x)) j) ∧ agree (base.eval v) out m:=by
  let a:=base.eval v;let Y:=y.eval v;let from_:=first_.eval v;let b:=B.eval v
  let trial:=ExplicitFile.trial w g b a Y from_ m g
  have call_:=ExplicitFile.table_run W G B base y first_ v m m (w_ ▸ inputs) (w_ ▸ (by omega : w≤base.eval v)) (g_ ▸ fit) (fun _ _=>rfl)
  rw [g_,w_] at call_
  have state:=ExplicitFile.state m w g b a Y from_ inputs fit g le_rfl
  have code_:=decoded p m b from_ room raw
  have source_:ResidueSlices.rawBits m Y w=x:=funext file_
  have sim (j : Fin g):trial (ExplicitFile.index_ a g j.val)=(p.run (Op.value x)) j:=by
    rw [←source_];exact state.2.2 p code_ j
  exact ⟨fun j=>(call_ _ (gateIndex_lt a g j)).trans (sim j),fun i hi=>(call_ i (by omega)).trans (ExplicitFile.original_prefix w g b a Y from_ m g i hi)⟩

def assign (W a b y : Term k):Family k:=
  writeRect (.constant 1) W y (sparse a.up.up.up b.up.up.up (Cuboid.column k))
theorem assigned (W a b y : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    let out:=rows 0 m ((assign W a b y).rows v)
    (∀i<W.eval v,out (y.eval v+i:ℕ)=light (a.eval v) (b.eval v) i) ∧ agree (y.eval v) out m:=by
  have go:=array (.constant 1) W y _ v m (fun _ i=>light (a.eval v) (b.eval v) i) (by
    intro mem _ r _ j _
    simpa only [Cuboid.raised,(Cuboid.selections v 0 r j).2.2] using sparse_value a.up.up.up b.up.up.up (Cuboid.column k)
      (Cuboid.env v 0 r j) mem (y.eval v+r*W.eval v+j))
  exact ⟨fun i hi=>by simpa only [Nat.zero_mul,Nat.add_zero] using go.1 0 Nat.zero_lt_one i hi,go.2⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.executed
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.assigned

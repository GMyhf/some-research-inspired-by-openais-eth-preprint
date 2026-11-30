import Paper7.CircuitBlocksBoundaryRecipients

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def exportedBit (b : ℕ) (foreign_ : ℕ→ℕ→Bool) (s : ℕ):Bool:=(List.range b).any (foreign_ s)
def pinBit (b : ℕ) (own foreign_ : ℕ→ℕ→Bool) (s j : ℕ):Bool:=exportedBit b foreign_ s && (own s j || foreign_ s j)
abbrev foreign_ (O : Owners w g b) (p : Program (Gate (Fin w)) g):=foreignBit w g (realOwner O) (valueAt p)
abbrev pinned (O : Owners w g b) (p : Program (Gate (Fin w)) g):=pinBit b (realOwner O) (foreign_ O p)

theorem export_correct (O : Owners w g b) (p : Program (Gate (Fin w)) g) (s : Signal w g):
    exportedBit b (foreign_ O p) (addr s)=exported O p s:=by
  apply Bool.eq_iff_iff.mpr;rw [exportedBit,List.any_eq_true,exports]
  constructor
  · rintro ⟨i,hi,h⟩;let I:Fin b:=⟨i,List.mem_range.mp hi⟩
    exact ⟨I,(foreign_correct O p s I).symm.trans h⟩
  · rintro ⟨i,h⟩;exact ⟨i.val,List.mem_range.mpr i.isLt,(foreign_correct O p s i).trans h⟩

theorem pin_correct (O : Owners w g b) (p : Program (Gate (Fin w)) g) (s : Signal w g) (j : Fin b):
    pinned O p (addr s) j.val=(exported O p s && (decide (producer O s=j) || consumer O p s j)):=by
  unfold pinned pinBit;rw [export_correct,show foreign_ O p (addr s) j.val=consumer O p s j from foreign_correct O p s j];simp only [realOwner,name_at,Fin.val_inj]

theorem port_correct (O : Owners w g b) (p : Program (Gate (Fin w)) g) (q : (placement O p).Port) (j : Fin b):
    pinned O p (addr (signal O p q)) j.val=true↔j∈roster O p q:=by
  have hx:exported O p (signal O p q)=true:=by cases q with | inl i=>exact i.property | inr i=>exact i.property
  rw [pin_correct,hx,Bool.true_and,roster,List.mem_filter];exact ⟨fun h=>⟨List.mem_finRange _,h⟩,And.right⟩

def pinFormula (K O F S J : Term k):Formula k:=
  let exports:=Formula.any K (cell F.up K.up S.up (last k))
  binary (· && ·) exports (binary (· || ·) (cell O K S J) (cell F K S J))

theorem pin_value (K O F S J : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (dst u : ℕ)
    (own foreign_ : ℕ→ℕ→Bool) (s:S.eval v<u) (j:J.eval v<K.eval v)
    (ownSpace:O.eval v+u*K.eval v≤dst) (foreignSpace:F.eval v+u*K.eval v≤dst)
    (owners:Board m (O.eval v) u (K.eval v) own) (recvs:Board m (F.eval v) u (K.eval v) foreign_):
    (pinFormula K O F S J).Yields v m dst (pinBit (K.eval v) own foreign_ (S.eval v) (J.eval v)):=by
  apply binary_results
  · apply any_results;intro i hi
    exact at_cell F.up K.up S.up (last k) _ m dst _ _ _ _ _ foreign_ (Term.lifted ..) (Term.lifted ..) (Term.lifted ..) (last_value ..) s hi foreignSpace recvs
  · exact binary_results _ _ _ (at_cell O K S J v m dst _ _ _ _ _ own rfl rfl rfl rfl s j ownSpace owners)
      (at_cell F K S J v m dst _ _ _ _ _ foreign_ rfl rfl rfl rfl s j foreignSpace recvs)

def pinGrid (U K O F H : Term k):Family k:=storeGrid U K H (pinFormula K.up.up O.up.up F.up.up (line k) (col k))

theorem pins_written (U K O F H : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (own foreign_ : ℕ→ℕ→Bool)
    (ownSpace:O.eval v+U.eval v*K.eval v≤H.eval v) (foreignSpace:F.eval v+U.eval v*K.eval v≤H.eval v)
    (owners:Board m (O.eval v) (U.eval v) (K.eval v) own) (recvs:Board m (F.eval v) (U.eval v) (K.eval v) foreign_):
    Frames m (H.eval v) (K.eval v) (U.eval v) (pinBit (K.eval v) own foreign_) (rows 0 m ((pinGrid U K O F H).rows v)):=by
  apply stored_grid;intro i hi j hj
  simpa only [twice,li,co] using pin_value K.up.up O.up.up F.up.up (line k) (col k) (inside v i j) m (H.eval v) (U.eval v) own foreign_
    (by simpa only [li] using hi) (by simpa only [co,twice] using hj) (by simpa only [twice] using ownSpace)
    (by simpa only [twice] using foreignSpace) (by simpa only [twice] using owners) (by simpa only [twice] using recvs)

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.pins_written


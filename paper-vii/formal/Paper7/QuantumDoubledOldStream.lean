import Paper7.QuantumDoubledPortStream

/-! The two internal edge lists retain the four original gate-port
positions in every chronological block, with the layer offset added
to both actual vertex fields. -/
noncomputable section
namespace Paper7.QuantumDoubledStream
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumEndpointFile QuantumEndpointScan QuantumDoubledNames QuantumRawEdgeRows
open QuantumMeasuredFlags NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public NativeBinary
def group (T l N G O R:Term k) (s:Bool):Plan k:=.seq (port T l N G O R s false false) (.seq (port T l N G O R s true false)
  (.seq (port T l N G O R s false true) (port T l N G O R s true true)))
def internal (T l N G O:Term k) (s:Bool):Plan k:=times G (group T.up l.up N.up G.up O.up index s)
def block (gs:List (Gate n)) (s:Bool) (f:ℕ→List Bool) (j:ℕ):List Bool:=
  let b:=offset s (base gs);f (b+(4*j))++(f (b+(4*j+1))++(f (b+(4*j+2))++f (b+(4*j+3))))
theorem blocks_ (gs:List (Gate n)) (s:Bool) (f:ℕ→List Bool):
    oldRows (base gs) s f=(List.range (stages gs)).flatMap (block gs s f):=by
  let E:=stages gs;let b:=offset s (base gs)
  change (List.range (4*E)).flatMap (fun i=>f (b+i))=_
  rw [Nat.mul_comm 4 E,range_blocks,List.flatMap_assoc];apply List.flatMap_congr;intro j _
  change f (b+(j*4+0))++(f (b+(j*4+1))++(f (b+(j*4+2))++(f (b+(j*4+3))++[])))=_
  simp only [Nat.add_zero,List.append_nil,Nat.mul_comm j 4,block,b]
theorem group_ {gs:List (Gate n)} {J:Finset (Fin n)} (T l N G O R:Term k) (s:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (U C B:ℕ)
    (checked:Checked gs J (l.eval v) (T.eval v) B C m) (r:Fin (stages gs)) (n_:N.eval v=n) (g_:G.eval v=stages gs)
    (o_:O.eval v=opens gs J) (r_:R.eval v=r.val) (cap:nodes gs+nodes gs+opens gs J<U) (x z:Basis n):
    text_ U m C (group T l N G O R s) v=block gs s (entry gs x z J) r.val:=by
  have h (a b:Bool):=printed T l N G O R s a b v m U C B checked r n_ g_ o_ r_ cap x z
  simp only [group,text_,h];rfl
theorem internal_ {gs:List (Gate n)} {J:Finset (Fin n)} (T l N G O:Term k) (s:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (U C B:ℕ)
    (checked:Checked gs J (l.eval v) (T.eval v) B C m) (n_:N.eval v=n) (g_:G.eval v=stages gs)
    (o_:O.eval v=opens gs J) (cap:nodes gs+nodes gs+opens gs J<U) (x z:Basis n):
    text_ U m C (internal T l N G O s) v=oldRows (base gs) s (entry gs x z J):=by
  have fit:G.eval v≤U:=by rw [g_];unfold nodes at cap;omega
  rw [internal,repeat_ _ _ _ _ _ _ fit,g_,blocks_]
  apply List.flatMap_congr;intro j hj;let r:Fin (stages gs):=⟨j,List.mem_range.mp hj⟩
  exact group_ T.up l.up N.up G.up O.up index s (extend v j) m U C B
    (by rw [Term.lifted,Term.lifted];exact checked) r ((Term.lifted ..).trans n_) ((Term.lifted ..).trans g_)
    ((Term.lifted ..).trans o_) (index_value ..) cap x z
#print axioms internal_
end Paper7.QuantumDoubledStream
end

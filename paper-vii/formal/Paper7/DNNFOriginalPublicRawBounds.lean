import Paper7.DNNFOriginalPublicRawBlueprint
import Paper7.DNNFOriginalPublicStableFilter

/-! Every requested original-bank bit and local truth row lies in the
charged terminal interval. A numeric bag bound never depends on the
size of the declared variable universe. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagScan SourceTape.BagSource.LocalTables

theorem bag_events (s : Shape V) : (paths s).length≤(postorder s).length:=by
  induction s with
  | bag=>rfl
  | attach l r hl hr=>simp only [paths,List.length_append,List.length_map,postorder,List.length_cons,List.length_nil];omega

theorem work_bound (n masks : Term d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ)
    (len:n.eval v=originalSize s F w) (mask:masks.eval v=2^w) : workAddr s F w≤(localCost n masks).eval v:=by
  let N:=n.eval v+masks.eval v
  have size_:n.eval v=inputLength s F+addressWidth m+w:=len.trans (size_eq ..)
  have ll:inputLength s F≤N:=by dsimp [N];omega
  have aa:addressWidth m≤N:=by dsimp [N];omega
  have ww:w≤N:=by dsimp [N];omega
  have rr:2^w≤N:=by dsimp [N];omega
  have ee:=OriginExecution.event_limit s F
  change (preorder s).length≤ inputLength s F at ee
  have bb: (paths s).length≤N:=(bag_events s).trans ((PrefixFile.counts s) ▸ (ee.trans ll))
  have coarse : workAddr s F w≤N+N*((N+1)*(N+1)+17+11*N)+N*(N+N)+N*N:=by
    change inputLength s F+(paths s).length*((w+1)*(addressWidth m+1)+17+11*addressWidth m)+w*(2^w+2^w)+(paths s).length*2^w≤_
    gcongr
  have high:N+N*((N+1)*(N+1)+17+11*N)+N*(N+N)+N*N≤100*(((N+2)*(N+2))*((N+2)*(N+2))):=by ring_nf;omega
  have local_ : workAddr s F w≤(spare n masks).eval v:=by
    simpa only [spare,Term.times_value,Term.plus,Term.eval,Bin.eval,N] using coarse.trans high
  exact local_.trans (Nat.le_add_left ..)

theorem sorted_pins (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ)
    (conn : s.asTree.connected) (primal : s.asTree.primal F) (fit : ∀i,(s.asTree.atBag i).card≤w)
    (k : Fin (paths s).length) (raw : List (Fin m)) (hit : bagAt s ((paths s).get k)=some raw) :
    StableFilter.BankAt (complete s F w) (bankPos s F w k.val) w (nameList raw):=by
  have stable:=(local_values s F w conn primal fit).1.1
  have data:=at_ordinal s F w k raw hit
  intro u hu j hj
  have bound:=inside_bank s (inputLength s F) (addressWidth m) w k ⟨u,hu⟩
  have low:StableFilter.cell (bankPos s F w k.val) (addressWidth m) u j<basis s F w:=by
    change location (after (inputLength s F) (addressWidth m) w k.val) (addressWidth m) u+j<ClauseScan.tableBase s (inputLength s F) (addressWidth m) w
    change location (after (inputLength s F) (addressWidth m) w k.val) (addressWidth m) u+1+addressWidth m≤ClauseScan.tableBase s (inputLength s F) (addressWidth m) w at bound
    omega
  apply (stable _ low).trans
  cases j with
  | zero=>exact data ⟨u,hu⟩ .present
  | succ j=>
    have digits:j<addressWidth m:=by omega
    have seen:=data ⟨u,hu⟩ (.bit ⟨j,digits⟩)
    apply seen.trans
    change (wordValue (Equiv.refl (Fin m)) ((nameList raw)[u]?)).testBit j=((nameList raw)[u]?).elim false (fun v=>v.val.testBit j)
    cases (nameList raw)[u]? with
    | none=>simp [wordValue]
    | some x=>rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.sorted_pins

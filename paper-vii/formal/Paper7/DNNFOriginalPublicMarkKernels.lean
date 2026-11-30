import Paper7.DNNFOriginalPublicGateJumps

/-! A forward row computes satisfiability and one rooted-context
reachability value from actual indirect predecessor reads. The AND
case checks the sibling's already computed satisfiability. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer OrdinaryScan Origins.Operand

def satFormula (p : Ports (Term d)) (i base stride : Term d):Formula d:=
  let l:=jump p i base stride false
  let r:=jump p i base stride true
  .choose (trueFlag p i .branch) (.choose (trueFlag p i .flag) (.binary (· && ·) l r) (.binary (· || ·) l r))
    (.binary (· || ·) (trueFlag p i .nonConstant) (trueFlag p i .flag))

def Previous (v : Fin d→ℕ) (base stride : Term d) (m : ℤ→Bool) (dst : ℕ) (f : Fin i→Bool):=
  ∀j : Fin i,base.eval v+j.val*stride.eval v<dst ∧ m (base.eval v+j.val*stride.eval v:ℕ)=f j

theorem sat_cell {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem)
    (i base stride : Term d) (t : Fin g) (iv:i.eval v=t.val) (dst : ℕ) (cap:(endGates p).eval v≤dst)
    (f : Fin t.val→Bool) (read:Previous v base stride mem dst f):
    (satFormula p i base stride).Yields v mem dst (satStep D t f):=by
  obtain ⟨k,b,z⟩:=flags B i t iv
  have l:=jump_read B i base stride t false iv dst cap f read
  have r:=jump_read B i base stride t true iv dst cap f read
  have op:=enlarge _ z cap
  have work:=choose_yields _ _ _ (enlarge _ b cap)
    (choose_yields _ _ _ op (binary_results (· && ·) _ _ l r) (binary_results (· || ·) _ _ l r))
    (binary_results (· || ·) _ _ (enlarge _ k cap) op)
  refine ⟨work.1,work.2.trans ?_⟩
  cases h:D.node t with
  | const b=>simp [satStep,h,gatePins]
  | lit=>simp [satStep,h,gatePins]
  | branch op kids=>cases op <;> simp [satStep,h,gatePins,branch_jump]

def reachFormula (p : Ports (Term d)) (i target sat reach stride : Term d):Formula d:=
  let l:=jump p i reach stride false
  let r:=jump p i reach stride true
  let a:=.binary (· && ·) l (jump p i sat stride true)
  let b:=.binary (· && ·) r (jump p i sat stride false)
  .branch i target (.fixed true) (.binary (· && ·) (trueFlag p i .branch)
    (.choose (trueFlag p i .flag) (.binary (· || ·) a b) (.binary (· || ·) l r)))

theorem reach_cell {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem)
    (i target sat reach stride : Term d) (t u : Fin g) (iv:i.eval v=t.val) (tv:target.eval v=u.val)
    (dst : ℕ) (cap:(endGates p).eval v≤dst) (vct : Vector Bool g) (f : Fin t.val→Bool)
    (prevSat:Previous v sat stride mem dst (fun j : Fin t.val=>vct[(down t j).val]))
    (prevReach:Previous v reach stride mem dst f):
    (reachFormula p i target sat reach stride).Yields v mem dst (reachesStep D vct u t f):=by
  apply branch_yields
  · intro h;have eq:t=u:=Fin.ext (iv.symm.trans (h.trans tv))
    rw [reachesStep,if_pos eq];exact fixed_yields ..
  · intro ne;have diff:t≠u:=fun e=>ne (iv.trans ((congrArg Fin.val e).trans tv.symm))
    rw [reachesStep,if_neg diff]
    obtain ⟨_,b,z⟩:=flags B i t iv
    let a:=fun j : Fin t.val=>vct[(down t j).val]
    have l:=jump_read B i reach stride t false iv dst cap f prevReach
    have r:=jump_read B i reach stride t true iv dst cap f prevReach
    have sl:=jump_read B i sat stride t false iv dst cap a prevSat
    have sr:=jump_read B i sat stride t true iv dst cap a prevSat
    have join:=binary_results (· || ·) _ _ (binary_results (· && ·) _ _ l sr) (binary_results (· && ·) _ _ r sl)
    have work:=binary_results (· && ·) _ _ (enlarge _ b cap) (choose_yields _ _ _ (enlarge _ z cap) join (binary_results (· || ·) _ _ l r))
    refine ⟨work.1,work.2.trans ?_⟩
    cases node:D.node t with
    | const=>rfl
    | lit=>rfl
    | branch op kids=>cases op <;> simp [gatePins,branch_jump,a,down]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.reach_cell

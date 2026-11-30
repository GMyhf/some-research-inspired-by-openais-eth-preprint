import Paper7.DNNFOriginalPublicGatePointers

/-! The five fixed gate templates use the original gate kinds,
polarities and ordered references. Their finite decision tree can be
interpreted either by the existing Block compiler or by emitted rows. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open SourceTape SourceTape.BagSource OrdinaryFile.Writer

inductive Query (α : Type) where | nonConstant | branch | flag | label (j : α) | child (side : Bool) (j : α)
inductive Atom (α : Type) where
  | fixed (b : Bool) | kind (k : Kind) | allowed | label (j : α)
  | direct (part : Part) (j : α) | follow (side bit : Bool) (j : α)
inductive Decision (α : Type) where | read (a : Atom α) | choose (guard : Atom α) (yes no : Decision α)

def Decision.value (inputs : Atom α→Bool):Decision α→Bool
  | .read a=>inputs a | .choose g t f=>if inputs g then t.value inputs else f.value inputs
def Decision.form (inputs : Atom α→Formula d):Decision α→Formula d
  | .read a=>inputs a | .choose g t f=>.choose (inputs g) (t.form inputs) (f.form inputs)

theorem Decision.emits (T : Decision α) (input : Atom α→Formula d) (ref_ : Atom α→Bool) (v : Fin d→ℕ) (mem : ℤ→Bool) (dst : ℕ)
    (correct:∀a,input a |>.Yields v mem dst (ref_ a)):(T.form input).Yields v mem dst (T.value ref_):=by
  induction T with
  | read a=>exact correct a
  | choose g a b l r=>exact choose_yields _ _ _ (correct g) l r

def constCase (b : Bool) : Query α→Decision α | .flag=>.read (.fixed b) | _=>.read (.fixed false)
def litCase (b : Bool) : Query α→Decision α
  | .nonConstant=>.read (.fixed true) | .flag=>.read (.fixed b) | .label j=>.read (.label j) | _=>.read (.fixed false)
def forkCase (b : Bool) (l r : α→Atom α) : Query α→Decision α
  | .nonConstant | .branch=>.read (.fixed true) | .flag=>.read (.fixed b)
  | .child false j=>.read (l j) | .child true j=>.read (r j) | _=>.read (.fixed false)

def template (part : Part) (q : Query α):Decision α:=
  let test:=fun k=>Decision.choose (.kind k)
  let no:=constCase false q
  match part with
  | .low=>test .forget (litCase false q) no
  | .high=>test .forget (litCase true q) no
  | .left=>test .forget (forkCase true (.direct .low) (.follow false false) q) no
  | .right=>test .forget (forkCase true (.direct .high) (.follow false true) q) no
  | .result=>.choose .allowed (test .leaf (constCase true q) (test .pass (forkCase false (.direct .low) (.follow false false) q)
    (test .forget (forkCase false (.direct .left) (.direct .right) q) (forkCase true (.follow false false) (.follow true false) q)))) no

def typed : GatePin a s→Query ℕ
  | .nonConstant=>.nonConstant | .branch=>.branch | .flag=>.flag | .label j=>.label j.val | .child b j=>.child b j.val

def atomValue (P : RecordPlan Bool a w) (i : Fin P.layout.count) (k : Fin (2^w)):Atom ℕ→Bool
  | .fixed b=>b | .kind z=>pins P (.kind i z) | .allowed=>pins P (.allowed i k)
  | .label j=>if h:j<a then pins P (.label i ⟨j,h⟩) else false
  | .direct part j=>addressBit i k part j | .follow side b j=>(pointer i k side b j).run (pins P) ()

theorem template_reference (P : RecordPlan Bool a w) (i : Fin P.layout.count) (k : Fin (2^w)) (part : Part) (q : GatePin a s):
    (template part (typed q)).value (atomValue P i k)=(cellFields i k part q).run (pins P) ():=by
  cases part <;> cases q <;> (try rename_i side j;cases side)
  all_goals simp [template,Decision.value,constCase,litCase,forkCase,typed,atomValue,cellFields,ifF,litF,constF,branchF,
    PackedLog.choose_run,Block.run_input,Block.run]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.template_reference

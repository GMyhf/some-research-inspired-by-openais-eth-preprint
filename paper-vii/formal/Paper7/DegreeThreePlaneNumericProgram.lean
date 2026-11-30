import Paper7.DegreeThreePlanePhysicalLoop
import Paper7.DegreeThreeFiniteBatch

/-! A bare natural-address instruction list compiles to the checked
physical script precisely when each argument is currently in range and
the two cut slots of a ladder are different. Neither address proofs nor
intermediate graphs occur in its input or output bytes. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Physical
open NativeDfsControl NativeDfsControl.Files CircuitLanguages
inductive Op
  | single (a:ℕ)
  | link (a b:ℕ)
deriving DecidableEq
namespace Op
def growth:Op→ℕ|.single _=>4|.link _ _=>14
def valid (m:ℕ):Op→Prop|.single a=>a<m|.link a b=>a<m ∧ b<m ∧ a≠b
def field:Op→Word
  | .single a=>pair [false] (tally a)
  | .link a b=>pair [true] (pair (tally a) (tally b))
def chunk (op:Op):Word:=pair op.field []
end Op

def safe (m:ℕ):List Op→Prop
  | []=>True
  | op::rest=>op.valid m ∧ safe (m+op.growth) rest
def erase:List Op→Word
  | []=>[]
  | op::rest=>pair op.field (erase rest)
theorem flat (ops:List Op):erase ops=(ops.map Op.chunk).flatten:=by
  induction ops with
  | nil=>rfl
  | cons op rest ih=>
    simp only [erase,List.map_cons,List.flatten_cons,ih,Op.chunk]
    change Fields.unary _++(_++_)=(Fields.unary _++(_++[]))++_
    simp only [List.append_nil,List.append_assoc]
def program (G:PhysicalGraph):(ops:List Op)→safe G.M ops→Script G
  | [],_=>.done
  | (.single a)::rest,h=>.single ⟨a,h.1⟩ (program _ rest h.2)
  | (.link a b)::rest,h=>.link ⟨a,h.1.1⟩ ⟨b,h.1.2.1⟩ (fun eq=>h.1.2.2 (congrArg Fin.val eq)) (program _ rest h.2)
theorem exact_bytes (G:PhysicalGraph) (ops:List Op) (good:safe G.M ops):(program G ops good).bytes=erase ops:=by
  induction ops generalizing G with
  | nil=>rfl
  | cons op rest ih=>
    cases op <;>simp only [program,Script.bytes,erase,Op.field,ih]

structure Source where
  G:PhysicalGraph
  ops:List Op
  valid:safe G.M ops
namespace Source
def state (p:Source):State:=⟨p.G,program p.G p.ops p.valid⟩
def raw (p:Source):Word:=pair p.G.raw (erase p.ops)
def result (p:Source):PhysicalGraph:=p.state.prog.result
theorem original:Computes raw (fun p=>p.result.raw):=by
  have eq:raw=State.raw∘state:=by
    funext p;exact congrArg (pair p.G.raw) (exact_bytes p.G p.ops p.valid).symm
  rw [eq];exact State.original.reindex state
theorem matrix:Computes raw (fun p=>PermissionBridgeOrdinary.table p.result.allowed.cells):=
  original.then_ (PhysicalGraph.adjacency.reindex result)
end Source
end Paper7.DegreeThreeHamiltonian.PlaneCross.Physical
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.Source.original

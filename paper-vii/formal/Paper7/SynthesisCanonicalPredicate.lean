import Paper7.SynthesisCanonicalDecisionSound

/-! A uniform ordinary-file computation of c_N(z) on every supported
sign assignment. The actual source consists of the host matrix, sign
matrix and chosen root. Host zeroes discard arbitrary nonedge padding. -/
noncomputable section
namespace Paper7.Synthesis.CanonicalDecision
open NativeDfsControl NativeDfsControl.Files MainUniform.Numbers PermissionBridgeOrdinary PermanentEncoding
open scoped Classical

structure Input where
  n:ℕ
  G:Fin n→Fin n→Bool
  z:Fin n→Fin n→Bool
  root:Fin n
namespace Input
def host (x:Input):GraphFile:=⟨x.n,x.G⟩
def marks (x:Input):GraphFile:=⟨x.n,x.z⟩
def raw (x:Input):Word:=pair x.host.raw (pair x.marks.raw (tally x.root.val))
def selected (x:Input):ReachQuery:=query x.G x.z x.root

theorem size (x:Input):x.raw.length≤10*(x.n+1)^2:=by
  simp only [raw,NativeDfsLeaf.Product.pair_size,GraphFile.size,tally,List.length_replicate,host,marks]
  have lt:=x.root.isLt;nlinarith

abbrev Read:=Σx:Input,Fin x.n×Fin x.n
def readFile (u:Read):Word:=pair u.1.raw (pair (tally u.2.1.val) (tally u.2.2.val))
theorem selected_file:Computes raw (fun x=>x.selected.raw):=by
  have src:Computes readFile readFile:=(copy _).computes
  let a:=fun u:Read=>u.2.1
  let b:=fun u:Read=>u.2.2
  have i:N readFile (fun u=>(a u).val):=src.second.first
  have j:N readFile (fun u=>(b u).val):=src.second.second
  have support:=GraphFile.read_edge readFile (fun u:Read=>u.1.host) src.first.first a b i j
  have signs:=GraphFile.read_edge readFile (fun u:Read=>u.1.marks) src.first.second.first a b i j
  have file:=GraphFile.write raw (fun x=>x.selected.graph) (copy raw).computes.first.first (and_ support signs)
  exact file.both (copy raw).computes.second.second

theorem original:Computes raw (fun x=>[(CanonicalCycle.verifier x.G x.root).eval (castSign x.G x.z)]):=by
  apply (selected_file.then_ (decided.reindex selected)).congr
  intro x;apply congrArg (fun b:Bool=>[b]);apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq];exact exact_ x.G x.z x.root

def matrix {n:ℕ} (G:Fin n→Fin n→Bool) (z:Edge G→Bool) (a b:Fin n):Bool:=
  if h:G a b=true then z ⟨(a,b),h⟩ else false

theorem all_signs {n:ℕ} (G:Fin n→Fin n→Bool) (z:Edge G→Bool):castSign G (matrix G z)=z:=by
  funext e;rcases e with ⟨⟨a,b⟩,h⟩;simp [matrix,castSign,h]

structure Native where
  n:ℕ
  G:Fin n→Fin n→Bool
  root:Fin n
  z:Edge G→Bool

def native (u:Native):Input:=⟨u.n,u.G,matrix u.G u.z,u.root⟩

theorem counted:Computes (raw∘native) (fun u=>[decide (CanonicalCycle.count u.G u.root u.z=1)]):=by
  apply (original.reindex native).congr
  intro u;apply congrArg (fun b:Bool=>[b]);apply Bool.eq_iff_iff.mpr
  simp only [native,all_signs,decide_eq_true_eq,CanonicalCycle.verifier_iff,CanonicalCycle.pinned]
  by_cases h:HamiltonianFamily.selected u.z∈HamiltonianFamily.family (src u.G) (dst u.G) <;>simp [h]

end Input
end Paper7.Synthesis.CanonicalDecision
#print axioms Paper7.Synthesis.CanonicalDecision.Input.original
#print axioms Paper7.Synthesis.CanonicalDecision.Input.counted

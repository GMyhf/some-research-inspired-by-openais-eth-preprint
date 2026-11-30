import Paper7.NormalBarrierFourier
import Paper7.NormalBarrierQuadraticBox
import Paper7.NormalBarrierSwitchFamily

/-! In any cut of the original graph its full quadratic form splits
into the two side-local forms and the actual cross adjacency map.
The graph can be presented with a matrix that counts every unordered
edge exactly once. -/

noncomputable section
namespace Paper7.NormalBarrier.Fourier
open scoped BigOperators
open DNNF Crossing QuadraticVerifier
variable {V:Type} [Fintype V] [DecidableEq V]

def form (K:V→V→F) (x:Cube V) := ∑i,∑j,K i j*x i*x j
def localQ (K:V→V→F) (S:Finset V) (x:Cube S) := ∑i:S,∑j:S,K i.val j.val*x i*x j

def crossMap (K:V→V→F) (S:Finset V) : Cube S→ₗ[F]Cube ↥(Sᶜ:Finset V) where
  toFun x b := ∑a:S,(K a.val b.val+K b.val a.val)*x a
  map_add' x y := by funext b; simp [mul_add,Finset.sum_add_distrib]
  map_smul' t x := by funext b; simp [Finset.mul_sum,mul_left_comm]

theorem split_sum {D:Type*} [AddCommMonoid D] (S:Finset V) (f:V→D) :
    (∑v,f v)=(∑v:S,f v.val)+∑v:↥(Sᶜ:Finset V),f v.val := by
  rw [Finset.sum_coe_sort S f,Finset.sum_coe_sort Sᶜ f,Finset.sum_add_sum_compl]

theorem form_cut (K:V→V→F) (S:Finset V) (z:Cube V) :
    form K z=localQ K S (fun a => z a.val)+localQ K Sᶜ (fun b => z b.val)+
      dot (fun b:↥(Sᶜ:Finset V) => z b.val) (crossMap K S (fun a => z a.val)) := by
  let f (i j:V) := K i j*z i*z j
  have row (i:V) := split_sum S (f i)
  change (∑i,∑j,f i j)=_
  rw [split_sum S (fun i => ∑j,f i j)]
  simp_rw [row]
  simp only [Finset.sum_add_distrib]
  have cross : dot (fun b:↥(Sᶜ:Finset V) => z b.val) (crossMap K S (fun a => z a.val))=
      (∑a:S,∑b:↥(Sᶜ:Finset V),f a.val b.val)+∑b:↥(Sᶜ:Finset V),∑a:S,f b.val a.val := by
    conv_rhs => lhs; rw [Finset.sum_comm]
    simp only [dot,crossMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a _; dsimp [f]; ring
  rw [cross]
  change _=(∑i:S,∑j:S,f i.val j.val)+(∑i:↥(Sᶜ:Finset V),∑j:↥(Sᶜ:Finset V),f i.val j.val)+_
  abel

section Graph
variable {W:Type} [LinearOrder W] [Fintype W]

def graphMatrix (G:Graph W) (i j:W) : F := if (i,j)∈graphEdges G then 1 else 0
def asBool {A:Type*} (x:Cube A) (i:A) := decide (x i≠0)

theorem real_form (G:Graph W) (z:Cube W) : form (graphMatrix G) z=quadratic G (asBool z) := by
  let f (p:W×W) := graphMatrix G p.1 p.2*z p.1*z p.2
  change (∑i,∑j,f (i,j))=_
  rw [←Fintype.sum_prod_type]
  simp only [f,graphMatrix,ite_mul,one_mul,zero_mul,←Finset.sum_filter,quadratic,asBool,bit_value]
  simp

theorem cross_edge (G:Graph W) (S:Finset W) (a:S) (b:↥(Sᶜ:Finset W)) :
    graphMatrix G a.val b.val+graphMatrix G b.val a.val=if b.val∈G.adj a.val then 1 else 0 := by
  have ne : a.val≠b.val := by rintro eq; exact (Finset.mem_compl.mp b.property) (eq ▸ a.property)
  have sym : a.val∈G.adj b.val ↔ b.val∈G.adj a.val := ⟨G.symm,G.symm⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · simp [graphMatrix,graphEdges,lt,lt.asymm]
  · simp [graphMatrix,graphEdges,gt,gt.asymm,sym]

theorem graph_phase (G:Graph W) (S:Finset W) (z:Cube W) :
    phase (quadratic G (asBool z))=
      phase (localQ (graphMatrix G) S (fun a => z a.val))*
      phase (localQ (graphMatrix G) Sᶜ (fun b => z b.val))*
      phase (dot (fun b:↥(Sᶜ:Finset W) => z b.val) (crossMap (graphMatrix G) S (fun a => z a.val))) := by
  rw [←real_form,form_cut (graphMatrix G) S z,←ReadoutForster.phase_mul,←ReadoutForster.phase_mul]

end Graph
end Paper7.NormalBarrier.Fourier

#print axioms Paper7.NormalBarrier.Fourier.graph_phase

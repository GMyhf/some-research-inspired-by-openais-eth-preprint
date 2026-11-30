import Paper7.DegreeThreePlaneFull
import Paper7.DegreeThreePlaneSimple
import Paper7.DegreeThreePlaneDegree
import Paper7.DegreeThreeRelabelDegree
import Paper7.DegreeThreePhysicalAdjacency

/-! The full crossed numeric incidence bank has precisely the actual
spanning tours and the original assignments, not extra unused vertices,
extra edges, names for parallel arcs or rooted rotation choices. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
open PlaneCross
open scoped Classical
variable {L:Type} {W:Wired L}
def atNat {n:ℕ} (f:Fin n→ℕ) (i:ℕ):ℕ:=if h:i<n then f ⟨i,h⟩ else 0
theorem at_nat {n:ℕ} (f:Fin n→ℕ) (i:Fin n):atNat f i.val=f i:=by rw [atNat,dif_pos i.isLt]

def rootCode (n m:ℕ):Code (Base.Label n m) where
  n:=Base.N n m
  m:=Initial.M n m
  src:=atNat (fun i=>((Initial.record n m).src i).val)
  dst:=atNat (fun i=>((Initial.record n m).dst i).val)
  active i:=decide (i<Initial.M n m)
  mark l:=(Initial.edgeIds n m (Base.signal l)).val

def base (n m:ℕ):Presentation (Base.wired n m):=by
  let v:=Base.ids n m;let e:=Initial.edgeIds n m
  let r:View (Base.wired n m) (rootCode n m):={
    v:=fun x=>(v x).val,e:=fun x=>(e x).val,v_inj:=Fin.val_injective.comp v.injective,e_inj:=Fin.val_injective.comp e.injective,
    v_lt:=fun x=>(v x).isLt,e_lt:=fun x=>(e x).isLt,live:=fun x=>decide_eq_true (e x).isLt,
    src:=fun x=>by change atNat (fun i=>((Initial.record n m).src i).val) (e x).val=_;rw [at_nat];change (v ((Base.graph n m).src (e.symm (e x)))).val=_;rw [e.symm_apply_apply];rfl,
    dst:=fun x=>by change atNat (fun i=>((Initial.record n m).dst i).val) (e x).val=_;rw [at_nat];change (v ((Base.graph n m).dst (e.symm (e x)))).val=_;rw [e.symm_apply_apply];rfl,
    mark:=fun _=>rfl}
  refine ⟨_,r,⟨?_,?_⟩⟩
  · intro i hi;exact ⟨v.symm ⟨i,hi⟩,congrArg Fin.val (v.apply_symm_apply ⟨i,hi⟩)⟩
  · intro i hi _;exact ⟨e.symm ⟨i,hi⟩,congrArg Fin.val (e.apply_symm_apply ⟨i,hi⟩)⟩

namespace Presentation
variable (P:Presentation W)
def vertices:W.V≃Fin P.code.n:=Equiv.ofBijective (fun x=>⟨P.view.v x,P.view.v_lt x⟩)
  ⟨fun _ _ h=>P.view.v_inj (congrArg Fin.val h),fun i=>by obtain ⟨x,h⟩:=P.full.vertices i i.isLt;exact ⟨x,Fin.ext h⟩⟩
def physical (hn:0<P.code.n):PhysicalGraph where
  N:=P.code.n
  M:=P.code.m
  L:=P.code.m
  src e:=⟨P.code.src e.val%P.code.n,Nat.mod_lt _ hn⟩
  dst e:=⟨P.code.dst e.val%P.code.n,Nat.mod_lt _ hn⟩
  active e:=P.code.active e.val
  signal:=id
def edges (hn:0<P.code.n):W.E≃(physical P hn).Active:=
  Equiv.ofBijective (fun e=>⟨⟨P.view.e e,P.view.e_lt e⟩,P.view.live e⟩)
    ⟨fun _ _ eq=>P.view.e_inj (congrArg (fun z:(physical P hn).Active=>z.val.val) eq),fun i=>by
      obtain ⟨e,hit⟩:=P.full.edges i.val.val i.val.isLt i.property;exact ⟨e,Subtype.ext (Fin.ext hit)⟩⟩
def marked (hn:0<P.code.n):Wired L:=⟨Fin P.code.n,(P.physical hn).Active,inferInstance,inferInstance,
  (P.physical hn).graph,W.signal.trans (P.edges hn).toEmbedding⟩
def relabel (hn:0<P.code.n):Wired.Relabel W (P.marked hn) where
  vertex:=P.vertices
  edge:=P.edges hn
  source e:=by
    apply Fin.ext
    change P.code.src (P.view.e e)%P.code.n=P.view.v (W.G.src e)
    rw [P.view.src,Nat.mod_eq_of_lt (P.view.v_lt _)]
  target e:=by
    apply Fin.ext
    change P.code.dst (P.view.e e)%P.code.n=P.view.v (W.G.dst e)
    rw [P.view.dst,Nat.mod_eq_of_lt (P.view.v_lt _)]
  signal _:=rfl
end Presentation
variable {n m:ℕ}
def crossed (T:ExactTable n m):Presentation (Occurrence.crossed T).net:=
  (base n m).schedule Occurrence.target (Occurrence.route T)
theorem positive (T:ExactTable n m):0<(crossed T).code.n:=by
  have h:=Fintype.card_congr (crossed T).vertices
  rw [Fintype.card_fin,Occurrence.size] at h;omega

def result (T:ExactTable n m):PhysicalGraph:=(crossed T).physical (positive T)
def models (T:ExactTable n m) (live:T.Live):T.Models≃HamiltonianWitness.CycleSet
    (PermanentEncoding.src (result T).allowed.edge) (PermanentEncoding.dst (result T).allowed.edge):=by
  let r:=(crossed T).relabel (positive T)
  have eq:=r.tours
  have simple:=r.simple (Occurrence.simple T live)
  exact (Occurrence.original T).trans (eq.trans (((result T).graph.simple_equiv simple).trans (result T).edgeSelections))
theorem total_degree (T:ExactTable n m):(result T).graph.Loopless ∧ (result T).graph.Subcubic:=by
  let r:=(crossed T).relabel (positive T)
  exact ⟨r.loopless (Occurrence.subcubic T).1,r.subcubic (Occurrence.subcubic T).2⟩
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.models
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.total_degree

import Paper7.DegreeThreePlaneOuterRestriction
import Paper7.DegreeThreePlaneOuterTables
import Paper7.DegreeThreePlaneOccurrence

/-! The active source with zero clauses has no variables. Its output
retains the three cyclic connectors. A single private bend draws the
closing edge around the fourth corner of a measured rectangle. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.EmptySource
open PlaneCross Mesh


def triangle:Graph (Fin 3) (Fin 3):=⟨id,![1,2,0]⟩
def rect:Graph (Fin 4) (Fin 4):=⟨id,![1,2,3,0]⟩
def point:Fin 4→Point:=![(1,1),(9,1),(9,9),(1,9)]
def bends:Fin 3→ℕ:=![0,0,1]
def node:Node (Fin 3) bends→Fin 4:=Sum.elim (fun v=>v.castLE (by decide)) (fun _=>3)
def arc (a:Arc bends):Fin 4:=⟨(a.1.val+a.2.val)%4,Nat.mod_lt _ (by decide)⟩
private theorem checked:Outer.Chart rect point 10 10:=by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>decide

private theorem arc_injective:Function.Injective arc:=by
  have h:∀(a:Fin 3) (i:Fin (bends a+1)) (b:Fin 3) (j:Fin (bends b+1)),arc ⟨a,i⟩=arc ⟨b,j⟩→a=b ∧ i.val=j.val:=by decide
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  obtain ⟨rfl,hj⟩:=h a i b j eq;exact congrArg (Sigma.mk a) (Fin.ext hj)

def drawing:Drawing triangle:=by
  apply Trace.drawing (A:=checked.box.mesh)
  refine ⟨bends,point∘node,checked.injective.comp (by decide),fun x=>⟨_,rfl⟩,⟨arc,arc_injective⟩,?_⟩
  intro x;left
  have facts:∀(e:Fin 3) (i:Fin (bends e+1)),rect.src (arc ⟨e,i⟩)=node (start triangle bends ⟨e,i⟩) ∧ rect.dst (arc ⟨e,i⟩)=node (stop triangle bends ⟨e,i⟩):=by decide
  have ends (j:Arc bends):=facts j.1 j.2
  exact ⟨congrArg point (ends x).1,congrArg point (ends x).2⟩

private def vert:Base.Vertex 0 0→Fin 3
  | .inl (x,_)=>x.elim0
  | .inr (.inl (x,_))=>x.elim0
  | .inr (.inr i)=>i
private theorem vert_of (i:Base.Vertex 0 0):Base.connector (vert i)=i:=by
  rcases i with ⟨x,_⟩|(⟨x,_⟩|i)
  · exact x.elim0
  · exact x.elim0
  · rfl
private def ver:Base.Vertex 0 0↪Fin 3:=⟨vert,fun a b e=>(vert_of a).symm.trans ((congrArg Base.connector e).trans (vert_of b))⟩
private def noExtra:Base.Extra 0 0→False|.inl x=>x.elim0|.inr (x,_)=>x.elim0
private def ed:Base.Edge 0 0↪Fin 3 where
  toFun:=Sum.elim ver (fun x=>(noExtra x).elim)
  inj':=by
    rintro (v|x) (w|y) h
    · exact congrArg Sum.inl (ver.injective h)
    · exact (noExtra y).elim
    · exact (noExtra x).elim
    · exact (noExtra x).elim

private theorem next (i:Fin 3):Base.next (n:=0) (m:=0) (fun _=>0) (Base.connector i)=Base.connector (triangle.dst i):=by
  fin_cases i
  · exact Base.connector_next _ (0:Fin 2)
  · exact Base.connector_next _ (1:Fin 2)
  · change Base.next (n:=0) (m:=0) (fun _=>0) (Base.connector 2)=Base.connector 0
    rw [Base.connector_last];apply (Base.ids 0 0).injective
    rw [Equiv.apply_symm_apply];apply Fin.ext;rw [Base.id_connector];rfl

def baseDrawing:Drawing (Base.graph 0 0):=by
  apply drawing.restrict ver ed
  · rintro (v|x);rfl;exact (noExtra x).elim
  · rintro (v|x)
    · change triangle.dst (vert v)=vert (Base.next (fun _=>0) v)
      obtain ⟨i,rfl⟩:∃i:Fin 3,Base.connector i=v:=⟨vert v,vert_of v⟩
      rw [next];rfl
    · exact (noExtra x).elim

theorem original {n:ℕ} (T:ExactTable n 0) (live:T.Live):Planar (Occurrence.crossed T).net.G:=by
  have no:n=0:=by
    cases n with
    | zero=>rfl
    | succ n=>obtain ⟨c,_,_⟩:=live 0;exact c.elim0
  subst n
  have eq:Occurrence.route T=[]:=List.length_eq_zero_iff.mp (by simpa only [Nat.mul_zero] using Occurrence.length_ T)
  rw [Occurrence.crossed,eq]
  exact ⟨baseDrawing⟩
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.EmptySource
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.EmptySource.original

import Paper7.NativeDfsGroupTests
import Paper7.NativeDfsChildGraph

/-! The actual child graph inherits the degree of each old vertex;
every new packet has at most two ports per physical slot. These
bounds close the degree induction and the geometric edge decrease. -/
noncomputable section
namespace Paper7.NativeDfsNetwork
open NativePhysicalSlots NativePhysicalSlots.Packing NativeGraphLabels
variable {E V B a P G:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin B) (r:Fin V→Fin G) (c:Fin B→Fin G) (g:Fin G)

theorem amount_card (t:Fin V→Fin G) (g:Fin G):amount t g=Fintype.card {i:Fin V//t i=g}:=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr (number t g).symm)

theorem old_degree (bound:ℕ) (l:∀v,Fintype.card {i:Fin E//x i=v}≤bound) (z:∀w,Fintype.card {i:Fin E//y i=w}≤bound)
    (v:Fin (childV r c g)):Fintype.card {i:Fin (childE x y r c g)//leftID x y r c g i=v}≤bound:=by
  let n:=halfNumber x y r c g;let o:=oldNumber r c g
  obtain ⟨p,rfl⟩:=o.surjective v
  let k:={i:Fin (childE x y r c g)//leftID x y r c g i=o p}
  have own (i:k):halfOwner x y r c g (n.symm i.val)=p:=o.injective i.property
  cases p with
  | inl v=>
    let f:(i:{j:Fin (childE x y r c g)//leftID x y r c g j=o (.inl v)})→{e:Fin E//x e=v.val}:=fun i=>
      ⟨halfEdge (n.symm i.val),by
        have h:=own i
        cases eq:n.symm i.val with
        | inl e=>rw [eq] at h;exact congrArg Subtype.val (Sum.inl.inj h)
        | inr e=>rw [eq] at h;exact False.elim (Sum.noConfusion h)⟩
    refine (Fintype.card_le_of_injective f ?_).trans (l v.val)
    intro i j same;apply Subtype.ext;apply n.symm.injective
    have ei:=own i;have ej:=own j;have ij:=congrArg Subtype.val same
    change halfEdge (n.symm i.val)=halfEdge (n.symm j.val) at ij
    cases u:n.symm i.val <;> cases w:n.symm j.val <;>rw [u] at ei <;>rw [w] at ej
    · exact congrArg Sum.inl (Subtype.ext (by simpa only [u,w,halfEdge,Sum.elim_inl] using ij))
    all_goals contradiction
  | inr v=>
    let f:(i:{j:Fin (childE x y r c g)//leftID x y r c g j=o (.inr v)})→{e:Fin E//y e=v.val}:=fun i=>
      ⟨halfEdge (n.symm i.val),by
        have h:=own i
        cases eq:n.symm i.val with
        | inl e=>rw [eq] at h;exact False.elim (Sum.noConfusion h)
        | inr e=>rw [eq] at h;exact congrArg Subtype.val (Sum.inr.inj h)⟩
    refine (Fintype.card_le_of_injective f ?_).trans (z v.val)
    intro i j same;apply Subtype.ext;apply n.symm.injective
    have ei:=own i;have ej:=own j;have ij:=congrArg Subtype.val same
    change halfEdge (n.symm i.val)=halfEdge (n.symm j.val) at ij
    cases u:n.symm i.val <;>cases w:n.symm j.val <;>rw [u] at ei <;>rw [w] at ej
    all_goals first | contradiction | exact congrArg Sum.inr (Subtype.ext (by simpa only [u,w,halfEdge,Sum.elim_inr] using ij))

def sideFlag {l h:Fin E→Prop}:({i:Fin E//l i}⊕{j:Fin E//h j})→Bool:=Sum.elim (fun _=>false) (fun _=>true)
theorem half_pinned {l h:Fin E→Prop} (e f:{i:Fin E//l i}⊕{j:Fin E//h j}) (side:sideFlag e=sideFlag f) (id:halfEdge e=halfEdge f):e=f:=by
  cases e <;>cases f
  · exact congrArg Sum.inl (Subtype.ext id)
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Subtype.ext id)

theorem packet_degree (loc:Locations a P E) (unique_:Function.Injective loc) (p:Fin P):
    Fintype.card {i:Fin (childE x y r c g)//rightID x y r c g loc i=p}≤2*2^a:=by
  let n:=halfNumber x y r c g
  let f:(i:{j:Fin (childE x y r c g)//rightID x y r c g loc j=p})→Bool×Fin (2^a):=
    fun i=>(sideFlag (n.symm i.val),(loc (halfEdge (n.symm i.val))).2)
  have inj:Function.Injective f:=by
    intro i j h
    apply Subtype.ext;apply n.symm.injective;apply half_pinned _ _ (congrArg Prod.fst h)
    apply unique_;apply Prod.ext (i.property.trans j.property.symm) (congrArg (fun q:Bool×Fin (2^a)=>q.2) h)
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using Fintype.card_le_of_injective f inj
end Paper7.NativeDfsNetwork
#print axioms Paper7.NativeDfsNetwork.old_degree
#print axioms Paper7.NativeDfsNetwork.packet_degree

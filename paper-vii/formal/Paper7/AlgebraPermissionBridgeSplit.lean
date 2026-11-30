import Paper7.AlgebraPermissionBridgeCycles
import Paper7.AlgebraPermissionBridgeProduct

/-! On a single undirected bridge the membership of the actual endpoints
forces its only possible directed crossing. Wrong endpoint placement and
an absent forward direction certify numerical zero. -/
namespace Paper7.PermissionBridgeSplit
open Finset CycleCompletion PermissionBridgeReach PermissionBridgeCycles PermissionPathRelabel
open scoped Classical

variable {V:Type} [Fintype V] [DecidableEq V] (G:Graph V) (S:Finset V)
  (u:S) (v:{x:V // x∉S}) (one:∀x∈S,∀y∉S,shadow G x y=true→x=u.val ∧ y=v.val)
  (a d:V) (ha:a∈S)

abbrev Paths (G:Graph V)(a d:V):=Endpoints (fun x y=>G x y=true) a d

omit [DecidableEq V] in
theorem noTwo (large:3≤Fintype.card V) (p:Spanning V) {a b:V} (ab:p.val a=b)(ba:p.val b=a):False:=by
  have c:p.val.IsCycleOn (univ:Finset V):=by simpa using p.property
  have n:=(c.pow_apply_eq (mem_univ a) (n:=2)).mp (by rw [pow_two,Equiv.Perm.mul_apply,ab,ba])
  rw [card_univ] at n;have := Nat.le_of_dvd (by decide:0<2) n;omega

include one ha in
theorem forward (f:Paths G a d):f.val.val u.val=v.val ∧ G u.val v.val=true:=by
  obtain ⟨⟨x,hx,no⟩,_⟩:=crosses S f.val u.val v.val u.property v.property
  have ne:x≠d:=by
    intro eq;apply no
    rw [eq,f.property.1]
    exact ha
  have arc:=f.property.2 x ne
  have xy:=one x hx (f.val.val x) no (by simp [shadow,arc])
  exact ⟨xy.1 ▸ xy.2,by simpa only [←xy.1,←xy.2] using arc⟩

include one ha in
theorem noReverse (large:3≤Fintype.card V) (f:Paths G a d) (x:V) (notEnd:x≠d) (out:x∉S):f.val.val x∉S:=by
  intro within
  have arc:=f.property.2 x notEnd
  have xy:=one _ within x out (by simp [shadow,arc])
  have backward:f.val.val v.val=u.val:=xy.2 ▸ xy.1
  exact noTwo large f.val (forward G S u v one a d ha f).1 backward

include one ha in
theorem zero_same (large:3≤Fintype.card V) (hd:d∈S):IsEmpty (Paths G a d):=by
  refine ⟨fun f=>?_⟩
  obtain ⟨_,y,yo,yi⟩:=crosses S f.val u.val v.val u.property v.property
  exact noReverse G S u v one a d ha large f y (fun eq=>yo (eq ▸ hd)) yo yi

include one ha in
theorem zero_direction (absent:G u.val v.val=false):IsEmpty (Paths G a d):=
  ⟨fun f=>Bool.noConfusion (absent.symm.trans (forward G S u v one a d ha f).2)⟩

def clean (x y:V):Prop:=G x y=true ∧ ¬(x∉S ∧ y∈S)

noncomputable def normalize (large:3≤Fintype.card V) : Paths G a d ≃ Endpoints (clean G S) a d :=
  Equiv.subtypeEquivRight (fun f=>by
    constructor
    · intro old
      refine ⟨old.1,fun x ne=>⟨old.2 x ne,fun h=>?_⟩⟩
      exact noReverse G S u v one a d ha large ⟨f,old⟩ x ne h.1 h.2
    · exact fun h=>⟨h.1,fun x ne=>(h.2 x ne).1⟩)

variable (hd:d∉S)

def restricted {V:Type} (G:Graph V) {P:V→Prop}:Graph {x // P x}:=fun x y=>G x.val y.val

include one ha hd in
theorem product (large:3≤Fintype.card V) (ok:G u.val v.val=true):
    Nat.card (Paths G a d)=Nat.card (Paths (restricted G) (⟨a,ha⟩:S) u)*
      Nat.card (Paths (restricted G) v (⟨d,hd⟩:{x:V // x∉S})) := by
  let e:=Equiv.sumCompl (fun x:V=>x∈S)
  let L(x y:S):=G x.val y.val=true
  let H(x y:{z:V // z∉S}):=G x.val y.val=true
  have edges:∀x y,PermissionBridgeOrder.chain L H u v x y↔clean G S (e x) (e y):=by
    rintro (x|x) (y|y)
    · change G x.val y.val=true ↔ G x.val y.val=true ∧ _
      exact ⟨fun h=>⟨h,fun bad=>bad.1 x.property⟩,And.left⟩
    · change (x=u ∧ y=v) ↔ G x.val y.val=true ∧ _
      constructor
      · rintro ⟨rfl,rfl⟩;exact ⟨ok,fun h=>h.1 x.property⟩
      · intro h;have xy:=one x.val x.property y.val y.property (by simp [shadow,h.1]);exact ⟨Subtype.ext xy.1,Subtype.ext xy.2⟩
    · change False ↔ G x.val y.val=true ∧ _
      exact ⟨False.elim,fun h=>h.2 ⟨x.property,y.property⟩⟩
    · change G x.val y.val=true ↔ G x.val y.val=true ∧ _
      exact ⟨fun h=>⟨h,fun bad=>y.property bad.2⟩,And.left⟩
  let q:=PermissionPathRelabel.equiv e (.inl (⟨a,ha⟩:S)) (.inr (⟨d,hd⟩:{x:V //x∉S})) edges
  let independent:=PermissionBridgeProduct.equiv L H ⟨a,ha⟩ u v ⟨d,hd⟩
  exact (Nat.card_congr ((normalize G S u v one a d ha large).trans (q.symm.trans independent.symm))).trans (Nat.card_prod _ _)

#print axioms forward
#print axioms zero_same
#print axioms zero_direction
#print axioms product
end Paper7.PermissionBridgeSplit

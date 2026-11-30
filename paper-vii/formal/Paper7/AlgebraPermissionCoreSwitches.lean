import Paper7.AlgebraPermissionCoreCut
import Paper7.AlgebraPermissionRepairSwitch

/-! The outer switch choices and one arbitrary arena endpoint path are
independent factors of the actual number of spanning permutations. -/
namespace Paper7.PermissionCoreSwitches

open Equiv Finset CycleCompletion SixSwitch PermissionCoreSegment
open scoped Classical BigOperators

variable {V I:Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (S:Blocks I V) {R:Finset V} {a d:R} (base:Segment (⟨S.tour,S.spanning⟩:Spanning V) R a d)
  (far:∀p,S.port p∉R)

def pattern (sign:I→Bool→Bool):=(i:I)→{b:Bool // sign i b=true}

noncomputable def outerCycle (x:I→Bool):Spanning V:=⟨PermissionRepairSwitch.route S x,PermissionRepairSwitch.route_spans S x⟩

noncomputable def segment (x:I→Bool) : Segment (outerCycle S x) R a d where
  order:=base.order
  close:=base.close
  proper:=base.proper
  inside i hi:=by
    have out:Other S i.val:=fun b j eq=>far (b,j.castSucc) ((show i.val=S.port (b,j.castSucc) from eq) ▸ i.property)
    exact (PermissionRepairSwitch.connector S x _ out).trans (base.inside i hi)

noncomputable def graph (G:R→R→Prop) (sign:I→Bool→Bool) (d:R) (x y:V):Prop :=
  if h:internal R d x then ∃v:R,v.val=y ∧ G ⟨x,h.1⟩ v else PermissionRepairSwitch.enabled S sign x y

abbrev Tour (G:R→R→Prop) (sign:I→Bool→Bool) (d:R) := {f:Spanning V // ∀x,graph S G sign d x (f.val x)}

variable (G:R→R→Prop) (sign:I→Bool→Bool) (f:Tour S G sign d)

include far in
omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem switch (i:I) (j:Fin 5) : PermissionRepairSwitch.enabled S sign (v S i j.castSucc) (f.val.val (v S i j.castSucc)) :=
  (dif_neg (fun h:internal R d (v S i j.castSucc)=>far (i,j.castSucc) h.1)).mp (f.property _)

include far in
omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem localChoice (i:I) (j:Fin 5) :
    f.val.val (v S i j.castSucc)=v S i (PermissionRepairSwitch.dest j (PermissionRepairSwitch.read S f.val.val i)) := by
  let choose_:=PermissionRepairSwitch.flag S f.val.val i
  have arcs (h:Fin 5) : f.val.val (v S i h.castSucc)=v S i (PermissionRepairSwitch.dest h (choose_ h)):=by
    by_cases eq:f.val.val (v S i h.castSucc)=v S i (PermissionRepairSwitch.dest h true)
    · simpa only [choose_,PermissionRepairSwitch.flag,decide_eq_true eq] using eq
    · simpa only [choose_,PermissionRepairSwitch.flag,decide_eq_false eq] using
        ((switch S far G sign f i h).1.1 i h rfl).resolve_right eq
  have inj:Function.Injective (fun h=>PermissionRepairSwitch.dest h (choose_ h)):=by
    intro x y eq
    exact Fin.castSucc_inj.mp (vertex_inj S i (f.val.val.injective ((arcs x).trans ((congrArg (v S i) eq).trans (arcs y).symm))))
  exact (arcs j).trans (congrArg (v S i) (PermissionRepairSwitch.local_choices choose_ inj j))

noncomputable def detected : pattern sign := fun i=>
  let val:=PermissionRepairSwitch.read S f.val.val i
  ⟨val,by
    have eq:=localChoice S far G sign f i (PermissionRepairSwitch.tail val)
    have hit:PermissionRepairSwitch.dest (PermissionRepairSwitch.tail val) val=PermissionRepairSwitch.head val:=by cases val <;> rfl
    exact (switch S far G sign f i (PermissionRepairSwitch.tail val)).2 i val rfl (eq.trans (congrArg (v S i) hit))⟩

include far in
omit [Fintype V] [DecidableEq I] in
theorem compatible (x:V) : allowed (outerCycle S (fun i=>(detected S far G sign f i).val)) G d x (f.val.val x) := by
  by_cases h:internal R d x
  · exact (dif_pos h).mpr ((dif_pos h).mp (f.property x))
  · apply (dif_neg h).mpr
    have ext:= (dif_neg h).mp (f.property x)
    by_cases other:Other S x
    · exact (ext.1.2 other).trans (PermissionRepairSwitch.connector S _ x other).symm
    · simp only [Other,not_forall,not_not] at other
      obtain ⟨i,j,rfl⟩:=other
      exact (localChoice S far G sign f i j).trans (PermissionRepairSwitch.step S _ _ _).symm

noncomputable def produce (x:pattern sign) (p:Path G a d) : Tour S G sign d :=
  let t:=(fun i=>(x i).val)
  let seg:=segment S base far t
  ⟨insertPath seg G p,fun y=>by
    by_cases h:internal R d y
    · exact (dif_pos h).mpr ((dif_pos h).mp (legal seg G p y))
    · apply (dif_neg h).mpr
      rw [outer _ _ _ _ h]
      exact (PermissionRepairSwitch.accepts S sign t).mpr (fun i=>(x i).property) y⟩

omit [DecidableEq I] in
theorem read_back (x:pattern sign) (p:Path G a d) : detected S far G sign (produce S base far G sign x p)=x := by
  funext i
  apply Subtype.ext
  let t:=(fun i=>(x i).val)
  let seg:=segment S base far t
  change decide ((insertPath seg G p).val (v S i (0:Fin 5).castSucc)=v S i (PermissionRepairSwitch.dest 0 true))=t i
  rw [outer _ _ _ _ (fun h=>far (i,(0:Fin 5).castSucc) h.1)]
  exact congrFun (PermissionRepairSwitch.read_route S t) i

noncomputable def equivalence : pattern sign × Path G a d≃Tour S G sign d :=
  Equiv.ofBijective (fun x=>produce S base far G sign x.1 x.2) (by
    constructor
    · rintro ⟨x,p⟩ ⟨y,q⟩ eq
      change produce S base far G sign x p=produce S base far G sign y q at eq
      have same: x=y:= (read_back S base far G sign x p).symm.trans
        ((congrArg (detected S far G sign) eq).trans (read_back S base far G sign y q))
      subst y
      let seg:=segment S base far (fun i=>(x i).val)
      refine Prod.ext rfl ((PermissionCoreCut.equiv seg G).injective ?_)
      exact Subtype.ext (congrArg (fun q:Tour S G sign d=>q.val) eq)
    · intro t
      let x:=detected S far G sign t
      let seg:=segment S base far (fun i=>(x i).val)
      let actual:PermissionCoreCut.Tours (outerCycle S (fun i=>(x i).val)) G d:=⟨t.val,compatible S far G sign t⟩
      obtain ⟨p,eq⟩:=(PermissionCoreCut.equiv seg G).surjective actual
      exact ⟨(x,p),Subtype.ext (congrArg (fun q:PermissionCoreCut.Tours (outerCycle S (fun i=>(x i).val)) G d=>q.val) eq)⟩)

#print axioms segment
#print axioms compatible
#print axioms read_back
#print axioms equivalence
end Paper7.PermissionCoreSwitches

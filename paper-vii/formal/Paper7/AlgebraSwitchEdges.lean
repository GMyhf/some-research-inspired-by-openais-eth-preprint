import Paper7.AlgebraHamiltonianSwitch

/-! The six directed arcs of each physical four-vertex block are
distinct. One arbitrary permission on either path controls that path.
The resulting allowed graph has exactly the claimed ordinary count. -/

namespace Paper7.HCSwitch

open Equiv Finset
open scoped Classical BigOperators

variable {B V:Type} [Fintype B] [DecidableEq B] [DecidableEq V] (S:Blocks B V)

def localArc (p:Bool×Fin 3) : Fin 4×Fin 4 :=
  (localOrder p.1 p.2.castSucc,localOrder p.1 p.2.succ)

theorem arc_table : Function.Injective localArc := by decide +revert

theorem from_table : ∀h v:Bool,∀i:Fin 3,∃j:Fin 3,(localArc (h,i)).1=(localArc (v,j)).1 := by decide

def directed (b:B) (p:Bool×Fin 3) : V×V :=
  (v S b (localArc p).1,v S b (localArc p).2)

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
theorem distinct {b c:B} {u w:Bool×Fin 3} (hh:directed S b u=directed S c w) : b=c ∧ u=w := by
  have e₁:=S.port.injective (congrArg Prod.fst hh)
  have e₂:=S.port.injective (congrArg Prod.snd hh)
  exact ⟨congrArg Prod.fst e₁,@arc_table u w (Prod.ext (congrArg (fun z:B×Fin 4=>z.2) e₁) (congrArg (fun z:B×Fin 4=>z.2) e₂))⟩

omit [DecidableEq B] in
theorem uses (x:B→Bool) (b:B) (h:Bool) (i:Fin 3) :
    route S x (directed S b (h,i)).1=(directed S b (h,i)).2 ↔ x b=h := by
  constructor
  · intro hh
    obtain ⟨j,eq⟩:=from_table h (x b) i
    have fst:(directed S b (x b,j)).1=(directed S b (h,i)).1:=congrArg (v S b) eq.symm
    have tail:=path S x b j
    change route S x (directed S b (x b,j)).1=(directed S b (x b,j)).2 at tail
    have snd:=tail.symm.trans ((congrArg (route S x) fst).trans hh)
    exact congrArg Prod.fst (distinct S (Prod.ext fst snd)).2
  · rintro rfl;exact path S x b i

def edge (u w:V) :=
  (∀b,u=v S b 0→w=v S b 1 ∨ w=v S b 2) ∧
  (∀b,u=v S b 1→w=v S b 2 ∨ w=v S b 3) ∧
  (∀b,u=v S b 2→w=v S b 3 ∨ w=v S b 1) ∧
  (Other S u→w=S.tour u)

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
theorem supports (f:Equiv.Perm V) : (∀u,edge S u (f u)) ↔ Shape S f := by
  constructor
  · intro h;exact ⟨fun b=>(h _).1 b rfl,fun b=>(h _).2.1 b rfl,fun b=>(h _).2.2.1 b rfl,fun u=>(h u).2.2.2⟩
  · intro h u;exact ⟨fun b=>by rintro rfl;exact h.start b,fun b=>by rintro rfl;exact h.left b,
                      fun b=>by rintro rfl;exact h.right b,h.outside u⟩

variable (pick:B→Bool→Fin 3) (sign:B→Bool→Bool)

def enabled (u w:V) := edge S u w ∧ ∀b h,(u,w)=directed S b (h,pick b h)→sign b h=true

abbrev Cycles := {f:Equiv.Perm V // (∀u,enabled S pick sign u (f u)) ∧ f.IsCycleOn Set.univ}

omit [DecidableEq B] in
theorem accepts (x:B→Bool) : (∀u,enabled S pick sign u (route S x u)) ↔ ∀b,sign b (x b)=true := by
  constructor
  · intro h b
    let e:=directed S b (x b,pick b (x b))
    apply (h e.1).2 b (x b)
    exact Prod.ext rfl ((uses S x b (x b) _).mpr rfl)
  · intro h u;refine ⟨(supports S _).mpr (route_shape S x) u,?_⟩
    intro b v eq
    have use:route S x (directed S b (v,pick b v)).1=(directed S b (v,pick b v)).2 :=
      (congrArg (route S x) (congrArg Prod.fst eq).symm).trans (congrArg Prod.snd eq)
    exact ((uses S x b v _).mp use) ▸ h b

noncomputable def pathChoices : ((b:B)→{h:Bool //sign b h=true}) ≃ Cycles S pick sign where
  toFun x:=⟨route S (fun b=>(x b).val),(accepts S pick sign _).mpr (fun b=>(x b).property),route_spans S _⟩
  invFun f:=
    let H:Shape S f.val:=(supports S _).mp (fun u=>(f.property.1 u).1)
    let xx:=choosePath S f.val
    have eq:route S xx=f.val:=same_path S (route_shape _ _) H (read_route _ _)
    let proof:∀b,sign b (xx b)=true:=(accepts S pick sign _).mp (eq ▸ f.property.1)
    fun b=>⟨xx b,proof b⟩
  left_inv x:=by funext b;apply Subtype.ext;exact congrFun (read_route _ _) b
  right_inv f:=by
    apply Subtype.ext
    exact same_path S (route_shape _ _) ((supports S _).mp (fun u=>(f.property.1 u).1)) (read_route _ _)

theorem local_choices (h:Bool→Bool) : Fintype.card {q:Bool //h q=true}=(h false).toNat+(h true).toNat := by
  have slim:(Finset.univ:Finset Bool)={true,false}:=by decide
  rw [Fintype.card_subtype,slim,Finset.filter_insert]
  cases a:h false <;> cases b:h true <;> simp [a,Finset.filter_singleton]

variable [Fintype V]

theorem count_paths : Fintype.card (Cycles S pick sign)=∏b,((sign b false).toNat+(sign b true).toNat) := by
  rw [←Fintype.card_congr (pathChoices S pick sign),Fintype.card_pi]
  exact prod_congr rfl fun b _=>local_choices _

#print axioms distinct
#print axioms uses
#print axioms pathChoices
#print axioms count_paths

end Paper7.HCSwitch

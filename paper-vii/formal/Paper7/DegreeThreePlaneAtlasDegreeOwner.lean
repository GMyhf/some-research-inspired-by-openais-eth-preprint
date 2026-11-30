import Paper7.DegreeThreePlaneAtlasDegreePanels

/-! A contact at a common border selects exactly the panel on
the side to which its directed primitive belongs. This includes the
last full straight column and the upper and lower exterior sleeve. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree
open Mesh Mesh.Outer PlaneCross
open scoped Classical
variable {n m:ℕ} (T:ExactTable n m)

theorem left_panel (i:Fin (3*m)) (s:Bool) (t:LTag) (hit:fromLeft s t=true):panelAt T s (leftAt T i t)=.var i.rev.val:=by
  cases t with
  | cell=>rfl
  | cut top outer=>
    have eq:top=s:=beq_iff_eq.mp hit
    subst top;cases s
    · change (if i.rev.val=3*m then .high else Panel.var i.rev.val)=_
      rw [if_neg (Nat.ne_of_lt i.rev.isLt)]
    · change (if i.rev.val+1=0 then .low else Panel.var (i.rev.val+1-1))=_
      simp
  | pin r=>
    have e:east s r=false:=by cases f:east s r <;>simp [fromLeft,f] at hit ⊢
    change (if east s r then _ else if (0:ℕ)=0 then Panel.var i.rev.val else _)=_
    rw [e];rfl

theorem right_panel (c:Fin m) (s:Bool) (t:RTag) (hit:fromRight s t=true):panelAt T s (rightAt T c t)=.clause c.val:=by
  cases t with
  | cell=>rfl
  | cut top=>
    have eq:top=(!s):=beq_iff_eq.mp hit
    subst top;cases s
    · change (if c.val+1=0 then .low else Panel.clause (c.val+1-1))=_
      simp
    · change (if c.val=m then .high else Panel.clause c.val)=_
      rw [if_neg (Nat.ne_of_lt c.isLt)]
  | pin t r=>
    change east s r=true at hit
    change (if east s r then (if K T+1=K T+1 then Panel.clause ((rowAt c t).val/3) else _) else _)=_
    rw [hit];simp only [if_true]
    apply congrArg Panel.clause;change (3*c.val+t.val)/3=c.val;have:=t.isLt;omega

theorem pin_choice (s right:Bool) (j:Fin (K T+1)) (cut:Fin (K T+2)) (r:Fin (3*m)) (lane:Fin 4)
    (at_:cut.val=j.val+(if right then 1 else 0)) (hit:east s lane=(!right)):
    panelAt T s (.mid (.pin cut r lane))=column T j.val r.val:=by
  cases right
  · change (if east s lane then _ else _)=_
    rw [hit];change (if cut.val=K T+1 then .clause (r.val/3) else column T cut.val r.val)=_
    have eq:cut.val=j.val:=by simpa using at_
    rw [eq,if_neg (Nat.ne_of_lt j.isLt)]
  · change (if east s lane then _ else _)=_
    rw [hit];change (if cut.val=0 then .var r.val else column T (cut.val-1) r.val)=_
    have eq:cut.val=j.val+1:=by simpa using at_
    rw [eq,if_neg (by omega),Nat.add_sub_cancel]

private theorem some_swap {I:Type} {q:ℕ} (key:I→ℕ) (xs:List I) (ok:xs.length≤q) (x:Board.Column q)
    (h:x∈Board.columns q key xs ok):∃(lo:ℕ) (r:lo+2≤q),x=.swap lo r:=by
  induction xs with
  | nil=>cases h
  | cons y ys ih=>
    rcases List.mem_append.mp h with h|h
    · exact ih _ h
    · rcases List.mem_ofFn.mp h with ⟨j,rfl⟩;exact ⟨_,_,rfl⟩
theorem placed (c:Fin (K T)):(Board.source T)[c.val]=.swap (row T c) (room T c):=by
  obtain ⟨lo,r,h⟩:=some_swap Occurrence.target (Occurrence.route T) (Occurrence.length_ T).le _ (List.getElem_mem c.isLt)
  have it:row T c=lo:=by unfold row;rw [h];rfl
  exact h.trans (by congr 1;exact it.symm)

theorem occupied (c:Fin (K T)) (a:ℕ) (h:a≤1):column T c.val (row T c+a)=.swap c.val:=by
  rw [column,dif_pos c.isLt,if_pos (show row T c≤row T c+a ∧ row T c+a<row T c+2 by omega)]
theorem unoccupied (c:Fin (K T+1)) (r:Fin (3*m)) (ok:disjointRow T c r):
    column T c.val r.val=.rail c.val r.val:=by
  by_cases within:c.val<K T
  · let j:Fin (K T):=⟨c.val,within⟩
    have eq:=(placed T j)
    unfold disjointRow at ok;rw [dif_pos within] at ok
    change (match (Board.source T)[j.val] with| .straight=>True|.swap a _=>r.val<a ∨ a+2≤r.val) at ok
    rw [eq] at ok
    rw [column,dif_pos within,if_neg (by change ¬(row T j≤r.val ∧ r.val<row T j+2);omega)]
  · rw [column,dif_neg within]

theorem switch_panel (c:Fin (K T)) (s:Bool) (v:Fin 80) (hit:crossingEnd s v=true):
    panelAt T s (swapAt T c (row T c) (room T c) v)=.swap c.val:=by
  by_cases inside:v.val<16
  · let u:Fin 16:=⟨v.val,inside⟩
    change (if h:v.val<16 then _ else _)=true at hit
    rw [dif_pos inside] at hit
    have side:east s (swapRail u)=(!swapRight u):=beq_iff_eq.mp hit
    rw [swapAt,dif_pos inside]
    apply (pin_choice T s (swapRight u) c.castSucc _ _ (swapRail u) rfl side).trans
    apply occupied T c
    unfold swapLevel;split <;>omega
  · rw [swapAt,dif_neg inside];rfl

theorem rail_panel (c:Fin (K T+1)) (r:Fin (3*m)) (ok:disjointRow T c r) (s:Bool) (e:Fin 4):
    panelAt T s (railAt T c r (pointAt Rails.graph s e))=.rail c.val r.val:=by
  let v:=pointAt Rails.graph s e
  have hit:=rail_end s e
  change east s ⟨v.val%4,_⟩=decide (v.val<4) at hit
  unfold railAt;change panelAt T s (.mid (.pin (if v.val<4 then _ else _) r _))=_
  by_cases h:v.val<4
  · rw [if_pos h];apply (pin_choice T s false c _ _ _ (by simp) (by simpa only [decide_eq_true h] using hit)).trans
    exact unoccupied T c r ok
  · rw [if_neg h];apply (pin_choice T s true c _ _ _ (by simp) (by simpa only [decide_eq_false h] using hit)).trans
    exact unoccupied T c r ok

theorem owner (s:Bool) (e:Primitive T):panelAt T s (e.endAt s)=piece T e:=by
  cases e with
  | var i e=>exact left_panel T i s _ (variable_end _ _ s e)
  | clause c e=>exact right_panel T c s _ (clause_end s e)
  | swap c e=>exact switch_panel T c s _ (crossover_end s e)
  | rail c r ok e=>exact rail_panel T c r ok s e
  | low e=>cases s <;>fin_cases e <;>rfl
  | high e=>
    cases s <;>fin_cases e <;>try rfl
    · change (if 3*m=3*m then Panel.high else _)=Panel.high;rw [if_pos rfl]
    · change (if m=m then Panel.high else _)=Panel.high;rw [if_pos rfl]
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.Degree.owner

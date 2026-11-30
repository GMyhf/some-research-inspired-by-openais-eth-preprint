import Paper7.FinitePrecisionBinaryPivot
import Mathlib.Tactic.Linarith

/-! Recursive binary elimination returns actual pivot words, the exact
remaining kernel generators and a uniform operation bound. -/

namespace Paper7.BinaryElimination

variable {G:Type*} [AddCommGroup G]

inductive Flag (G:Type*) [AddCommGroup G] : AddSubgroup G→AddSubgroup G→Type _
  | done (K:AddSubgroup G) : Flag G K K
  | step {K H J:AddSubgroup G} (d:Level K H) (next:Flag G H J) : Flag G K J

structure Row (G:Type*) where
  test : G→ZMod 2
  pivot : G

structure Reduction (G:Type*) where
  rows : List (Row G)
  rest : List G
  work : ℕ

def Level.probes {K H:AddSubgroup G} (d:Level K H) : List G→ℕ
  | []=>0
  | x::xs=>if d.bit x=0 then 1+probes d xs else 1

def Level.adjustWork {K H:AddSubgroup G} (d:Level K H) : List G→ℕ
  | []=>0
  | x::xs=>(if d.bit x=0 then 1 else 2)+adjustWork d xs

theorem Level.step_bound {K H:AddSubgroup G} (d:Level K H) (v:List G) :
    d.probes v+d.adjustWork v+1≤3*v.length+1 := by
  induction v with
  | nil => simp [probes,adjustWork]
  | cons x xs ih => simp only [probes,adjustWork,List.length_cons];split_ifs <;> omega

namespace Flag

variable {K H J:AddSubgroup G}

def depth : {A B:AddSubgroup G}→Flag G A B→ℕ
  | _,_,.done _=>0
  | _,_,.step _ t=>t.depth+1

def eliminate : {A B:AddSubgroup G}→Flag G A B→List G→Reduction G
  | _,_,.done _,v=>⟨[],v,0⟩
  | _,_,.step d t,v=>
    let p:=d.pivot v
    let r:=(p+p)::v.map (d.adjust p)
    let next:=t.eliminate r
    ⟨⟨d.bit,p⟩::next.rows,next.rest,d.probes v+d.adjustWork v+1+next.work⟩

theorem lower_le (t:Flag G K J) : J≤K := by
  induction t with
  | done => exact le_rfl
  | step d _ ih => exact ih.trans d.lower_le

theorem length_rows (t:Flag G K J) (v:List G) : (t.eliminate v).rows.length=t.depth := by
  induction t generalizing v with
  | done => rfl
  | step d t ih => simp [eliminate,depth,ih]

theorem work_bound (t:Flag G K J) (v:List G) :
    (t.eliminate v).work≤t.depth*(3*(v.length+t.depth)+1) := by
  induction t generalizing v with
  | done => simp [eliminate,depth]
  | step d t ih =>
    have h:=ih (d.residual v)
    have hn : (d.residual v).length=v.length+1 := by simp [Level.residual]
    rw [hn] at h
    have hs:=d.step_bound v
    change _+_+1+(t.eliminate (d.residual v)).work≤(t.depth+1)*(3*(v.length+(t.depth+1))+1)
    nlinarith

theorem kernel_span (t:Flag G K J) (v:List G) (hv:generated v≤K) :
    generated (t.eliminate v).rest=generated v⊓J := by
  induction t generalizing v with
  | done => exact (inf_eq_left.mpr hv).symm
  | @step K H J d t ih =>
    change generated (t.eliminate (d.residual v)).rest=_
    rw [ih _ (d.residual_lower v hv),d.intersection v hv,inf_assoc,inf_eq_right.mpr t.lower_le]

def applyRows : List (Row G)→G→Option G
  | [],x=>some x
  | r::rows,x=>if r.test x=0 then applyRows rows x
    else if r.test r.pivot=0 then none else applyRows rows (x-r.pivot)

theorem eliminate_iff (t:Flag G K J) (v:List G) (hv:generated v≤K) (x:G) (hx:x∈K) :
    x∈generated v ↔ ∃y,applyRows (t.eliminate v).rows x=some y ∧ y∈generated (t.eliminate v).rest := by
  induction t generalizing v x with
  | done => simp [eliminate,applyRows]
  | step d t ih =>
    rw [d.membership v hv x hx]
    change (if d.bit x=0 then x∈generated (d.residual v) else _) ↔
      ∃y,(if d.bit x=0 then applyRows (t.eliminate (d.residual v)).rows x else
        if d.bit (d.pivot v)=0 then none else applyRows (t.eliminate (d.residual v)).rows (x-d.pivot v))=some y ∧ _
    by_cases he:d.bit x=0
    · rw [if_pos he,if_pos he]
      exact ih _ (d.residual_lower v hv) x ((d.kernel _).mpr ⟨hx,he⟩)
    · rw [if_neg he,if_neg he]
      by_cases hp:d.bit (d.pivot v)=0
      · simp [hp]
      · rw [if_neg hp,and_iff_right hp]
        apply ih _ (d.residual_lower v hv)
        simpa only [Level.adjust,if_neg he] using d.adjust_lower v hv x hx (Or.inr hp)

theorem generated_append (a b:List G) : generated (a++b)=generated a⊔generated b := by
  apply le_antisymm
  · apply (generated_le _ _).mpr
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact (show generated a≤generated a⊔generated b from le_sup_left) (in_generated h)
    · exact (show generated b≤generated a⊔generated b from le_sup_right) (in_generated h)
  · apply sup_le
    · exact (generated_le _ _).mpr (fun _ h=>in_generated (List.mem_append_left _ h))
    · exact (generated_le _ _).mpr (fun _ h=>in_generated (List.mem_append_right _ h))

theorem generated_cons (p:G) (a:List G) : generated (p::a)=generated [p]⊔generated a :=
  generated_append [p] a

theorem pivots_span (t:Flag G K J) (v:List G) :
    generated ((t.eliminate v).rows.map Row.pivot)⊔generated (t.eliminate v).rest=generated v := by
  induction t generalizing v with
  | done =>
    have h : generated ([]:List G)=⊥ := le_antisymm ((generated_le _ _).mpr (by simp)) bot_le
    simp only [eliminate,List.map_nil,h,bot_sup_eq]
  | step d t ih =>
    change generated (d.pivot v::(t.eliminate (d.residual v)).rows.map Row.pivot)⊔
      generated (t.eliminate (d.residual v)).rest=generated v
    rw [generated_cons,sup_assoc,ih,←generated_cons,d.span_pivot_residual]

def compact (t:Flag G ⊤ ⊥) (v:List G) : List G := (t.eliminate v).rows.map Row.pivot

theorem compact_correct (t:Flag G ⊤ ⊥) (v:List G) : generated (t.compact v)=generated v := by
  have h:=t.pivots_span v
  rwa [t.kernel_span v le_top,inf_bot_eq,sup_bot_eq] at h

theorem compact_length (t:Flag G ⊤ ⊥) (v:List G) : (t.compact v).length=t.depth := by
  rw [compact,List.length_map,length_rows]

theorem membership_test (t:Flag G ⊤ ⊥) (v:List G) (x:G) :
    x∈generated v ↔ applyRows (t.eliminate v).rows x=some 0 := by
  rw [t.eliminate_iff v le_top x (AddSubgroup.mem_top x),t.kernel_span v le_top,inf_bot_eq]
  simp

end Flag

#print axioms Flag.eliminate_iff
#print axioms Flag.kernel_span
#print axioms Flag.membership_test
#print axioms Flag.work_bound

end Paper7.BinaryElimination

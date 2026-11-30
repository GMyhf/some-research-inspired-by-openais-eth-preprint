import Paper7.CreationOrderSchedule

/-! Public branching restricts the actual upstream tables to each reached
fiber. Only the branch entered on a given state needs its quotients to be legal. -/

namespace Paper7.CreationOrder

open FinitePrecision PromisePrecision
open TruncatedProbeMenu (Base reduce)
open scoped BigOperators
variable {S Γ:Type*}

abbrev Fiber (g:S→Γ) (y:Γ) := {s:S // g s=y}

def restrictMap (g:S→Γ) (y:Γ) : (S→Base) →ₐ[Base] (Fiber g y→Base) where
  toFun v s:=v s.val
  map_one':=rfl
  map_add' _ _:=rfl
  map_mul' _ _:=rfl
  map_zero':=rfl
  commutes' _:=rfl

def restricted (old:Family S) (g:S→Γ) (y:Γ) : Family (Fiber g y) :=
  fun w f=>∃F:S→Word w,old w F ∧ ∀s,f s=F s.val

theorem restrict_exact {old:Family S} {A:Order S} (model:Exact old A) (g:S→Γ) (y:Γ) :
    Exact (restricted old g y) (A.map (restrictMap g y)) := by
  intro w f
  constructor
  · rintro ⟨F,hF,ef⟩
    obtain ⟨v,hv,ev⟩ := (model w F).mp hF
    exact ⟨restrictMap g y v,⟨v,hv,rfl⟩,fun s=>(ev s.val).trans (ef s).symm⟩
  · rintro ⟨v,⟨u,hu,rfl⟩,ev⟩
    exact ⟨fun s=>reduce w (u s),(model ..).mpr ⟨u,hu,fun _=>rfl⟩,fun s=>(ev s).symm⟩

/-- A real dispatch evaluates one chosen branch at its fiber argument. -/
inductive Selected (old:Family S) (g:S→Γ) (plans:∀y,List (Layer (Fiber g y))) (w:ℕ) :
    (S→Word w) → Prop
  | emit (branch:∀y,Fiber g y→Word w)
      (works:∀y,instructions (restricted old g y) (plans y) w (branch y)) :
      Selected old g plans w (fun s=>branch (g s) ⟨s,rfl⟩)

theorem selected_exact {old:Family S} {A:Order S} (model:Exact old A) (g:S→Γ)
    (plans:∀y,List (Layer (Fiber g y))) (w:ℕ) (f:S→Word w) :
    Selected old g plans w f ↔ ∀y,Represents (order (A.map (restrictMap g y)) (plans y)) w (fun s=>f s.val) := by
  constructor
  · rintro ⟨branch,works⟩ y
    have rep := (schedule (restrict_exact model g y) (plans y) w _).mp (works y)
    convert rep using 1
    funext s
    obtain ⟨x,rfl⟩:=s
    rfl
  · intro all
    exact Selected.emit (fun _ s=>f s.val) (fun y=>(schedule (restrict_exact model g y) (plans y) w _).mpr (all y))

/-- Only attained labels are needed, even if the ambient label set is infinite. -/
def tag (g:S→Γ) (s:S) : Set.range g := ⟨g s,⟨s,rfl⟩⟩

theorem actual_fibers {I:Type*} (raw:I→S→ℤ) (L:List ℕ) (g:S→Γ)
    (plans:∀y,List (Layer (Fiber (tag g) y))) (w:ℕ) (f:S→Word w) :
    Selected (Program raw L) (tag g) plans w f ↔
      ∀y,Represents (order ((scheduleOrder raw L).map (restrictMap (tag g) y)) (plans y)) w (fun s=>f s.val) :=
  selected_exact (arbitrary_promise_iff raw L) .. 

/-- A globally legal eager program may join the branch representatives using
literal selectors already in the incoming order. -/
theorem eager [Fintype Γ] [DecidableEq Γ] (A:Order S) (g:S→Γ) (w:ℕ) (f:Γ→S→Word w)
    (selector:∀y,(fun s=>if g s=y then (1:Base) else 0)∈A)
    (total:∀y,Represents A w (f y)) : Represents A w (fun s=>f (g s) s) := by
  classical
  choose v hv ev using total
  let e (y:Γ) (s:S) : Base := if g s=y then 1 else 0
  refine ⟨∑y:Γ,e y*v y,A.sum_mem (fun y _=>A.mul_mem (selector y) (hv y)),fun s=>?_⟩
  simp only [Finset.sum_apply,Pi.mul_apply,e,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,ev]

/-- Exact division of the original 0/1 word by two is legal only on its zero
fiber. A later multiplicative selector has no effect on this input test. -/
theorem on_fiber_only :
    (∀s:Fiber (fun b:Bool=>b) false, 2∣(((if s.val then 1 else 0):Word 2).val)) ∧
    ¬∀s:Bool,2∣(((if s then 1 else 0):Word 2).val) := by
  constructor
  · intro s
    have e : s.val=false := s.property
    rw [e]
    decide
  · intro h
    exact (by decide : ¬2∣((1:Word 2).val)) (h true)

#print axioms actual_fibers
#print axioms eager
#print axioms on_fiber_only

end Paper7.CreationOrder

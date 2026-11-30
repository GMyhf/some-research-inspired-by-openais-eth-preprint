import Paper7.NativeDfsBudgetStack

/-! A live frame has just a remaining weight, a remaining degree,
and the next digit to test. The immutable weight list is shared.
The digit of every ancestor is recovered from its current cursor. -/
namespace Paper7.NativeDfsBudget

structure Slot where
  budget:ℕ
  degree:ℕ
  cursor:ℕ
  deriving DecidableEq

def digits (ls:List Slot):List ℕ:=ls.map (fun s=>s.cursor-1)
def choices (s:Slot):List ℕ:=List.range' s.cursor (s.degree+1-s.cursor)
def expand (ws:List ℕ):List Slot→List Frame
  | []=>[]
  | s::ss=>⟨ws.drop ss.length,s.budget,s.degree,choices s,digits ss⟩::expand ws ss

def stackStep (ws:List ℕ):List Slot→List Slot
  | []=>[]
  | s::ss=>
    match ws.drop ss.length with
    | []=>ss
    | w::_=>
      if s.cursor≤s.degree then
        let next:Slot:={s with cursor:=s.cursor+1}
        if w*s.cursor≤s.budget then ⟨s.budget-w*s.cursor,s.degree-s.cursor,0⟩::next::ss
        else next::ss
      else ss

theorem initial_choices (p m:ℕ):choices ⟨p,m,0⟩=List.range (m+1):=by
  simp only [choices,Nat.sub_zero,List.range_eq_range']
theorem exhausted (s:Slot) (h:s.degree<s.cursor):choices s=[]:=by
  simp only [choices,show s.degree+1-s.cursor=0 by omega,List.range'_zero]
theorem advance_choices (s:Slot) (h:s.cursor≤s.degree):
    choices s=s.cursor::choices {s with cursor:=s.cursor+1}:=by
  unfold choices
  rw [show s.degree+1-s.cursor=(s.degree+1-(s.cursor+1))+1 by omega,List.range'_succ]

theorem step_slots (ws:List ℕ) (ss:List Slot):
    expand ws (stackStep ws ss)=step (expand ws ss):=by
  cases ss with
  | nil=>rfl
  | cons s ss=>
    cases size_:ws.drop ss.length with
    | nil=>simp only [stackStep,size_,expand,step]
    | cons w tail=>
      have next_:ws.drop (ss.length+1)=tail:=by
        rw [←List.drop_drop, size_]
        rfl
      by_cases live:s.cursor≤s.degree
      · by_cases fits:w*s.cursor≤s.budget
        · simp only [stackStep,size_,if_pos live,if_pos fits,expand,List.length_cons,next_,initial_choices,
            advance_choices s live,step,fresh,digits,List.map_cons,Nat.add_sub_cancel_right]
        · simp only [stackStep,size_,if_pos live,if_neg fits,expand,advance_choices s live,step]
      · simp only [stackStep,size_,if_neg live,expand,exhausted s (Nat.lt_of_not_ge live),step]

def compactRun (ws:List ℕ):ℕ→List Slot→List Slot
  | 0,ss=>ss
  | t+1,ss=>compactRun ws t (stackStep ws ss)
theorem run_slots (ws:List ℕ) (t:ℕ) (ss:List Slot):
    expand ws (compactRun ws t ss)=run t (expand ws ss):=by
  induction t generalizing ss with
  | zero=>rfl
  | succ t h=>rw [compactRun,h,step_slots,run]

def pushRoot (p m:ℕ):List Slot:=[⟨p,m,0⟩]
theorem root_expanded (ws:List ℕ) (p m:ℕ):expand ws (pushRoot p m)=[fresh ws p m []]:=by
  simp [pushRoot,expand,initial_choices,fresh,digits]

def issue (ws:List ℕ):List Slot→List (List ℕ)
  | []=>[]
  | _::ss=>if ss.length<ws.length then [] else [(digits ss).reverse]
theorem issued (ws:List ℕ) (ss:List Slot):issue ws ss=event (expand ws ss):=by
  cases ss with
  | nil=>rfl
  | cons s ss=>
    by_cases h:ss.length<ws.length
    · have hn:ws.drop ss.length≠[]:=by intro eq_;have :=congrArg List.length eq_;simp [List.length_drop] at this;omega
      obtain ⟨w,tail,shape⟩:=List.exists_cons_of_ne_nil hn
      simp only [issue,if_pos h,expand,shape,internal_event]
    · rw [issue,if_neg h,expand,List.drop_eq_nil_iff.mpr (by omega)]
      rfl

end Paper7.NativeDfsBudget
#print axioms Paper7.NativeDfsBudget.step_slots
#print axioms Paper7.NativeDfsBudget.issued

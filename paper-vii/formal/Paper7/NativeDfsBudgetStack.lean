import Paper7.NativeDfsBudgetTraffic

/-! Explicit stack transition. At a leaf the current address is
available as an event; the working state keeps no list of past events. -/
namespace Paper7.NativeDfsBudget

structure Frame where
  suffix:List ℕ
  budget:ℕ
  degree:ℕ
  choices:List ℕ
  reversePrefix:List ℕ
  deriving DecidableEq

def fresh (ws:List ℕ) (p m:ℕ) (rev:List ℕ):Frame:=⟨ws,p,m,List.range (m+1),rev⟩

def step:List Frame→List Frame
  | []=>[]
  | ⟨[],_,_,_,_⟩::tail=>tail
  | ⟨_::_,_,_,[],_⟩::tail=>tail
  | ⟨w::ws,p,m,x::xs,rev⟩::tail=>
    let next:Frame:=⟨w::ws,p,m,xs,rev⟩
    if w*x≤p then fresh ws (p-w*x) (m-x) (x::rev)::next::tail else next::tail

def event:List Frame→List (List ℕ)
  | ⟨[],_,_,_,rev⟩::_=>[rev.reverse]
  | _=>[]

theorem internal_event (w:ℕ) (ws:List ℕ) (p m:ℕ) (xs rev:List ℕ) (tail:List Frame):
    event (⟨w::ws,p,m,xs,rev⟩::tail)=[]:=rfl

def run:ℕ→List Frame→List Frame
  | 0,st=>st
  | t+1,st=>run t (step st)
def events:ℕ→List Frame→List (List ℕ)
  | 0,_=>[]
  | t+1,st=>event st++events t (step st)

theorem run_add (s t:ℕ) (st:List Frame):run (s+t) st=run t (run s st):=by
  induction s generalizing st with
  | zero=>simp [run]
  | succ n h=>rw [Nat.succ_add,run,run,h]
theorem events_add (s t:ℕ) (st:List Frame):
    events (s+t) st=events s st++events t (run s st):=by
  induction s generalizing st with
  | zero=>simp [events,run]
  | succ n h=>rw [Nat.succ_add,events,events,run,h,List.append_assoc]

def checks (w:ℕ) (ws:List ℕ) (p m:ℕ) (xs:List ℕ):ℕ:=
  xs.length+1+(xs.map (fun i=>if w*i≤p then traffic ws (p-w*i) (m-i) else 0)).sum

def answers (w:ℕ) (ws:List ℕ) (p m:ℕ) (xs rev:List ℕ):List (List ℕ):=
  xs.flatMap (fun x=>if w*x≤p then (entries ws (p-w*x) (m-x)).map (fun u=>(x::rev).reverse++u) else [])

theorem walk (ws:List ℕ) (p m:ℕ) (rev:List ℕ) (tail:List Frame):
    let st:=fresh ws p m rev::tail
    run (traffic ws p m) st=tail ∧ events (traffic ws p m) st=(entries ws p m).map (rev.reverse++·):=by
  induction ws generalizing p m rev tail with
  | nil=>simp [traffic,fresh,run,step,event,events,entries]
  | cons w ws ih=>
    have scan (xs:List ℕ):∀(tail:List Frame),
        let st:List Frame:=⟨w::ws,p,m,xs,rev⟩::tail
        run (checks w ws p m xs) st=tail ∧ events (checks w ws p m xs) st=answers w ws p m xs rev:=by
      induction xs with
      | nil=>intro tail;simp [checks,run,step,event,events,answers]
      | cons x xs inner=>
        intro tail
        let next:Frame:=⟨w::ws,p,m,xs,rev⟩
        let after:=checks w ws p m xs
        by_cases fit:w*x≤p
        · let child:=traffic ws (p-w*x) (m-x)
          have work:checks w ws p m (x::xs)=(child+after)+1:=by simp [checks,after,child,fit];omega
          obtain ⟨leave,childEvents⟩:=ih (p-w*x) (m-x) (x::rev) (next::tail)
          obtain ⟨finish,rest⟩:=inner tail
          dsimp only;rw [work,run,step,if_pos fit,run_add,leave,events,internal_event,List.nil_append,step,if_pos fit,events_add,leave,childEvents]
          exact ⟨finish,by rw [rest];simp only [answers,List.flatMap_cons,if_pos fit]⟩
        · have work:checks w ws p m (x::xs)=after+1:=by simp [checks,after,fit];omega
          obtain ⟨finish,rest⟩:=inner tail
          dsimp only;rw [work,run,step,if_neg fit,events,internal_event,List.nil_append,step,if_neg fit]
          exact ⟨finish,by rw [rest];simp only [answers,List.flatMap_cons,if_neg fit,List.nil_append]⟩
    have work:traffic (w::ws) p m=checks w ws p m (List.range (m+1)):=by
      simp only [traffic,checks,List.length_range,summed]
    obtain ⟨stop,seen⟩:=scan (List.range (m+1)) tail
    dsimp only;rw [work];refine ⟨stop,seen.trans ?_⟩
    simp only [answers];rw [entries,List.map_flatMap]
    apply List.flatMap_congr;intro x _
    by_cases fit:w*x≤p <;>simp [fit,Function.comp_def,List.append_assoc]

end Paper7.NativeDfsBudget
#print axioms Paper7.NativeDfsBudget.walk

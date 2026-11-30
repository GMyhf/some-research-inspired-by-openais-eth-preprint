import Paper7.MainGreedyHashAverage

/-! Stable count-based selection on a sequential depth-first enumeration.
Each candidate is sent to the actual whole-system counter once. The fold
retains the winning row and count, the running query count and the live
prefix of the current branch. -/
namespace Paper7.MainGreedy

abbrev Record (m:ℕ):=Row m×ℕ
structure Stage (m:ℕ) where
  best:Option (Record m)
  calls:ℕ

def prefer {m:ℕ} (a b:Record m):Record m:=if b.2<a.2 then b else a

def visit {m:ℕ} (f:Row m→ℕ) (s:Stage m) (r:Row m):Stage m:=
  let candidate:Record m:=(r,f r)
  ⟨some (s.best.elim candidate (fun old=>prefer old candidate)),s.calls+1⟩

def stream {m:ℕ} {S:Type} (act:S→Row m→S):ℕ→Row m→S→S
  | 0,rev,s=>act s rev.reverse
  | p+1,rev,s=>(options (List.finRange m)).foldl (fun state ec=>stream act p (ec::rev) state) s

theorem fold_flat {α β S:Type} (xs:List α) (g:α→List β) (f:S→β→S) (s:S):
    (xs.flatMap g).foldl f s=xs.foldl (fun st x=>(g x).foldl f st) s:=by
  induction xs generalizing s with
  | nil=>rfl
  | cons a xs ih=>rw [List.flatMap_cons,List.foldl_append,ih];rfl

theorem stream_fold {m:ℕ} {S:Type} (act:S→Row m→S) (p:ℕ) (rev:Row m) (s:S):
    stream act p rev s=(rows m p).foldl (fun state tail=>act state (rev.reverse++tail)) s:=by
  induction p generalizing rev s with
  | zero=>simp [stream,rows]
  | succ p ih=>
    rw [stream,rows,fold_flat];apply congrArg (fun f=>(options (List.finRange m)).foldl f s)
    funext state ec
    rw [ih,List.foldl_map];simp [List.reverse_cons,List.append_assoc]

theorem prefer_left {m:ℕ} (a b:Record m):(prefer a b).2≤a.2:=by unfold prefer;split <;>omega
theorem prefer_right {m:ℕ} (a b:Record m):(prefer a b).2≤b.2:=by unfold prefer;split <;>omega

theorem retained {m:ℕ} (f:Row m→ℕ) (xs:List (Row m)) (s:Stage m) (a:Record m) (start:s.best=some a):
    ∃b,(xs.foldl (visit f) s).best=some b ∧ b.2≤a.2 ∧ ∀r∈xs,b.2≤f r:=by
  induction xs generalizing s a with
  | nil=>exact ⟨a,start,le_rfl,by simp⟩
  | cons r xs ih=>
    have mid:(visit f s r).best=some (prefer a (r,f r)):=by simp [visit,start]
    obtain ⟨b,e,h,all_⟩:=ih _ _ mid
    refine ⟨b,e,h.trans (prefer_left ..),?_⟩
    intro y hy;rcases List.mem_cons.mp hy with rfl|hy
    · exact h.trans (prefer_right ..)
    · exact all_ _ hy

theorem invariant {m:ℕ} (f:Row m→ℕ) (xs:List (Row m)) (s:Stage m) (P:Record m→Prop)
    (start:∀a,s.best=some a→P a) (members:∀r∈xs,P (r,f r)):
    ∀a,(xs.foldl (visit f) s).best=some a→P a:=by
  induction xs generalizing s with
  | nil=>exact start
  | cons r xs ih=>
    apply ih
    · intro a eq_;cases e:s.best with
      | none=>simp only [visit,e,Option.elim_none,Option.some.injEq] at eq_;exact eq_ ▸ members r (by simp)
      | some b=>simp only [visit,e,Option.elim_some,Option.some.injEq,prefer] at eq_
                split at eq_ <;>subst a
                · exact members r (by simp)
                · exact start b e
    · intro x hx;exact members x (by simp [hx])

theorem calls_fold {m:ℕ} (f:Row m→ℕ) (xs:List (Row m)) (s:Stage m):
    (xs.foldl (visit f) s).calls=s.calls+xs.length:=by
  induction xs generalizing s with
  | nil=>rfl
  | cons r xs ih=>rw [List.foldl_cons,ih];change s.calls+1+xs.length=s.calls+(xs.length+1);omega

def search {m:ℕ} (p:ℕ) (f:Row m→ℕ):Stage m:=stream (visit f) p [] ⟨none,0⟩
theorem scanned {m:ℕ} (p:ℕ) (f:Row m→ℕ):search p f=(rows m p).foldl (visit f) ⟨none,0⟩:=by
  simp [search,stream_fold]

def chosen {m:ℕ} (p:ℕ) (f:Row m→ℕ):Row m:=((search p f).best.getD ([],0)).1

theorem selected {m p:ℕ} (f:Row m→ℕ) (pos:0<m):
    chosen p f∈rows m p ∧ (search p f).best=some (chosen p f,f (chosen p f)) ∧
    (∀r∈rows m p,f (chosen p f)≤f r) ∧ (search p f).calls=(2*m)^p:=by
  have ne:rows m p≠[]:=by intro hz;have c:=count m p;rw [hz] at c;exact (Nat.pow_pos (by omega:0<2*m)).ne' c.symm
  obtain ⟨r,rs,eq_⟩:=List.exists_cons_of_ne_nil ne
  have start:(visit f ⟨none,0⟩ r).best=some (r,f r):=rfl
  obtain ⟨a,ea,lo,all_⟩:=retained f rs _ _ start
  have winner:(search p f).best=some a:=by simpa only [scanned,eq_,List.foldl_cons] using ea
  have price:a.1∈rows m p ∧ a.2=f a.1:=by
    apply invariant f (rows m p) ⟨none,0⟩ (fun z=>z.1∈rows m p ∧ z.2=f z.1) (by simp) (fun r hr=>⟨hr,rfl⟩) a
    simpa only [scanned] using winner
  have name:chosen p f=a.1:=by simp [chosen,winner]
  refine ⟨name ▸ price.1,?_,?_,?_⟩
  · rw [name,winner,←price.2]
  · intro z hz;rw [name,←price.2,eq_] at *;rcases List.mem_cons.mp hz with rfl|hz
    · exact lo
    · exact all_ _ hz
  · rw [scanned,calls_fold,count];exact Nat.zero_add _

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.selected

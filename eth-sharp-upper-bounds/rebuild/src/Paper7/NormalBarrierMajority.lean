import Paper7.QuadraticVerifier

/-! Online cancellation majority. A stream of counts retains one
candidate and one counter. The counter can never exceed the number
of processed entries. -/
namespace Paper7.NormalBarrier.Stream
variable {A:Type} [DecidableEq A]

def next (s:A×ℕ) (a:A) : A×ℕ :=
  if s.2=0 then (a,1) else if s.1=a then (s.1,s.2+1) else (s.1,s.2-1)

def potential (a:A) (s:A×ℕ) : ℤ := if s.1=a then (s.2:ℤ) else -(s.2:ℤ)

theorem step (a x:A) (s:A×ℕ) :
    potential a s+(if x=a then 1 else -1)≤potential a (next s x) := by
  rcases s with ⟨c,n⟩
  by_cases h:n=0
  · subst n;by_cases e:x=a <;> simp [next,potential,e]
  · by_cases eq:c=x <;> by_cases e:c=a <;> by_cases f:x=a <;> simp_all [next,potential] <;> omega

theorem lower (a:A) (l:List A) (s:A×ℕ) :
    potential a s+2*l.count a-l.length≤potential a (l.foldl next s) := by
  induction l generalizing s with
  | nil=>simp
  | cons x l ih=>
    have one:=step a x s
    calc
      _=(potential a s+(if x=a then 1 else -1))+2*l.count a-l.length :=by
        by_cases eq:x=a <;> simp [eq] <;> omega
      _≤potential a (next s x)+2*l.count a-l.length:=sub_le_sub_right (add_le_add_right one _) _
      _≤_:=ih (next s x)

theorem true_majority (a seed:A) (l:List A) (win:l.length<2*l.count a) :
    (l.foldl next (seed,0)).1=a := by
  have h:=lower a l (seed,0)
  by_contra miss
  simp [potential,miss] at h
  omega

theorem count_bound (l:List A) (s:A×ℕ) : (l.foldl next s).2≤s.2+l.length := by
  induction l generalizing s with
  | nil=>simp
  | cons a l ih=>
    have step:(next s a).2≤s.2+1:=by by_cases h:s.2=0 <;> by_cases e:s.1=a <;> simp [next,h,e];omega
    have tail:=ih (next s a);simp only [List.foldl_cons,List.length_cons];omega

end Paper7.NormalBarrier.Stream
#print axioms Paper7.NormalBarrier.Stream.true_majority

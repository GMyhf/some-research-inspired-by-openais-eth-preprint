import Paper7.MainUniformCorrectionNumbers

/-! Canonical rank and inverse rank for the two correction masks.
An untouched position has one extension, a touched position has two.
The inverse descends directly into the appropriate interval. -/
noncomputable section
namespace Paper7.MainUniform.Corrections
abbrev Symbol:=Option Bool
def occupied (a:List Symbol):ℕ:=a.countP Option.isSome
def block (n q:ℕ):ℕ:=if q=0 then 0 else total n (q-1)
def tag (n q r:ℕ):Symbol:=if r<total n q then none else some (decide (total n q+block n q≤r))
def residual (n q r:ℕ):ℕ:=match tag n q r with
  | none=>r
  | some false=>r-total n q
  | some true=>r-(total n q+block n q)
def rest (n q r:ℕ):ℕ:=if (tag n q r).isSome then q-1 else q

def word : ℕ→ℕ→ℕ→List Symbol
  | 0,_,_=>[]
  | n+1,q,r=>tag n q r::word n (rest n q r) (residual n q r)

def rank : ℕ→List Symbol→ℕ
  | _,[]=>0
  | q,none::xs=>rank q xs
  | q,some b::xs=>total xs.length q+(if b then block xs.length q else 0)+rank (q-1) xs

theorem length_word (n q r:ℕ):(word n q r).length=n:=by
  induction n generalizing q r with
  | zero=>rfl
  | succ n ih=>simp only [word,List.length_cons,ih]
theorem total_pos (n q:ℕ):0<total n q:=by
  induction q with
  | zero=>rw [zero];decide
  | succ q ih=>rw [inc];omega
theorem intervals (n q:ℕ):total (n+1) q=total n q+2*block n q:=by
  cases q with
  | zero=>simp [zero,block]
  | succ q=>rw [branch];simp [block]

theorem lower (n q r:ℕ) (small:r<total (n+1) q):residual n q r<total n (rest n q r):=by
  rw [intervals] at small
  by_cases a:r<total n q
  · simp [residual,tag,rest,a]
  by_cases b:total n q+block n q≤r
  · cases q with
    | zero=>simp [block] at small;omega
    | succ q=>simp only [block,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at small b
              simp [residual,tag,rest,a,b,block];omega
  · cases q with
    | zero=>simp [block] at small;omega
    | succ q=>simp only [block,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at small b
              simp [residual,tag,rest,a,b,block];omega

theorem valid_word (n q r:ℕ) (small:r<total n q):occupied (word n q r)≤q:=by
  induction n generalizing q r with
  | zero=>exact Nat.zero_le _
  | succ n ih=>
    have sub:=ih _ _ (lower n q r small)
    change occupied (tag n q r::word n (rest n q r) (residual n q r))≤q
    cases h:tag n q r with
    | none=>simpa [occupied,rest,h,List.countP_cons] using sub
    | some b=>
      have positive:q≠0:=by
        rintro rfl;rw [zero] at small
        have r0:r=0:=by omega
        simp [tag,r0,zero] at h
      simp only [rest,h,Option.isSome_some,if_true] at sub
      simp only [occupied,List.countP_cons,Option.isSome_some,if_true,rest,h]
      change occupied (word n (q-1) (residual n q r))+1≤q;omega

theorem rank_word (n q r:ℕ) (small:r<total n q):rank q (word n q r)=r:=by
  induction n generalizing q r with
  | zero=>rw [empty] at small;change 0=r;omega
  | succ n ih=>
    have eq_:=ih _ _ (lower n q r small)
    rw [word]
    by_cases a:r<total n q
    · have t:tag n q r=none:=by simp [tag,a]
      rw [t,rank];simpa only [rest,residual,t,Option.isSome_none,Bool.false_eq_true,if_false] using eq_
    by_cases b:total n q+block n q≤r
    · have t:tag n q r=some true:=by simp [tag,a,b]
      rw [t,rank,length_word];simp only [if_true]
      simp only [rest,residual,t,Option.isSome_some,if_true] at eq_ ⊢
      omega
    · have t:tag n q r=some false:=by simp [tag,a,b]
      rw [t,rank,length_word];simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      simp only [rest,residual,t,Option.isSome_some,if_true] at eq_ ⊢
      omega

theorem inverse (xs:List Symbol) (q:ℕ) (ok:occupied xs≤q):
    rank q xs<total xs.length q ∧ word xs.length q (rank q xs)=xs:=by
  induction xs generalizing q with
  | nil=>simp [rank,empty,word]
  | cons h xs ih=>
    rcases h with _|b
    · have budget:occupied xs≤q:=by simpa [occupied,List.countP_cons] using ok
      obtain ⟨small,correct⟩:=ih q budget
      change rank q xs<total (xs.length+1) q ∧ tag xs.length q (rank q xs)::_=_
      rw [intervals]
      have t:tag xs.length q (rank q xs)=none:=by simp [tag,small]
      exact ⟨by omega,by simp only [rank,t,rest,residual,Option.isSome_none,Bool.false_eq_true,if_false,correct]⟩
    · have budget:occupied xs+1≤q:=by simpa [occupied,List.countP_cons] using ok
      have pos:q≠0:=by omega
      obtain ⟨small,correct⟩:=ih (q-1) (by omega)
      let a:=total xs.length q
      let z:=block xs.length q
      let k:=rank (q-1) xs
      have lt_:k<z:=by simpa [z,k,block,pos] using small
      have val_:rank q (some b::xs)=a+(if b then z else 0)+k:=rfl
      rw [val_,List.length_cons,intervals,word]
      have notlt:¬a+(if b then z else 0)+k<a:=by omega
      have t:tag xs.length q (a+(if b then z else 0)+k)=some b:=by
        change (if _<a then none else some (decide (a+z≤_)))=some b
        rw [if_neg notlt];cases b <;>simp
        omega
      refine ⟨?_,?_⟩
      · change a+(if b then z else 0)+k<a+2*z;cases b <;>(simp;omega)
      · simp only [t,rest,Option.isSome_some,if_true,residual]
        cases b <;> simp [a,z,k,correct]


end Paper7.MainUniform.Corrections
#print axioms Paper7.MainUniform.Corrections.rank_word
#print axioms Paper7.MainUniform.Corrections.inverse

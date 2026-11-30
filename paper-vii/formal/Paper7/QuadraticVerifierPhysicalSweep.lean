import Paper7.QuadraticVerifierPhysicalPivot

namespace Paper7.QuadraticVerifier.RankReduction.Physical

def zero (n : ℕ):Poly n:=poly 0 (fun _=>0) (fun _ _=>0)
def entry (qs : List (Poly n)) (j : ℕ):Poly n:=qs[j]?.getD (zero n)
def update (f : ℕ→Poly n) (p : ℕ):ℕ→Poly n:=fun i=>if p < i then clear (f p) (f i) else f i
def matrix (f : ℕ→Poly n):ℕ→ℕ→Poly n
  | 0=>f
  | p+1=>update (matrix f p) p

def whole (p : ℕ) (f : ℕ→Poly n):ℕ→(ℕ→Poly n)
  | 0=>f
  | s+1=>whole (p+1) (update f p) s

theorem next_whole (p s : ℕ) (f : ℕ→Poly n):whole p f (s+1)=update (whole p f s) (p+s):=by
  induction s generalizing p f with
  | zero=>rfl
  | succ s ih=>simpa only [whole,show p+1+s=p+(s+1) by omega] using ih (p+1) (update f p)

theorem whole_zero (f : ℕ→Poly n) (s : ℕ):whole 0 f s=matrix f s:=by
  induction s with
  | zero=>rfl
  | succ s ih=>rw [next_whole,ih,Nat.zero_add];rfl

theorem entry_left (a b : List (Poly n)) (i : ℕ) (h:i<a.length):entry (a++b) i=entry a i:=by
  simp only [entry,List.getElem?_append_left h]
theorem entry_right (a b : List (Poly n)) (i : ℕ) (h:a.length ≤ i):entry (a++b) i=entry b (i-a.length):=by
  simp only [entry,List.getElem?_append_right h]
theorem entry_mapped (f : Poly n→Poly n) (qs : List (Poly n)) (i : ℕ) (h:i<qs.length):
    entry (qs.map f) i=f (entry qs i):=by simp [entry,List.getElem?_eq_getElem h,List.getElem?_eq_getElem (show i<(qs.map f).length by simpa using h)]

theorem next_entry (a qs : List (Poly n)) (p : Poly n) (f : ℕ→Poly n) (L : ℕ)
    (len:(a++p::qs).length=L) (match_:∀i<L,f i=entry (a++p::qs) i):
    ∀i<L,update f a.length i=entry ((a++[p])++qs.map (clear p)) i:=by
  intro i hi
  have root:a.length<L:=by simp only [List.length_append,List.length_cons] at len;omega
  have fp:f a.length=p:=by rw [match_ _ root,entry_right _ _ _ le_rfl,Nat.sub_self];rfl
  by_cases left:i<a.length
  · rw [update,if_neg (by omega),match_ i hi,entry_left _ _ _ left,List.append_assoc,entry_left _ _ _ left]
  · by_cases same:i=a.length
    · subst i;rw [update,if_neg (by omega),fp,List.append_assoc,entry_right _ _ _ le_rfl,Nat.sub_self];rfl
    · have k:a.length+1 ≤ i:=by omega
      let j:=i-(a.length+1)
      have id:i=a.length+1+j:=by dsimp [j];omega
      have low:j<qs.length:=by simp only [List.length_append,List.length_cons] at len;omega
      have lr:(a++[p]).length=a.length+1:=by simp
      have read:entry (a++p::qs) i=entry qs j:=by
        rw [entry_right _ _ _ (by omega),show i-a.length=j+1 by omega];rfl
      rw [update,if_pos (by omega),fp,match_ i hi,read,entry_right _ _ _ (by omega),lr]
      exact (entry_mapped (clear p) qs j low).symm

def sortedRows : ℕ→List (Poly n)→List (Poly n)
  | 0,_=>[]
  | _+1,[]=>[]
  | t+1,p::qs=>p::sortedRows t (qs.map (clear p))

theorem finished (s : ℕ) (qs a : List (Poly n)) (f : ℕ→Poly n) (L : ℕ)
    (cap:qs.length=s) (size:(a++qs).length=L) (match_:∀i<L,f i=entry (a++qs) i):
    ∀i<L,whole a.length f s i=entry (a++sortedRows s qs) i:=by
  induction s generalizing qs a f with
  | zero=>
    have nil:qs=[]:=List.length_eq_zero_iff.mp cap;subst qs;exact match_
  | succ s ih=>
    cases qs with
    | nil=>simp at cap
    | cons p qs=>
      have len:qs.length=s:=by simpa using cap
      have M:=next_entry a qs p f L size match_
      have size':((a++[p])++qs.map (clear p)).length=L:=by simpa [List.length_append] using size
      have rec_:=ih (qs.map (clear p)) (a++[p]) (update f a.length)
        (by simpa only [List.length_map] using len) size' M
      simpa only [whole,sortedRows,List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] using rec_

theorem final_row (qs : List (Poly n)) (i : ℕ) (hi:i<qs.length):
    matrix (entry qs) qs.length i=entry (sortedRows qs.length qs) i:=by
  rw [←whole_zero];exact finished qs.length qs [] (entry qs) qs.length rfl rfl (fun _ _=>rfl) i hi

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.final_row


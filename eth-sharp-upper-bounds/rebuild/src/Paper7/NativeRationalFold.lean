import Paper7.NativeRationalDigits

namespace Paper7.NativeRational

def suffixPair (q:ℕ→ℕ) (N j:ℕ):ℕ×ℕ:=
  pairFold ((List.range' (N-j) j).map q)

theorem suffix_zero (q:ℕ→ℕ) (N:ℕ):suffixPair q N 0=(0,1):=rfl

theorem suffix_step (q:ℕ→ℕ) (N j:ℕ) (within:j<N):
    suffixPair q N (j+1)=convStep (q (N-1-j)) (suffixPair q N j):=by
  have one:N-(j+1)=N-1-j:=by omega
  have two:N-1-j+1=N-j:=by omega
  simp only [suffixPair,List.range'_succ,List.map_cons,pairFold,one,two]

theorem suffix_all (q:ℕ→ℕ) (N:ℕ):
    suffixPair q N N=pairFold ((List.range N).map q):=by
  simp only [suffixPair,Nat.sub_self,List.range_eq_range']

theorem fold_bound (qs:List ℕ) (m:ℕ) (bound:∀q∈qs,q≤m):
    (pairFold qs).1≤(m+2)^qs.length ∧ (pairFold qs).2≤(m+2)^qs.length:=by
  induction qs with
  | nil=>simp only [pairFold,List.length_nil,pow_zero];omega
  | cons q qs ih=>
    have qb:q≤m:=bound q (List.mem_cons_self ..)
    have tail:=ih (fun z hz=>bound z (List.mem_cons_of_mem q hz))
    have pos:1≤(m+2)^qs.length:=Nat.one_le_pow _ _ (by omega)
    simp only [pairFold,convStep,List.length_cons,pow_succ]
    split_ifs
    · constructor <;> nlinarith
    · constructor
      · nlinarith [Nat.mul_le_mul qb tail.1]
      · nlinarith

theorem suffix_bound (q:ℕ→ℕ) (N j m:ℕ) (within:j≤N)
    (bound:∀i<N,q i≤m):
    (suffixPair q N j).1≤(m+2)^j ∧ (suffixPair q N j).2≤(m+2)^j:=by
  have h:=fold_bound ((List.range' (N-j) j).map q) m (by
    intro z hz
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hz
    have index:=List.mem_range'.mp hi
    exact bound i (by omega))
  simpa only [suffixPair,List.length_map,List.length_range'] using h

end Paper7.NativeRational
#print axioms Paper7.NativeRational.suffix_bound

import Paper7.BackdoorPhysicalRoute

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Trits

def value : List (Fin 3)→ℕ
  | []=>0
  | d::ds=>d.val+3*value ds
def word : ℕ→ℕ→List (Fin 3)
  | 0,_=>[]
  | h+1,j=>⟨j%3,Nat.mod_lt _ (by decide)⟩::word h (j/3)

theorem length_word (h j:ℕ):(word h j).length=h:=by induction h generalizing j with
  | zero=>rfl
  | succ h ih=>simp only [word,List.length_cons,ih]
theorem bounded (ds:List (Fin 3)) : value ds<3^ds.length:=by
  induction ds with
  | nil=>decide
  | cons d ds ih=>change d.val+3*value ds<3^(ds.length+1);rw [pow_succ];have:=d.isLt;omega

theorem decoded (ds:List (Fin 3)):word ds.length (value ds)=ds:=by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>
    simp only [List.length_cons,value,word]
    congr 1
    · apply Fin.ext;simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt d.isLt]
    · have eq:(d.val+3*value ds)/3=value ds:=by rw [Nat.add_comm,Nat.mul_add_div (by decide:0<3),Nat.div_eq_of_lt d.isLt,Nat.add_zero]
      rw [eq,ih]

theorem encoded (h j:ℕ) (small:j<3^h):value (word h j)=j:=by
  induction h generalizing j with
  | zero=>simp only [pow_zero] at small;change 0=j;omega
  | succ h ih=>
    have size:j/3<3^h:=(Nat.div_lt_iff_lt_mul (by decide:0<3)).mpr (by simpa only [pow_succ] using small)
    change j%3+3*value (word h (j/3))=j;rw [ih _ size,Nat.add_comm,Nat.div_add_mod]

def advance : List (Fin 3)→Bool×List (Fin 3)
  | []=>(true,[])
  | d::ds=>if d=2 then let tail:=advance ds;(tail.1,0::tail.2) else (false,(d+1)::ds)

theorem advance_length (ds:List (Fin 3)):(advance ds).2.length=ds.length:=by
  induction ds with
  | nil=>rfl
  | cons d ds ih=>by_cases hi:d=2 <;>simp [advance,hi,ih]

theorem advance_value (ds:List (Fin 3)):
    (advance ds).1=decide (value ds+1=3^ds.length) ∧ value (advance ds).2=(if value ds+1=3^ds.length then 0 else value ds+1):=by
  induction ds with
  | nil=>simp [advance,value]
  | cons d ds ih=>
    obtain ⟨carry,num⟩:=ih;have low:=bounded ds;have hp:0<3^ds.length:=pow_pos (by decide) _
    fin_cases d <;>simp only [advance,value,List.length_cons,pow_succ,Fin.reduceFinMk,Fin.reduceEq,Fin.isValue,
      if_false,if_true,Fin.reduceAdd,Nat.zero_add,carry,num] <;>(try split_ifs) <;>simp_all <;>omega

theorem state (h j:ℕ) (small:j<3^h):
    (advance (word h j)).1=decide (j+1=3^h) ∧ (advance (word h j)).2=word h (if j+1=3^h then 0 else j+1):=by
  have w:=word h j;obtain ⟨carry,num⟩:=advance_value (word h j)
  rw [encoded h j small,length_word] at carry num
  refine ⟨carry,?_⟩;rw [←num]
  have len:=(advance_length (word h j)).trans (length_word h j)
  exact (len ▸ decoded (advance (word h j)).2).symm

theorem solutions (L:Input n r) (allow:Support n) (b:ℕ):
    (∃j<3^b,(output L (route L allow (some ∅) (word b j))).isSome) ↔ ∃T:Support n,T⊆allow ∧ T.card≤b ∧ Low L T:=by
  rw [←plan_iff];constructor
  · rintro ⟨j,_,hit⟩;exact ⟨word b j,length_word ..,hit⟩
  · rintro ⟨ds,sz,hit⟩;refine ⟨value ds,sz ▸ bounded ds,?_⟩;rwa [←sz,decoded]

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Trits
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Trits.solutions
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Trits.state


import Paper7.AlgebraPermissionExposedPairStream
import Paper7.AlgebraPermissionExposedCompactRank

/-! A returned word supplies just its data bits and one delimiter.
Word beginnings and within-word positions are recoverable from this
single variable-length stream, including zero-valued last bits. -/
namespace Paper7.PermissionExposedResponseTokens
open PermissionExposedPairStream PermissionExposedWriteLoop PermissionExposedCompactRank NativeBinary
def endToken:Pair_:=(false,false)
def cells (xs:List Bool):List Pair_:=(xs.map (fun b=>(true,b)))++[endToken]
def tokens (xs:ℕ→List Bool) (r:ℕ):List Pair_:=(List.range r).flatMap (fun i=>cells (xs i))
def loc (xs:ℕ→List Bool) (i:ℕ):=(tokens xs i).length
def at_ (ps:List Pair_) (i:ℕ):Pair_:=ps[i]?.getD endToken
def stop_ (ps:List Pair_) (i:ℕ):Bool:=!(at_ ps i).1
def wire (xs:ℕ→List Bool) (r:ℕ):=raw (tokens xs r)

theorem pair_ (ps:List Pair_) (j:ℕ):
    memory (raw ps) (2*j:ℕ)=(at_ ps j).1 ∧ memory (raw ps) (2*j+1:ℕ)=(at_ ps j).2:=by
  induction ps generalizing j with
  | nil=>exact ⟨memory_blank [] _ (.inr (by simp)),memory_blank [] _ (.inr (by simp;omega))⟩
  | cons p ps ih=>
    cases j with
    | zero=>exact ⟨rfl,rfl⟩
    | succ j=>
      let first_:List Bool:=[p.1,p.2]
      have left_:2*(j+1)=first_.length+2*j:=by change 2*(j+1)=2+2*j;omega
      have right_:2*(j+1)+1=first_.length+(2*j+1):=by change 2*(j+1)+1=2+(2*j+1);omega
      change memory (first_++raw ps) _=(at_ ps j).1 ∧ memory (first_++raw ps) _=(at_ ps j).2
      constructor
      · rw [left_,suffix_memory];exact (ih j).1
      · rw [right_,suffix_memory];exact (ih j).2

theorem more (xs:ℕ→List Bool) (i:ℕ):tokens xs (i+1)=tokens xs i++cells (xs i):=by
  simp only [tokens,List.range_succ,List.flatMap_append,List.flatMap_singleton]
theorem len_step (xs:ℕ→List Bool) (i:ℕ):loc xs (i+1)=loc xs i+(xs i).length+1:=by
  rw [loc,more,List.length_append,cells,List.length_append,List.length_map];change loc xs i+((xs i).length+1)=_;omega
theorem tail_ (xs:ℕ→List Bool) {j r:ℕ} (hr:j≤r):∃l,tokens xs r=tokens xs j++l:=by
  induction r,hr using Nat.le_induction with
  | base=>exact ⟨[],(List.append_nil _).symm⟩
  | succ r _ ih=>obtain ⟨l,h⟩:=ih;exact ⟨l++cells (xs r),by rw [more,h,List.append_assoc]⟩
theorem datum (xs:ℕ→List Bool) {r j i:ℕ} (hj:j<r) (hi:i<(xs j).length):
    at_ (tokens xs r) (loc xs j+i)=(true,(xs j)[i]):=by
  obtain ⟨l,hl⟩:=tail_ xs hj
  rw [hl,more,List.append_assoc]
  simp only [at_,loc,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  have inside:i<(cells (xs j)).length:=by simp only [cells,List.length_append,List.length_map,List.length_singleton];omega
  rw [List.getElem?_append_left inside]
  simp only [cells,List.getElem?_append_left (by simpa using hi:i<((xs j).map (fun b=>(true,b))).length),
    List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]

theorem end_ (xs:ℕ→List Bool) {r j:ℕ} (hj:j<r):
    at_ (tokens xs r) (loc xs j+(xs j).length)=endToken:=by
  obtain ⟨l,hl⟩:=tail_ xs hj
  rw [hl,more,List.append_assoc]
  simp only [at_,loc,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  have in_: (xs j).length<(cells (xs j)).length:=by simp [cells]
  rw [List.getElem?_append_left in_]
  simp [cells]
theorem flat (f:ℕ→Bool) (a k:ℕ) (no:∀i<k,f (a+i)=false):rank f (a+k)=rank f a:=by
  induction k with
  | zero=>rw [Nat.add_zero]
  | succ k ih=>rw [←Nat.add_assoc,step,no k (Nat.lt_succ_self _),ih (fun i hi=>no i (by omega))];rfl
theorem ranked (xs:ℕ→List Bool) {r j:ℕ} (hj:j≤r):
    rank (stop_ (tokens xs r)) (loc xs j)=j:=by
  let f:=stop_ (tokens xs r)
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [len_step,step]
    have zero (i:ℕ) (hi:i<(xs j).length):f (loc xs j+i)=false:=by
      change (!(at_ (tokens xs r) _).1)=false;rw [datum xs (by omega:j<r) hi];rfl
    have one:f (loc xs j+(xs j).length)=true:=by
      change (!(at_ (tokens xs r) _).1)=true;rw [end_ xs (by omega:j<r)];rfl
    change rank f (loc xs j+(xs j).length)+(f (loc xs j+(xs j).length)).toNat=j+1
    rw [flat f _ _ zero,one,show rank f (loc xs j)=j from ih (by omega)];rfl

def Start (f:ℕ→Bool) (j i:ℕ):Prop:=rank f i=j ∧ (i=0 ∨ f (i-1)=true)
theorem unique {f:ℕ→Bool} {r x y:ℕ} (a:Start f r x) (b:Start f r y):x=y:=by
  have before {i j:ℕ} (lt:i<j) (p:Start f r i) (q:Start f r j):False:=by
    have yes:f (j-1)=true:=q.2.resolve_left (by omega)
    have high:rank f (j-1)<rank f j:=ordered f (by omega) yes
    have low:=mono f (show i≤j-1 by omega);rw [p.1] at low;rw [q.1] at high;omega
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim (before h a b)
  · exact h
  · exact False.elim (before h b a)
theorem actual_start (xs:ℕ→List Bool) {r j:ℕ} (hj:j≤r):Start (stop_ (tokens xs r)) j (loc xs j):=by
  refine ⟨ranked xs hj,?_⟩;cases j with
  | zero=>exact .inl rfl
  | succ j=>
    right;rw [len_step,Nat.add_sub_cancel]
    change (!(at_ (tokens xs r) _).1)=true;rw [end_ xs hj];rfl
theorem active (xs:ℕ→List Bool) {r j:ℕ} (hj:j<r) (i:ℕ):
    (rank (stop_ (tokens xs r)) (loc xs j+i)=j ∧ stop_ (tokens xs r) (loc xs j+i)=false) ↔ i<(xs j).length:=by
  let f:=stop_ (tokens xs r)
  have final_:f (loc xs j+(xs j).length)=true:=by unfold f stop_;rw [end_ xs hj];rfl
  by_cases live:i<(xs j).length
  · have zero (t:ℕ) (ht:t<(xs j).length):f (loc xs j+t)=false:=by unfold f stop_;rw [datum xs hj ht];rfl
    exact ⟨fun _=>live,fun _=>⟨(flat f _ i (fun t ht=>zero t (ht.trans live))).trans (ranked xs hj.le),zero i live⟩⟩
  · refine ⟨fun h=>False.elim ?_,fun h=>(live h).elim⟩
    by_cases eq:i=(xs j).length
    · have bad:=h.2;rw [eq] at bad;exact Bool.noConfusion (bad.symm.trans final_)
    · have after_:loc xs (j+1)≤loc xs j+i:=by rw [len_step];omega
      have monotone:=mono f after_;rw [ranked xs hj,h.1] at monotone;omega

theorem bound (xs:ℕ→List Bool) (r S:ℕ) (fit:∀i<r,(xs i).length≤S):
    ∀j≤r,loc xs j≤j*(S+1):=by
  intro j hj;induction j with
  | zero=>exact Nat.zero_le _
  | succ j ih=>rw [len_step,Nat.succ_mul];have:=ih (by omega);have:=fit j (by omega);omega
#print axioms actual_start
#print axioms active
end Paper7.PermissionExposedResponseTokens

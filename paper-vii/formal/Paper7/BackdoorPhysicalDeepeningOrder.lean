import Paper7.BackdoorPhysicalDeepeningMaps

namespace Paper7.QuadraticVerifier.BackdoorCount.Deepening
open Explicit Combined CircuitLanguages
open scoped BigOperators

def Feasible (L:BackdoorCount.Input n r) (A:Support n) (j:ℕ):Prop:=∃B:Support n,B⊆A ∧ B.card≤j ∧ Low L B
noncomputable def height (L:BackdoorCount.Input n r) (A:Support n):ℕ:=by
  classical
  exact Nat.find (p:=fun j=>Feasible L A j ∨ j=n) ⟨n,Or.inr rfl⟩

theorem height_le (L:BackdoorCount.Input n r) (A:Support n):height L A≤n:=by
  classical
  exact Nat.find_min' _ (Or.inr rfl)
theorem height_end (L:BackdoorCount.Input n r) (A:Support n):Feasible L A (height L A) ∨ height L A=n:=by
  classical
  exact Nat.find_spec (p:=fun j=>Feasible L A j ∨ j=n) ⟨n,Or.inr rfl⟩
theorem before (L:BackdoorCount.Input n r) (A:Support n) (j:ℕ) (less:j<height L A):¬Feasible L A j:=by
  classical
  exact fun h=>(Nat.find_min (p:=fun k=>Feasible L A k ∨ k=n) _ less) (Or.inl h)

theorem final_status (L:BackdoorCount.Input n r) (A:Support n) (st:SearchState n) (val:Valid L A (height L A) st):
    (st.1=true ↔ ∃B:Support n,B⊆A ∧ Low L B) ∧
    (st.1=true → st.2.card=height L A ∧ st.2⊆A ∧ Low L st.2):=by
  constructor
  · constructor
    · intro q;have h:=val.2 q;exact ⟨st.2,h.1,h.2.2⟩
    · rintro ⟨B,sub,low⟩;apply val.1.mpr;rcases height_end L A with done_|eq
      · exact done_
      · have q:B.card≤n:=by simpa using Finset.card_le_univ B
        exact ⟨B,sub,q.trans_eq eq.symm,low⟩
  · intro q;have h:=val.2 q
    refine ⟨le_antisymm h.2.1 ?_,h.1,h.2.2⟩
    by_contra! shorter;exact (before L A _ shorter) ⟨st.2,h.1,le_rfl,h.2.2⟩

def words (L:BackdoorCount.Input n r) (A:Support n) (h:ℕ) (ok:Bool) (j:ℕ):List Bool:=
  if j≤h then Fields.bits (Explicit.Original.input L A j) else response L ok
def stop (h j:ℕ):Bool:=decide (h<j)

theorem words_len (L:BackdoorCount.Input n r) (A:Support n) (h j:ℕ) (ok:Bool):
    (words L A h ok j).length≤256*(Explicit.Original.dimension L)^2:=by
  unfold words;split
  · rw [Fields.bits,List.length_ofFn];have q:=(lengths L A j ok).1
    change (false::Fields.bits (Explicit.Original.input L A j)).length+1≤_ at q
    simp only [List.length_cons,Fields.bits,List.length_ofFn] at q;omega
  · have q:=(lengths L A j ok).2.2.2
    have a:n+1≤Explicit.Original.dimension L:=by change n+1≤n+r+(occurrences L).length+1;omega
    have sq:Explicit.Original.dimension L≤(Explicit.Original.dimension L)^2:=by rw [pow_two];simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Explicit.Original.dimension L) (by omega :1≤Explicit.Original.dimension L)
    omega

theorem transition (L:BackdoorCount.Input n r) (A:Support n) (st:ℕ→SearchState n) (j:ℕ) (valid:∀i≤height L A,Valid L A i (st i)) (now:j≤height L A):
    let h:=height L A;let ok:=(st h).1
    nextBits L A j (st j).1=stop h (j+1)::words L A h ok (j+1):=by
  let h:=height L A;have cap:h≤n:=height_le L A;have v:=valid j now
  by_cases end_:j=height L A
  · subst j;simp only [stop,words,Nat.lt_succ_self,decide_true,Nat.not_succ_le_self,if_false]
    by_cases y:(st (height L A)).1=true
    · simp [nextBits,y]
    · have done_:height L A=n:=(height_end L A).resolve_left (fun hy=>y (v.1.mpr hy))
      have off:(st (height L A)).1=false:=Bool.eq_false_iff.mpr y
      rw [nextBits,off];simp [done_,response]
  · have low:j<height L A:=lt_of_le_of_ne now end_
    have miss:¬(st j).1=true:=fun x=>before L A j low (v.1.mp x)
    have small:j<n:=low.trans_le cap
    simp [nextBits,miss,small.ne,stop,words,Nat.succ_le_of_lt low,show ¬height L A<j+1 by omega]

theorem geometric (h:ℕ):(∑j∈Finset.range (h+1),3^j)≤2*3^h ∧ h≤3^h:=by
  induction h with
  | zero=>simp
  | succ h ih=>
    obtain ⟨a,b⟩:=ih
    have pos:0<3^h:=pow_pos (by decide) _
    rw [Finset.sum_range_succ,pow_succ];omega

theorem weight (L:BackdoorCount.Input n r) (A:Support n) (st:ℕ→SearchState n) (valid:∀i≤height L A,Valid L A i (st i)):
    let h:=height L A; (∑i∈Finset.range (h+1),(3^i+charge L (st i)))≤3*(3^h+charge L (st h)):=by
  let h:=height L A
  have low:∀j∈Finset.range h,charge L (st j)=1:=by
    intro j hj;have le:j<h:=Finset.mem_range.mp hj;have no:¬(st j).1=true:=fun q=>before L A j le ((valid j le.le).1.mp q)
    simp [charge,no,trivial_mass]
  have early:(∑j∈Finset.range h,charge L (st j))=h:=by rw [Finset.sum_congr rfl low];simp
  have both:=geometric h
  change (∑i∈Finset.range (h+1),(3^i+charge L (st i)))≤_
  rw [Finset.sum_add_distrib,Finset.sum_range_succ (f:=fun j=>charge L (st j)),early]
  change _≤3*(3^h+charge L (st h));omega

end Paper7.QuadraticVerifier.BackdoorCount.Deepening
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Deepening.weight


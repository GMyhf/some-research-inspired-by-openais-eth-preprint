import Paper7.RegionTableTapeRound
import Paper7.RegionHierarchyPhysicalTrace

namespace Paper7.RegionHierarchy.Tables.SequentialTable
open WordSimulation.MultiTape

def effect (m:Memory) (key:List Bool):Option Bool→Memory
  | none=>m
  | some b=>put m key b

theorem changed_file (m:Memory) (tail:List Bool) (w:Option Bool):
    let key:=true::tail;changed w (physical m) (BinaryLoader.value key 0)=physical (effect m key w):=by
  let key:=true::tail;let id:=BinaryLoader.value key 0
  funext z;by_cases here:z=(id:ℤ)
  · subst z;change changed w (physical m) id id=_
    rw [changed,Function.update_self]
    cases w with
    | none=>rfl
    | some b=>change b=physical (put m (true::tail) b) (BinaryLoader.value (true::tail) 0)
              rw [physical_at,put,Function.update_self]
  · change changed w (physical m) id z=physical (effect m key w) z;rw [changed,Function.update_of_ne here]
    cases w with
    | none=>rfl
    | some b=>
      change physical m z=physical (put m key b) z
      by_cases neg:z<0
      · simp [physical,neg]
      · have away:BinaryLoader.binary z.toNat≠key:=by
          intro eq;apply here;have h:=congrArg (fun bs=>BinaryLoader.value bs 0) eq
          change BinaryLoader.value (BinaryLoader.binary z.toNat) 0=id at h;rw [BinaryLoader.binary_value] at h;omega
        simp only [physical,if_neg neg,put,Function.update_of_ne away]

theorem unit_heads (M:Machine q k B) (C:Config q k B) (z:∀i,C.head i=0) (t:ℕ):Inside t (run M C t):=by
  induction t with
  | zero=>intro i;simp [run,z]
  | succ n ih=>
    intro i;have old:=ih i
    let s:=run M C n
    let mv:=(WordSimulation.MultiTape.result M (code (read s))).move i
    change -((n+1:ℕ):ℤ)≤s.head i+displacement mv ∧ s.head i+displacement mv≤((n+1:ℕ):ℤ)
    change -(n:ℤ)≤s.head i ∧ s.head i≤(n:ℤ) at old
    have bound (i:Fin 3):(-1:ℤ)≤displacement i ∧ displacement i≤1:=by fin_cases i <;>decide
    have move:=bound mv;omega

def shortPrice (U exponent:ℕ):ℕ:=
  let len:=4*(U+1);let N:=8*(U+1)^2*U^exponent
  len*(4*N+3)+(len+N)+3

/-- On short interfaces a read or write to the materialized RAM is an
ordinary repeatable tape subroutine. It returns the former bit in control,
preserves every other cell and brings every head back to zero. -/
theorem short_access {a:Fin n→ℕ} (U exponent:ℕ) (v:Fin n) (x:Interface a v) (j:ℕ) (m:Memory) (w:Option Bool)
    (budget:a v≤U) (small:2^a v≤U^exponent):
    let key:=address U v x j;let start_:=boot key (physical m)
    ∃t,t≤shortPrice U exponent ∧ (∀u≤t,Inside (shortPrice U exponent) (run (accessor w) start_ u)) ∧
      (accessor w).table[code (read (run (accessor w) start_ t))]=none ∧
      (∀i,(run (accessor w) start_ t).head i=0) ∧ (run (accessor w) start_ t).register (Sequential.rightRef (q:=3) (2:Fin 3))=m key ∧
      (∀z,(run (accessor w) start_ t).tape 1 z 2=physical (effect m key w) z):=by
  let key:=address U v x j;let N:=8*(U+1)^2*U^exponent;let id:=BinaryLoader.value key 0;let len:=4*(U+1)
  obtain ⟨t,clk,eq,halt⟩:=access w key (physical m)
  have keyLen:key.length≤len:=by rw [address_len];have bits:=public_bits U;change _≤4*(U+1);omega
  have ij:id≤N:=by
    have bound:id<2^key.length:=by simpa only [Nat.zero_add,Nat.one_mul] using address_upper key 0
    exact (bound.le.trans (address_cells U v x j)).trans (Nat.mul_le_mul_left _ small)
  have first:BinaryLoader.work key 0≤len*(4*N+3):=(BinaryLoader.work_bound key 0).trans (Nat.mul_le_mul keyLen (by change 4*id+3≤4*N+3;omega))
  have time_:t≤shortPrice U exponent:=by
    change t≤BinaryLoader.work key 0+max key.length id+3 at clk
    change t≤len*(4*N+3)+(len+N)+3;omega
  refine ⟨t,time_,?_,halt,?_,?_,?_⟩
  · intro u hu;exact (unit_heads _ _ (fun i=>by change (image key (physical m) 0 0).head i=0;rw [heads];fin_cases i <;>rfl) u).enlarge (hu.trans time_)
  · intro i;rw [eq];exact at_origin w key (physical m) i
  · rw [eq,old_bit];exact physical_at m _
  · intro z;rw [eq]
    change changed w (physical m) id z=physical (effect m key w) z
    exact congrFun (changed_file m _ w) z

end Paper7.RegionHierarchy.Tables.SequentialTable
#print axioms Paper7.RegionHierarchy.Tables.SequentialTable.short_access


import Paper7.FinitePrecisionAtomicPrices
import Paper7.AlgebraCountCNF
import Paper7.AlgebraFourierCommunication

/-! The precision, enumeration and communication statements use literally
the same input words and counted integer. -/

namespace Paper7.FinitePrecision.AtomicPins

open Paper7.DistributedBit Paper7.CountCNF Paper7.DefinitionalCNF

def join {r P} (u v:Words r P) : Pins r P := Sum.elim u v

theorem same_count {r P} (s:Fin r→ℕ) (u v:Words r P) :
    count s (join u v)=Paper7.DistributedBit.count s u v := rfl

theorem pinned_cnf_count {r P} (s:Fin r→ℕ) (hs:∀i,s i<P) (u v:Words r P) :
    Nat.card {a // Holds (concrete (W:=r.size) (S:=P) s (Nat.lt_size_self r).le u v) a}=
      count s (join u v) := (succinct_family s hs u v).1

theorem pinned_cnf_bit {r P} (s:Fin r→ℕ) (hs:∀i,s i<P) (j:ℕ) (u v:Words r P) :
    ((Nat.card {a // Holds (concrete (W:=r.size) (S:=P) s (Nat.lt_size_self r).le u v) a}).testBit j).toNat=
      bit s j (join u v) := by rw [pinned_cnf_count s hs,bit]

theorem communication_same {r P j} (s:Fin r→ℕ) (hP:j<P) :
    IsLeast {C|∃a:OneWay (Words r P) (Words r P),a.depth≤C ∧
      ∀u v,a.eval u v=(count s (join u v)).testBit j} (length s j) := one_way_optimum s hP

theorem inactive_iff {r j} (s:Fin r→ℕ) : length s j=0 ↔ ∀i,j<s i := by
  classical
  rw [length,Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>Nat.zero_le _)]
  simp only [Finset.mem_univ,true_implies]
  exact forall_congr' (fun i=>by omega)

theorem active_minimum {r j} (s:Fin r→ℕ) (h:0<length s j) :
    ∃k,s k≤j ∧ ∀i,s k≤s i := by
  obtain ⟨a,ha,hall,⟨k,hk⟩⟩:=Paper7.DistributedBit.visible_minimum s h
  exact ⟨k,hk ▸ ha,hk ▸ hall⟩

/-- In the schoolbook cost model, inputs are read bitwise once and each
central word operation costs at most a constant times the square of its width. -/
theorem schoolbook_bound {r P} (s:Fin r→ℕ) (base t c:ℕ) :
    2*r*P+wordCost s base t*(c*(t+1)^2)≤
      2*r*P+(3*r+(t+1)*(4*Nat.clog 2 (t+1)+2))*(c*(t+1)^2) := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (wordCost_bound s base t)) _

#print axioms pinned_cnf_count
#print axioms pinned_cnf_bit
#print axioms communication_same
#print axioms active_minimum
#print axioms schoolbook_bound

end Paper7.FinitePrecision.AtomicPins

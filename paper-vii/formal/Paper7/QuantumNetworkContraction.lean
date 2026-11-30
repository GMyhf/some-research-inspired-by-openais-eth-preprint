import Paper7.QuantumNetworkPorts
import Paper7.QuantumMarginalCoordinates

/-! Enumerating the actual 4G binary wires visits each chronological
port vector once. Both the incidence list and the contraction use
these same integer-named wires. -/
noncomputable section
namespace Paper7.QuantumNetwork
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier QuantumCircuit
open scoped BigOperators
def pick (t:Token) (i:ℕ):Bool:=match i with | 0=>t.1.1 | 1=>t.1.2 | 2=>t.2.1 | _=>t.2.2
def spill:(m:ℕ)→Ports m→ℕ→Bool
  | 0,_,_=>false
  | m+1,(q,qs),i=>if i<4 then pick q i else spill m qs (i-4)
theorem restore (gs:List (Gate n)) (r:ℕ) (s:ℕ→Bool) (p:Ports (stages gs))
    (same_:∀i<4*stages gs,s (4*r+i)=spill _ p i):inputs gs r s=p:=by
  induction gs generalizing r with
  | nil=>change PUnit.unit=p;cases p;rfl
  | cons g gs ih=>
    cases g with
    | single j g=>exact ih r p same_
    | double a b _ g=>
      rcases p with ⟨v,p⟩
      have low (i:ℕ) (h:i<4):s (4*r+i)=pick v i:=by
        rw [same_ i (by simp only [stages];omega)];exact if_pos h
      have head_:token r s=v:=by
        rcases v with ⟨⟨a,b⟩,⟨c,d⟩⟩;unfold token leftIn rightIn leftOut rightOut
        rw [←Nat.add_zero (4*r),low 0 (by decide),low 1 (by decide),low 2 (by decide),low 3 (by decide)];rfl
      change (token r s,inputs gs (r+1) s)=(v,p);rw [head_,ih];intro i hi
      rw [show 4*(r+1)+i=4*r+(4+i) by omega,same_ _ (by simp only [stages];omega)]
      change (if 4+i<4 then pick v (4+i) else spill (stages gs) p (4+i-4))=spill _ p i
      rw [if_neg (by omega),show 4+i-4=i by omega]
def extend {m:ℕ} (s:Fin m→Bool) (i:ℕ):Bool:=if h:i<m then s ⟨i,h⟩ else false
def assign (gs:List (Gate n)) (s:Fin (4*stages gs)→Bool):Ports (stages gs):=inputs gs 0 (extend s)
theorem onto (gs:List (Gate n)):Function.Surjective (assign gs):=by
  intro p;refine ⟨fun i=>spill _ p i.val,restore gs 0 _ p ?_⟩
  intro i hi;simp [extend,hi]
theorem port_card (m:ℕ):Fintype.card (Ports m)=2^(4*m):=by
  induction m with
  | zero=>rfl
  | succ m ih=>
    change Fintype.card (Token×Ports m)=_;rw [Fintype.card_prod,ih]
    change 16*(2^(4*m))=2^(4*(m+1));rw [Nat.mul_add,pow_add];ring
def wiring (gs:List (Gate n)):(Fin (4*stages gs)→Bool)≃Ports (stages gs):=
  Equiv.ofBijective (assign gs) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨onto gs,by simp [port_card]⟩)
theorem original_sum (gs:List (Gate n)) (x y:Basis n):
    (∑s:Fin (4*stages gs)→Bool,score (compile gs 0 (start x) y) (extend s))=
      value (QuantumMarginal.numerator gs x y):=by
  simp_rw [same];rw [QuantumMarginal.numerator,QuantumMarginal.val_sum]
  exact Equiv.sum_comp (wiring gs) (fun p=>value (fixed gs (initial x) y p))
#print axioms original_sum
end Paper7.QuantumNetwork
end

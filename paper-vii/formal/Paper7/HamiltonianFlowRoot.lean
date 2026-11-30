import Paper7.HamiltonianFlowNetwork

/-! Closing the open graph chooses exactly two root demand configurations:
the precomputed constant coefficient, or one genuine tail request with
the source's remaining degree budget. Every nonroot register is pinned. -/
noncomputable section
namespace Paper7.HamiltonianLedger
open HamiltonianFlow HamiltonianResidual HamiltonianNetwork TreeDescent MvPolynomial SharedCircuit
open scoped BigOperators Classical
variable {I K:Type} [Field K] {n:ℕ}

def cold (n k:ℕ):State n (k+1):=fun _=>0
def hot (i:Fin n) (k:ℕ):State n (k+1):=Option.elim' ⟨k,by omega⟩ (fun j=>if j=i then 1 else 0)
theorem hot_head (i:Fin n) (k:ℕ):hot i k (some i)=1:=by simp [hot,Option.elim']
theorem distinct (i:Fin n) (k:ℕ):cold n k≠hot i k:=by
  intro h;have hh:=congrFun h (some i);rw [hot_head] at hh
  have vv:=congrArg Fin.val hh;change (0:ℕ)=1 at vv;omega

abbrev RootFacet (n:ℕ):=Unit⊕Boundary n
def rootPorts (i:Fin n):RootFacet n→Fin 5→Boundary n
  | .inl _=>fun _=>some i
  | .inr j=>![some i,j,j,j,j]

def rootWeights (i:Fin n) (k:ℕ) (base:K) (f:RootFacet n) (z:Fin 5→Alphabet (k+1)):Wire K I:=
  match f with
  | .inl _=>.inr (if z 0=1 then 1 else base)
  | .inr j=>.inr (if z 1=(if z 0=1 then hot i k j else cold n k j) then 1 else 0)

def pins (i:Fin n) (k:ℕ) (base:K):Rows (Boundary n) (Alphabet (k+1)) I K 5:=
  ⟨RootFacet n,inferInstance,rootPorts i,rootWeights i k base⟩

theorem pinned (i:Fin n) (k:ℕ) (base:K) (x:State n (k+1)):
    (pins (I:=I) i k base).value x=if x=cold n k then C base else if x=hot i k then 1 else 0:=by
  let r:=fun f:RootFacet n=>Wire.evalMap C X (rootWeights (I:=I) i k base f (x∘rootPorts i f))
  change (∏f,r f)=_
  let use_:=x (some i)=1
  let dest:=if use_ then hot i k else cold n k
  have main (t:Unit):r (.inl t)=if use_ then 1 else C base:=by
    change C (if use_ then 1 else base)=_;split <;>simp
  have same (j:Boundary n):r (.inr j)=if x j=dest j then 1 else 0:=by
    change C (if x j=(if use_ then hot i k j else cold n k j) then (1:K) else 0)=_
    by_cases s:use_ <;>simp only [s,if_true,if_false,dest] <;>split <;>simp
  rw [Fintype.prod_sum_type,Fintype.prod_unique,main];simp_rw [same]
  rw [Fintype.prod_boole]
  by_cases s:use_
  · have bad:x≠cold n k:=by
      intro h;have hh: x (some i)=1:=s;rw [h] at hh;have vv:=congrArg Fin.val hh;change (0:ℕ)=1 at vv;omega
    by_cases eq:x=hot i k
    · have all_:∀j,x j=dest j:=by simpa only [dest,s,if_true] using congrFun eq
      rw [if_pos s,if_pos all_,if_neg bad,if_pos eq,mul_one]
    · have bad':¬∀j,x j=dest j:=by simpa only [dest,s,if_true,←_root_.funext_iff] using eq
      rw [if_pos s,if_neg bad',if_neg bad,if_neg eq,mul_zero]
  · have bad:x≠hot i k:=fun h=>s ((congrFun h (some i)).trans (hot_head ..))
    by_cases eq:x=cold n k
    · have all_:∀j,x j=dest j:=by simpa only [dest,s,if_false] using congrFun eq
      rw [if_neg s,if_pos all_,if_pos eq,mul_one]
    · have bad':¬∀j,x j=dest j:=by simpa only [dest,s,if_false,←_root_.funext_iff] using eq
      rw [if_neg s,if_neg bad',if_neg eq,if_neg bad,mul_zero]

theorem low_cold (k:ℕ):energy (cold n k)=0:=by simp [energy,cold]

theorem low_hot (i:Fin n) (k:ℕ):energy (hot i k)=k+1:=by
  unfold energy;simp [hot,Option.elim',apply_ite,Nat.add_comm];exact Nat.mod_eq_of_lt (by omega)

theorem cold_value (p:Program (ArithGate I K) n) (k:ℕ):objective p (cold n k)=1:=by
  simp [objective,cold,budget,powers,cut]

theorem hot_value (p:Program (ArithGate I K) n) (i:Fin n) (k:ℕ):
    objective p (hot i k)=cut k (p.run gate i).tail:=by
  simp [objective,hot,Option.elim',budget,powers,apply_ite]

end Paper7.HamiltonianLedger
#print axioms Paper7.HamiltonianLedger.pinned
#print axioms Paper7.HamiltonianLedger.hot_value

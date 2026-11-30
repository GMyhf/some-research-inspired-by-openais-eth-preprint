import Paper7.AlgebraSourcePrice
import Paper7.AlgebraPinPlacement

/-! Balancing whole physical symbol groups, and compiling arbitrary
products of those numerical group functions into the previously
proved copy-cut frontier. -/

namespace Paper7.SourceUnions
open Finset CopyCuts SourceSampling PinOwners
open scoped Classical BigOperators

variable {A P Q:Type} [Fintype A] [DecidableEq A] [Fintype P] [Fintype Q]

omit [Fintype A] in
private theorem fill (w:A→ℕ) (P:ℕ) (pos:0<P) (light:∀a,10*w a<P) (s:Finset A) (mass:P≤10*(∑a∈s,w a)) :
    ∃B⊆s,P≤10*(∑a∈B,w a) ∧ 10*(∑a∈B,w a)<2*P := by
  induction s using Finset.induction_on with
  | empty=>
    simp at mass;omega
  | @insert a s ha ih=>
    by_cases old:P≤10*(∑b∈s,w b)
    · obtain ⟨B,hB,x,y⟩:=ih old
      exact ⟨B,hB.trans (subset_insert _ _),x,y⟩
    · refine ⟨insert a s,Subset.rfl,mass,?_⟩
      rw [sum_insert ha];have h:=light a;omega

theorem union_of_counts (w:A→ℕ) (P:ℕ) (pos:0<P) (total:∑a,w a=P)
    (cap:∀a,10*w a≤9*P) :
    ∃B:Finset A,P≤10*(∑a∈B,w a) ∧ 10*(∑a∈B,w a)≤9*P := by
  classical
  by_cases large:∃a,P≤10*w a
  · obtain ⟨a,lo⟩:=large;exact ⟨{a},by simpa using lo,by simpa using cap a⟩
  · push_neg at large
    obtain ⟨B,_,lo,hi⟩:=fill w P pos large univ (by rw [total];omega)
    exact ⟨B,lo,by omega⟩

def size (f:P→A) (a:A) := Fintype.card {p:P // f p=a}

omit [Fintype A] in
theorem joint (f:P→A) (B:Finset A) :
    Fintype.card {p:P // f p∈B}=∑a∈B,size f a := by
  classical
  rw [Fintype.card_subtype]
  have h:=card_eq_sum_card_fiberwise (s:=univ.filter (fun p=>f p∈B)) (t:=B) (f:=f) (fun _ hp=>(mem_filter.mp hp).2)
  rw [h];apply sum_congr rfl;intro a ha
  rw [size,Fintype.card_subtype];congr 1;ext p
  simp only [mem_filter,mem_univ,true_and];exact ⟨And.right,fun hp=>⟨hp ▸ ha,hp⟩⟩

omit [Fintype Q] in
theorem all_groups {N K:ℕ} (A:Q→Type) [∀q,Fintype (A q)] [∀q,DecidableEq (A q)] [Nonempty (Port N K)]
    (f:(q:Q)→Port N K→A q) (cap:∀q a,10*size (f q) a≤9*Fintype.card (Port N K)) :
    ∃B:(q:Q)→Finset (A q),∀q,
      (Fintype.card (Edge N):ℚ)*K/10≤population (fun q e i=>decide (f q (e,i)∈B q)) q ∧
      population (fun q e i=>decide (f q (e,i)∈B q)) q≤9*Fintype.card (Edge N)*K/10 := by
  classical
  have tot(q:Q):(∑a,size (f q) a)=Fintype.card (Port N K):=by
    rw [←Fintype.card_congr (Equiv.sigmaFiberEquiv (f q)),Fintype.card_sigma];rfl
  choose B h using fun q=>union_of_counts (size (f q)) _ Fintype.card_pos (tot q) (cap q)
  refine ⟨B,fun q=>?_⟩
  have e:population (fun q e i=>decide (f q (e,i)∈B q)) q=∑a∈B q,(size (f q) a:ℚ):=by
    rw [←Nat.cast_sum,←joint,←MainAverage.sum_indicator_card]
    unfold population
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl;intro u _;apply sum_congr rfl;intro i _;by_cases h:f q (u,i)∈B q <;> simp [MainAverage.indicator,h]
  rw [e,←Nat.cast_sum]
  have val:Fintype.card (Port N K)=Fintype.card (Edge N)*K:=by simp [Port]
  have hq:=h q;rw [val] at hq
  have l:(Fintype.card (Edge N):ℚ)*K≤10*(∑a∈B q,size (f q) a:ℕ):=by exact_mod_cast hq.1
  have u:(10:ℚ)*(∑a∈B q,size (f q) a:ℕ)≤9*Fintype.card (Edge N)*K:=by exact_mod_cast (hq.2.trans_eq (by ring))
  constructor <;> linarith only [l,u]

theorem d_threshold {v m P:ℕ} (deg:64*v≤3*(2*m)) (density:2*m≤19*P) : 10*v≤9*P := by omega

theorem main_threshold {v m P r:ℕ} (many:22≤r) (deg:r*v≤2*m) (density:2*m≤19*P) : 10*v≤9*P := by
  have low:=Nat.mul_le_mul_right v many;omega

#print axioms union_of_counts
#print axioms joint
#print axioms all_groups
#print axioms d_threshold
#print axioms main_threshold
end Paper7.SourceUnions

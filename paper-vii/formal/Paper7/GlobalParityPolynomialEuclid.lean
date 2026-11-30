import Paper7.GlobalParityFrobeniusTest

/-! Binary polynomial Euclid with one actual leading-term cancellation
per transition. The degree-sum clock also includes zero operands. -/
noncomputable section
namespace Paper7.GlobalParityPolynomialEuclid
open Polynomial GlobalParityExactDegree
open scoped Classical
abbrev P:=Polynomial F
def size (p:P):ℕ:=if p=0 then 0 else p.natDegree+1
theorem monic {p:P} (h:p≠0):p.Monic:=by
  rcases GlobalParityCoordinates.bit p.leadingCoeff with z|o
  · exact False.elim (h (leadingCoeff_eq_zero.mp z))
  · exact o
def cancel (p q:P):P:=p-q*X^(p.natDegree-q.natDegree)
theorem decreases {p q:P} (hp:p≠0) (hq:q≠0) (le:q.natDegree≤p.natDegree):
    size (cancel p q)<size p:=by
  let i:=p.natDegree-q.natDegree
  have hd:p.degree=(q*X^i).degree:=by
    rw [degree_eq_natDegree hp,degree_eq_natDegree (mul_ne_zero hq (pow_ne_zero _ X_ne_zero)),natDegree_mul_X_pow _ hq]
    congr 1;dsimp [i];omega
  have hl:p.leadingCoeff=(q*X^i).leadingCoeff:=by rw [leadingCoeff_mul_X_pow,(monic hp).leadingCoeff,(monic hq).leadingCoeff]
  have h:(cancel p q).degree<p.degree:=degree_sub_lt hd hp hl
  rw [show size p=p.natDegree+1 by simp only [size,if_neg hp]]
  by_cases z:cancel p q=0
  · simp [size,z]
  · rw [size,if_neg z]
    rw [degree_eq_natDegree z,degree_eq_natDegree hp,Nat.cast_lt] at h
    omega
theorem preserves (p q:P):IsCoprime (cancel p q) q↔IsCoprime p q:=by
  constructor
  · rintro ⟨a,b,e⟩
    use a,b-a*X^(p.natDegree-q.natDegree)
    calc _=a*(cancel p q)+b*q:=by unfold cancel;ring
         _=1:=e
  · rintro ⟨a,b,e⟩
    use a,b+a*X^(p.natDegree-q.natDegree)
    calc _=a*p+b*q:=by unfold cancel;ring
         _=1:=e
def active (s:P×P):Prop:=s.1≠0 ∧ s.2≠0
def step (s:P×P):P×P:=
  if active s then if s.2.natDegree≤s.1.natDegree then (cancel s.1 s.2,s.2) else (s.1,cancel s.2 s.1) else s
def cost (s:P×P):ℕ:=size s.1+size s.2
def run (s:P×P):ℕ→P×P
  | 0=>s
  | j+1=>step (run s j)
theorem relations (s:P×P):(IsCoprime (step s).1 (step s).2↔IsCoprime s.1 s.2) ∧
    size (step s).1≤size s.1 ∧ size (step s).2≤size s.2 ∧ (active s→cost (step s)<cost s):=by
  classical
  by_cases live:active s
  · by_cases ord:s.2.natDegree≤s.1.natDegree
    · have h:=decreases live.1 live.2 ord
      simp only [step,if_pos live,if_pos ord,cost]
      exact ⟨preserves ..,h.le,le_rfl,fun _=>by omega⟩
    · have h:=decreases live.2 live.1 (by omega)
      simp only [step,if_pos live,if_neg ord,cost]
      exact ⟨isCoprime_comm.trans ((preserves ..).trans isCoprime_comm),le_rfl,h.le,fun _=>by omega⟩
  · simp [step,live]
theorem unchanged (s:P×P) (h:¬active s) (n:ℕ):run s n=s:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [run,ih,step,if_neg h]
theorem outcome (s:P×P) (r:ℕ):
    (IsCoprime (run s r).1 (run s r).2↔IsCoprime s.1 s.2) ∧
    size (run s r).1≤size s.1 ∧ size (run s r).2≤size s.2 ∧
    (active (run s r)→cost (run s r)+r≤cost s):=by
  induction r with
  | zero=>exact ⟨Iff.rfl,le_rfl,le_rfl,fun _=>by simp [run]⟩
  | succ r ih=>
    have h:=relations (run s r)
    refine ⟨h.1.trans ih.1,h.2.1.trans ih.2.1,h.2.2.1.trans ih.2.2.1,?_⟩
    intro live
    have prev:active (run s r):=by
      by_contra no
      have same:run s (r+1)=run s r:=by simp only [run,step,if_neg no]
      exact no (same ▸ live)
    have lower:=h.2.2.2 prev
    have bound:=ih.2.2.2 prev
    change cost (step (run s r))+(r+1)≤_
    omega
theorem decision (s:P×P) (r:ℕ) (enough:cost s≤r):
    (run s r).1=1 ∨ (run s r).2=1 ↔ IsCoprime s.1 s.2:=by
  let f:=run s r
  have ended:¬active f:=by
    intro a
    have bound:cost f+r≤cost s:=(outcome s r).2.2.2 a
    have positive:0<size f.1:=by rw [size,if_neg a.1];omega
    change size f.1+size f.2+r≤cost s at bound
    omega
  have eq_:IsCoprime f.1 f.2↔IsCoprime s.1 s.2:=(outcome s r).1
  apply Iff.trans _ eq_
  change f.1=1 ∨ f.2=1 ↔ _
  have unit_ (p:P):IsUnit p↔p=1:=by
    by_cases zero:p=0
    · simp [zero]
    · exact (monic zero).isUnit_iff
  by_cases a:f.1=0
  · simp [a,isCoprime_zero_left,unit_]
  · have b:f.2=0:=by by_contra hn;exact ended ⟨a,hn⟩
    simp [b,isCoprime_zero_right,unit_]
#print axioms decision
end Paper7.GlobalParityPolynomialEuclid
end

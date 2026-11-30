import Paper7.HamiltonianFlowChoices

/-! Elimination of one genuine register from a product of pending
requests, with exact degree truncation. The two outgoing demands add even
when both physical input references point at the same older register. -/
noncomputable section
namespace Paper7.HamiltonianFlow
open SharedCircuit HamiltonianResidual MvPolynomial
open scoped BigOperators Classical
variable {I K:Type} [Field K] {n:ℕ}

def tip (i:Option (Fin n)) (k:ℕ) (j:Fin n):ℕ:=if i=some j then k else 0

def Branch.advance (b:Branch I K n) (u:Fin n→ℕ) (j:Fin n):ℕ:=
  u j+tip b.left b.leftCount j+tip b.right b.rightCount j

def powers {R:Type*} [CommMonoid R] (v:Fin n→R) (u:Fin n→ℕ):R:=∏j,v j^(u j)

theorem tip_prod (v:Fin n→U I K) (i:Option (Fin n)) (k:ℕ):
    powers v (tip i k)=powRead v i k:=by
  cases i with
  | none=>simp [powers,tip,powRead,Option.elim]
  | some i=>simp [powers,tip,powRead,Option.elim,apply_ite]

theorem advance_powers (b:Branch I K n) (u:Fin n→ℕ) (v:Fin n→U I K):
    powers v (b.advance u)=powers v u*powRead v b.left b.leftCount*powRead v b.right b.rightCount:=by
  simp only [Branch.advance,powers,pow_add,Finset.prod_mul_distrib]
  rw [←tip_prod,←tip_prod];rfl

def budget (p:Program (ArithGate I K) n) (d:ℕ) (u:Fin n→ℕ):P I K:=
  cut d (powers (fun i=>(p.run gate i).tail) u)

theorem step (p:Program (ArithGate I K) n) (g:ArithGate I K n) (d:ℕ) (u:Fin (n+1)→ℕ):
    budget (p.push g) d u=∑s∈Finset.range (u 0+1),∑l∈Finset.range (s+1),
      let b:=choice g (fun i=>(p.run gate i).base) (u 0) s l
      if b.shift≤d then b.monomial*budget p (d-b.shift) (b.advance (fun j=>u j.succ)) else 0:=by
  let v:=fun i=>(p.run gate i).tail
  let t:=fun j:Fin n=>u j.succ
  let m:=powers v t
  have split:powers (fun i=>((p.push g).run gate i).tail) u=((gate g (p.run gate)).tail)^(u 0)*m:=by
    exact Fin.prod_univ_succ _
  unfold budget
  rw [split,finite_sum,Finset.sum_mul,cut_sums];apply Finset.sum_congr rfl;intro s _
  rw [Finset.sum_mul,cut_sums];apply Finset.sum_congr rfl;intro l _
  let b:=choice g (fun i=>(p.run gate i).base) (u 0) s l
  change cut d (b.term v*m)=if b.shift≤d then b.monomial*cut (d-b.shift) (powers v (b.advance t)) else 0
  have regroup:b.term v*m=Polynomial.C b.monomial*(Polynomial.X^b.shift*powers v (b.advance t)):=by
    rw [advance_powers];unfold Branch.term m;ring
  rw [regroup,cut_scalar,cut_shift];split <;>simp

theorem tip_sum (i:Option (Fin n)) (k:ℕ):(∑j,tip i k j)≤k:=by
  cases i <;> simp [tip]

omit [Field K] in
theorem advance_mass (b:Branch I K n) (u:Fin n→ℕ):
    (∑j,b.advance u j)≤(∑j,u j)+b.leftCount+b.rightCount:=by
  simp only [Branch.advance,Finset.sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add_left (tip_sum _ _) _) (tip_sum _ _)

theorem choice_mass (g:ArithGate I K n) (base:Fin n→K) (e s l:ℕ):
    let b:=choice g base e s l
    b.leftCount+b.rightCount≤e+b.shift:=by
  cases g <;> simp only [choice] <;> split <;> simp_all [zero_,unary,both]; omega

theorem conserved (p:Program (ArithGate I K) n) (g:ArithGate I K n) (d D:ℕ)
    (u:Fin (n+1)→ℕ) (within:(∑j,u j)+d≤D) (s l:ℕ):
    let b:=choice g (fun i=>(p.run gate i).base) (u 0) s l
    b.shift≤d→(∑j,b.advance (fun i=>u i.succ) j)+(d-b.shift)≤D:=by
  dsimp only
  intro h
  have next:=advance_mass (choice g (fun i=>(p.run gate i).base) (u 0) s l) (fun i=>u i.succ)
  have mass:=choice_mass g (fun i=>(p.run gate i).base) (u 0) s l
  simp only at mass;rw [Fin.sum_univ_succ] at within;omega

end Paper7.HamiltonianFlow
#print axioms Paper7.HamiltonianFlow.step
#print axioms Paper7.HamiltonianFlow.conserved

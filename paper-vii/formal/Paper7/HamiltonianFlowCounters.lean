import Paper7.HamiltonianFlowRecurrence
import Paper7.HamiltonianOpenFactors

/-! A bounded counter state has one remaining degree plus one pending
multiplicity for every actual register. For every valid transition the
ordinary natural-number update fits its finite alphabet without wrap. -/
noncomputable section
namespace Paper7.HamiltonianLedger
open HamiltonianFlow HamiltonianResidual HamiltonianNetwork TreeDescent MvPolynomial SharedCircuit
open scoped BigOperators Classical
variable {I K:Type} [Field K] {n D:ℕ}
abbrev Alphabet (D:ℕ):=Fin (D+1)
abbrev Boundary (n:ℕ):=Option (Fin n)
abbrev State (n D:ℕ):=Boundary n→Alphabet D
abbrev Site (n:ℕ):=Boundary (n+1)⊕(Fin 2⊕Boundary n)

def energy (x:State n D):ℕ:=(∑j,(x (some j)).val)+(x none).val
def objective (p:Program (ArithGate I K) n) (x:State n D):P I K:=
  budget p (x none).val (fun j=>(x (some j)).val)

def oldName (i:Boundary n):Boundary (n+1):=i.map Fin.succ

def update (b:Branch I K n) (i:Boundary n) (old:ℕ):ℕ:=match i with
  | none=>old-b.shift
  | some j=>old+tip b.left b.leftCount j+tip b.right b.rightCount j

def next (b:Branch I K n) (x:State (n+1) D):State n D:=
  fun i=>Fin.ofNat (D+1) (update b i (x (oldName i)).val)

def make (g:ArithGate I K n) (base:Fin n→K) (x:State (n+1) D) (s l:Alphabet D):Branch I K n:=
  choice g base (x (some 0)).val s.val l.val

def legal (x:State (n+1) D) (s l:Alphabet D) (b:Branch I K n):Prop:=
  s.val≤(x (some 0)).val ∧ l.val≤s.val ∧ b.shift≤(x none).val

theorem fits (p:Program (ArithGate I K) n) (g:ArithGate I K n) (x:State (n+1) D) (s l:Alphabet D)
    (within:energy x≤D) (b:=make g (fun i=>(p.run gate i).base) x s l) (correct:b=make g (fun i=>(p.run gate i).base) x s l:=by rfl)
    (ok:legal x s l b):
    (∀i,(next b x i).val=update b i (x (oldName i)).val) ∧ energy (next b x)≤D:=by
  subst b
  let b:=make g (fun i=>(p.run gate i).base) x s l
  let t:=fun j:Fin n=>(x (some j.succ)).val
  have keep:(∑i,b.advance t i)+((x none).val-b.shift)≤D:=
    conserved p g (x none).val D (fun i=>(x (some i)).val) within s.val l.val ok.2.2
  have bounds (i:Boundary n):update b i (x (oldName i)).val≤D:=by
    cases i with
    | none=>change (x none).val-b.shift≤D;omega
    | some j=>
      change b.advance t j≤D
      have single:=Finset.single_le_sum (f:=b.advance t) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
      omega
  have exact_ (i:Boundary n):(next b x i).val=update b i (x (oldName i)).val:=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (bounds i))
  refine ⟨exact_,?_⟩
  change (∑i,(next b x (some i)).val)+(next b x none).val≤D
  rw [exact_ none];simp_rw [exact_ (some _)];exact keep

theorem bounded_sum {R:Type*} [AddCommMonoid R] (e D:ℕ) (h:e≤D) (f:ℕ→R):
    (∑j:Alphabet D,if j.val≤e then f j.val else 0)=∑j∈Finset.range (e+1),f j:=by
  rw [Fin.sum_univ_eq_sum_range (fun j=>if j≤e then f j else 0)]
  symm;apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
  · intro i hi;have out:=(Finset.mem_sdiff.mp hi).2;simp only [Finset.mem_range,not_lt] at out
    rw [if_neg (by omega)]
  · intro i hi;rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

theorem basic_power {R:Type*} [CommMonoid R] (v:R) (e D:ℕ) (h:e≤D):
    (∏j:Fin D,if j.val<e then v else 1)=v^e:=by
  rw [Fin.prod_univ_eq_prod_range (fun j=>if j<e then v else 1)]
  trans ∏_j∈Finset.range e,v
  · symm;apply Finset.prod_subset_one_on_sdiff (Finset.range_mono h)
    · intro i hi;have out:=(Finset.mem_sdiff.mp hi).2;rw [if_neg (by simpa only [Finset.mem_range] using out)]
    · intro i hi;rw [if_pos (Finset.mem_range.mp hi)]
  · simp

theorem exponent_le (g:ArithGate I K n) (base:Fin n→K) (e s l:ℕ):(choice g base e s l).exponent≤e:=by
  cases g <;> simp only [choice] <;>split <;>simp [zero_,unary,both]

end Paper7.HamiltonianLedger
#print axioms Paper7.HamiltonianLedger.fits

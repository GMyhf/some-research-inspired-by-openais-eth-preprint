import Paper7.GlobalTaylorCoefficients
import Paper7.NativeRationalUnknownHeight

/-! The GB4c common denominator and dyadic majorant are computed from the
same exact zero-run observations. Repeated references leave the lcm intact.
There are at most three observations per arithmetic instruction. -/
noncomputable section
namespace Paper7.GlobalTaylor
open SharedCircuit
variable {I:Type}

def observed {n:ℕ} (v:Fin n→ℚ) (g:Gate I n):List ℚ:=
  match g with
  | .add a b|.sub a b|.mul a b=>[a.value 0 v,b.value 0 v,value 0 v g]
  | .inv a=>[a.value 0 v,(a.value 0 v)⁻¹]

def traceData:{n:ℕ}→Program (Gate I) n→List ℚ
  | _,.empty=>[]
  | _,.push p g=>observed (run 0 p) g++traceData p

def lcmList:List ℚ→ℕ
  | []=>1
  | x::xs=>Nat.lcm x.den (lcmList xs)

theorem lcm_pos (xs:List ℚ):0<lcmList xs:=by induction xs with| nil=>decide | cons x xs ih=>exact Nat.lcm_pos x.den_pos ih
theorem divides_lcm {x:ℚ} {xs:List ℚ} (h:x∈xs):x.den∣lcmList xs:=by
  induction xs with
  | nil=>simp at h
  | cons a xs ih=>rcases List.mem_cons.mp h with rfl|h
                  · exact Nat.dvd_lcm_left ..
                  · exact (ih h).trans (Nat.dvd_lcm_right ..)

theorem lcm_size (xs:List ℚ) (B:ℕ) (h:∀x∈xs,x.den≤2^B):lcmList xs≤2^(xs.length*B):=by
  induction xs with
  | nil=>simp [lcmList]
  | cons a xs ih=>
    have upper:=Nat.mul_le_mul (h a (by simp)) (ih (fun x hx=>h x (by simp [hx])))
    change a.den.lcm (lcmList xs)≤_;rw [List.length_cons,Nat.add_one_mul,pow_add,mul_comm]
    exact (Nat.le_of_dvd (Nat.mul_pos a.den_pos (lcm_pos xs)) (Nat.lcm_dvd_mul ..)).trans upper

theorem observed_count {n:ℕ} (p:Program (Gate I) n):(traceData p).length≤3*n:=by
  induction p with
  | empty=>simp [traceData]
  | push p g ih=>change (observed _ g++traceData p).length≤_;rw [List.length_append];cases g <;>simp [observed] <;>omega

def K (B:ℕ):ℕ:=2^(2*B+3)

theorem local_height {n:ℕ} (v:Fin n→ℚ) (g:Gate I n) (d B:ℕ)
    (clear:∀x∈observed v g,x.den∣d) (mass_:∀x∈observed v g,|x|≤(2:ℚ)^B):
    D v g∣d^2 ∧ L v g≤(K B:ℚ):=by
  have H:1≤(2:ℚ)^B:=one_le_pow₀ (by decide)
  have scale:(K B:ℚ)=8*((2:ℚ)^B)^2:=by
    have a:K B=8*(2^B)^2:=by unfold K;rw [Nat.mul_comm 2 B,pow_add,pow_mul];ring
    exact_mod_cast a
  rw [scale];cases g with
  | add a b|sub a b=>refine ⟨one_dvd _,?_⟩;change 2≤_;nlinarith [sq_nonneg ((2:ℚ)^B-1)]
  | mul a b=>
    have l:=clear (a.value 0 v) (by simp [observed]);have r:=clear (b.value 0 v) (by simp [observed])
    have la:=mass_ (a.value 0 v) (by simp [observed]);have rb:=mass_ (b.value 0 v) (by simp [observed])
    exact ⟨by rw [pow_two];exact Nat.mul_dvd_mul l r,by change 2+_+_≤_;nlinarith [sq_nonneg ((2:ℚ)^B-1)]⟩
  | inv a=>
    let r:=(a.value 0 v)⁻¹
    have h:=clear r (by simp [observed,r]);have sh:=mass_ r (by simp [observed,r])
    refine ⟨pow_dvd_pow_of_dvd h 2,?_⟩
    change 2*(1+|r|)^2≤_
    have sq: (1+|r|)^2≤(2*(2:ℚ)^B)^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith only [sq]

theorem uniform_prefix {n:ℕ} (p:Program (Gate I) n) (d B:ℕ)
    (clear:∀x∈traceData p,x.den∣d) (mag:∀x∈traceData p,|x|≤(2:ℚ)^B):
    Q p∣d^(2*n) ∧ prodL p≤(K B:ℚ)^n:=by
  induction p with
  | empty=>simp [Q,prodL]
  | push p g ih=>
    have old:=ih (fun x hx=>clear x (List.mem_append_right _ hx)) (fun x hx=>mag x (List.mem_append_right _ hx))
    have new_:=local_height (run 0 p) g d B (fun x hx=>clear x (List.mem_append_left _ hx)) (fun x hx=>mag x (List.mem_append_left _ hx))
    refine ⟨?_,?_⟩
    · rw [Nat.mul_add_one,pow_add];exact Nat.mul_dvd_mul old.1 new_.1
    · rw [pow_succ];exact mul_le_mul old.2 new_.2 (by have e:=(step_pos (run 0 p) g).2;linarith) (by positivity)

theorem uniform_coeff {n:ℕ} (p:Program (Gate I) n) (B:ℕ) (width:∀x∈traceData p,x.num.natAbs≤2^B ∧ x.den≤2^B)
    (cap:ℕ) [DecidableEq I] (i:Fin n) (α:I→₀ℕ) (pos:0<α.degree):
    let d:=lcmList (traceData p)
    let c:=MvPolynomial.coeff α (polynomial (jet cap p i))
    d≤2^(3*n*B) ∧ c.den∣d^((2*n)*α.degree) ∧ |c|≤(K B:ℚ)^((n+2)*α.degree):=by
  let d:=lcmList (traceData p)
  have mag (x:ℚ) (hx:x∈traceData p):|x|≤(2:ℚ)^B:= (NativeRational.absolute_le_numerator x).trans (by exact_mod_cast (width x hx).1)
  have u:=uniform_prefix p d B (fun _ h=>divides_lcm h) mag
  have cert:=coefficients cap p i α pos
  have small: d≤2^(3*n*B):=(lcm_size (traceData p) B (fun x h=>(width x h).2)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B (observed_count p)))
  have big: (2:ℚ)≤(K B:ℚ):=by exact_mod_cast (show 2≤2^(2*B+3) from Nat.le_of_lt_succ (by have h:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤2*B+3 by omega);omega))
  refine ⟨small,cert.1.trans ?_,cert.2.trans ?_⟩
  · rw [pow_mul];exact pow_dvd_pow_of_dvd u.1 _
  · rw [pow_mul];apply pow_le_pow_left₀ (by unfold R;have h:=(products p).2;linarith)
    rw [R,pow_add (K B:ℚ) _ 2];have hh:2≤(K B:ℚ)^2:=by nlinarith [sq_nonneg ((K B:ℚ)-1)]
    rw [mul_comm 2];exact mul_le_mul u.2 hh (by decide) (by positivity)

end Paper7.GlobalTaylor
#print axioms Paper7.GlobalTaylor.uniform_coeff

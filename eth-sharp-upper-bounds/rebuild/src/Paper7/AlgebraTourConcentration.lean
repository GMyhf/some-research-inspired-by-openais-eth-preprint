import Paper7.AlgebraTourSampling
import Paper7.AlgebraSwitchRing

/-! On the uniform cyclic order, counts across every actual balanced
permission cut are central with probability 1-O(1/N). Both the
nonadjacent and the three exceptional adjacent positions are handled
on the actual relabeling sample space. -/

namespace Paper7.TourSampling
open Finset MainAverage Function
open scoped Classical BigOperators

variable {V:Type} [Fintype V] [DecidableEq V]
variable (ρ:Equiv.Perm V) (fixed:∀v,ρ v≠v)

def arcAt (i:V) : Arrow V where
  toFun b:=if b then ρ i else i
  inj' :=by intro a b;cases a <;> cases b <;> simp [fixed,(fixed i).symm]

def near (i:V) : Finset V := insert i (insert (ρ i) {ρ.symm i})

omit [Fintype V] in
theorem three (i:V) : (near ρ i).card≤3 :=
  (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) 1)

def fourAt (i j:V) (h:j∉near ρ i) : Four V where
  toFun:=Sum.elim (arcAt ρ fixed i) (arcAt ρ fixed j)
  inj' :=by
    have no:j≠i ∧ j≠ρ i ∧ j≠ρ.symm i:=by simpa [near] using h
    have no':ρ j≠i:=fun e=>no.2.2 ((ρ.apply_eq_iff_eq_symm_apply).mp e)
    intro a b eq
    cases a with
    | inl a=>
      cases b with
      | inl b=>exact congrArg Sum.inl ((arcAt ρ fixed i).injective eq)
      | inr b=>cases a <;> cases b <;> simp [arcAt] at eq <;> grind
    | inr a=>
      cases b with
      | inr b=>exact congrArg Sum.inr ((arcAt ρ fixed j).injective eq)
      | inl b=>cases a <;> cases b <;> simp [arcAt] at eq <;> grind

def read (f:Arrow V→ℚ) (σ:Equiv.Perm V) (i:V) := f (project (arcAt ρ fixed i) σ)
def red (f:Arrow V→ℚ) (σ:Equiv.Perm V) := ∑i,read ρ fixed f σ i

theorem read_mean (f:Arrow V→ℚ) (i:V) : mean (fun σ=>read ρ fixed f σ i)=mean f :=
  uniform (arcAt ρ fixed i) f

theorem red_mean (f:Arrow V→ℚ) : mean (red ρ fixed f)=Fintype.card V*mean f := by
  unfold red;rw [mean_sum];simp only [read_mean,sum_const,card_univ,nsmul_eq_mul]

private theorem prod_center (f:Arrow V→ℚ) (i j:V) :
    mean (fun σ=>(read ρ fixed f σ i-mean f)*(read ρ fixed f σ j-mean f))=
      mean (fun σ=>read ρ fixed f σ i*read ρ fixed f σ j)-(mean f)^2 := by
  let p:=mean f
  have eq (σ:Equiv.Perm V):
      (read ρ fixed f σ i-p)*(read ρ fixed f σ j-p)=
      (read ρ fixed f σ i*read ρ fixed f σ j-p*read ρ fixed f σ i)-p*read ρ fixed f σ j+p^2:=by ring
  have sc (i:V):mean (fun σ=>p*read ρ fixed f σ i)=p*p:=by
    rw [show mean (fun σ=>p*read ρ fixed f σ i)=p*mean (fun σ=>read ρ fixed f σ i) by unfold mean;rw [←mul_sum];ring,read_mean]
  change mean (fun σ=>(read ρ fixed f σ i-p)*(read ρ fixed f σ j-p))=_
  simp only [eq,mean_add,mean_sub,mean_const,sc];dsimp [p];ring

theorem spread (f:Arrow V→ℚ) :
    mean (fun σ=>(red ρ fixed f σ-Fintype.card V*mean f)^2)=
    ∑i:V,∑j:V,(mean (fun σ=>read ρ fixed f σ i*read ρ fixed f σ j)-(mean f)^2) := by
  have e (σ:Equiv.Perm V) : red ρ fixed f σ-Fintype.card V*mean f=∑i,(read ρ fixed f σ i-mean f) := by
    simp [red,sum_sub_distrib]
  simp_rw [e,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [mean_sum];apply sum_congr rfl;intro i _
  rw [mean_sum];apply sum_congr rfl;intro j _
  simpa only [pow_two] using prod_center ρ fixed f i j

variable {N:ℕ} (r:Equiv.Perm (Fin N)) (move:∀i,r i≠i)
  (f:Arrow (Fin N)→ℚ) (lo:∀e,0≤f e) (hi:∀e,f e≤1)

include lo hi in
theorem location_pair (large:8≤N) (i j:Fin N) :
    mean (fun σ=>read r move f σ i*read r move f σ j)-(mean f)^2≤
        indicator (j∈near r i)+16/N := by
  by_cases e:j∈near r i
  · have both (σ:Equiv.Perm (Fin N)):read r move f σ i*read r move f σ j≤1 :=
      (mul_le_mul (hi _) (hi _) (lo _) zero_le_one).trans_eq (one_mul _)
    have b:=(mean_mono both).trans_eq (mean_const 1)
    simp [indicator,e]
    linarith only [b,sq_nonneg (mean f),show (0:ℚ)≤16/N by positivity]
  · have same:mean (fun σ=>read r move f σ i*read r move f σ j)=
        mean (fun p:Four (Fin N)=>f (separate p).1*f (separate p).2) :=
      uniform (fourAt r move i j e) (fun p:Four (Fin N)=> f (separate p).1*f (separate p).2)
    rw [same];simp only [indicator,if_neg e,zero_add]
    linarith only [pair_upper large f lo hi]

include lo hi in
theorem variance_bound (large:8≤N) :
    mean (fun σ=>(red r move f σ-N*mean f)^2)≤19*N := by
  have sp:=spread r move f
  rw [Fintype.card_fin] at sp;rw [sp]
  have pos:(N:ℚ)≠0:=by exact_mod_cast (show N≠0 by omega)
  have row (i:Fin N) : (∑j,(indicator (j∈near r i)+16/N))≤19 := by
    have sz:(∑j:Fin N,indicator (j∈near r i))=(near r i).card:=by
      unfold indicator;rw [←sum_filter];simp
    rw [sum_add_distrib,sz]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have q:(↑(near r i).card:ℚ)≤3:=by exact_mod_cast three r i
    rw [show (N:ℚ)*(16/N)=16 by field_simp];linarith only [q]

  calc
    _≤∑i:Fin N,(∑j,(indicator (j∈near r i)+16/N)) :=
      sum_le_sum (fun i _=>sum_le_sum fun j _=>location_pair r move f lo hi large i j)
    _≤∑_i:Fin N,(19:ℚ) := sum_le_sum (fun i _=>row i)
    _=_ := by simp [mul_comm]

#print axioms red_mean
#print axioms spread
#print axioms variance_bound
end Paper7.TourSampling

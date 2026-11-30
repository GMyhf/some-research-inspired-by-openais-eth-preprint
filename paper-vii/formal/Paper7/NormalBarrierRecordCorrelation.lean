import Paper7.NormalBarrierRecordLaw
import Paper7.NormalBarrierMinimax

/-! Biased Harris correlation for increasing events on finite bit
cubes. The proof conditions on one bit and retains its true weight.
It gives a lower bound for the conditioning probability of accepting
a whole independent-set complement, independent of any candidate. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
def Increasing {I:Type*} (P:(I→Bool)→Prop) := ∀x y,(∀i,x i≤y i)→P x→P y

theorem cons_mu {n:ℕ} (p:ℝ) (v:Bool) (x:Fin n→Bool) : mu p (Fin.cons v x)=coin p v*mu p x := by
  simp [mu,Fin.prod_univ_succ]

theorem split_mass {n:ℕ} (p:ℝ) (P:(Fin (n+1)→Bool)→Prop) :
    mass (mu p) P=p*mass (mu p) (fun x => P (Fin.cons false x))+(1-p)*mass (mu p) (fun x => P (Fin.cons true x)) := by
  unfold mass
  rw [Paper7.NormalBarrier.Minimax.word_sum n,Fintype.sum_bool]
  simp only [cons_mu,coin,Bool.false_eq_true,if_false,if_true,mul_assoc,←Finset.mul_sum]
  ring

theorem increasing_cons {n:ℕ} (P:(Fin (n+1)→Bool)→Prop) (h:Increasing P) (b:Bool) :
    Increasing (fun x => P (Fin.cons b x)) := by
  intro x y xy
  apply h
  intro i; refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using xy j

theorem increasing_head {n:ℕ} (P:(Fin (n+1)→Bool)→Prop) (h:Increasing P) (x:Fin n→Bool) :
    P (Fin.cons false x)→P (Fin.cons true x) := by
  apply h
  intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem harris_fin (n:ℕ) {p:ℝ} (hp:0≤p) (hp':p≤1) (P Q:(Fin n→Bool)→Prop) (u:Increasing P) (v:Increasing Q) :
    mass (mu p) P*mass (mu p) Q≤mass (mu p) (fun x => P x∧Q x) := by
  induction n with
  | zero =>
    simp only [mass,Fintype.sum_unique,mu,Fintype.prod_empty,one_mul,ind_and,le_refl]
  | succ n ih =>
    let A (b:Bool) := mass (mu p) (fun x => P (Fin.cons b x))
    let B (b:Bool) := mass (mu p) (fun x => Q (Fin.cons b x))
    let C (b:Bool) := mass (mu p) (fun x => P (Fin.cons b x)∧Q (Fin.cons b x))
    have a : A false≤A true := mass_mono (mu_nonneg hp hp') (increasing_head P u)
    have b : B false≤B true := mass_mono (mu_nonneg hp hp') (increasing_head Q v)
    have assc (b:Bool) : A b*B b≤C b := ih _ _ (increasing_cons P u b) (increasing_cons Q v b)
    rw [split_mass p P,split_mass p Q,split_mass p (fun x => P x∧Q x)]
    change (p*A false+(1-p)*A true)*(p*B false+(1-p)*B true)≤p*C false+(1-p)*C true
    calc
      _ ≤ p*(A false*B false)+(1-p)*(A true*B true) := by
        nlinarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b))]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (assc false) hp) (mul_le_mul_of_nonneg_left (assc true) (sub_nonneg.mpr hp'))

theorem rename_mass {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e:I≃J) (p:ℝ) (P:(I→Bool)→Prop) :
    mass (mu p) P=mass (mu p) (fun x:J→Bool => P (fun i => x (e i))) := by
  let changeOf := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  rw [mass,mass,←Equiv.sum_comp changeOf]
  apply Finset.sum_congr rfl; intro z _
  have h : mu p (changeOf z)=mu p z := Equiv.prod_comp e (fun j => coin p (z j))
  rw [h]; rfl

theorem harris {I:Type*} [Fintype I] [DecidableEq I] {p:ℝ} (hp:0≤p) (hp':p≤1)
    (P Q:(I→Bool)→Prop) (u:Increasing P) (v:Increasing Q) :
    mass (mu p) P*mass (mu p) Q≤mass (mu p) (fun x => P x∧Q x) := by
  let e := Fintype.equivFin I
  rw [rename_mass e p P,rename_mass e p Q,rename_mass e p (fun x => P x∧Q x)]
  exact harris_fin _ hp hp' _ _ (fun x y h => u _ _ (fun i => h (e i))) (fun x y h => v _ _ (fun i => h (e i)))

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.harris

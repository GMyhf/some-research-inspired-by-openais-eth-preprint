import Paper7.FourCloneMomentFixing
import Paper7.FourCloneMomentLocalLaw

/-! Starting from an empty public seed computes the exact mean of
the implemented integer potential, up to its common positive scale.
This identifies the deterministic output with the abstract covariance
estimate on the original independent tape. -/
noncomputable section
namespace Paper7.FourCloneMoment.Conditional
open MainAverage LocalLaw
open scoped Classical BigOperators
variable {n q h:ℕ}
def valueAt (t:Term n q h) (x:Fin n→Fin q):ℤ:=t.value (fun i=>x i.val)
def whole (T:List (Term n q h)) (x:Fin n→Fin q):ℤ:=(T.map (fun t=>valueAt t x)).sum
theorem initial_term (p:0<q) (t:Term n q h):
    (term (fun _=>none) t:ℚ)=(q:ℚ)^h*mean (fun x:Fin n→Fin q=>(valueAt t x:ℚ)):=by
  letI:NeZero q:=⟨Nat.ne_of_gt p⟩
  let e:=divide (A:=Fin q) t.used
  have cell (s:t.used→Fin q) (v:{i:Fin n//i∉t.used}→Fin q):valueAt t (e (s,v))=t.value s:=by
    apply congrArg t.value;funext i;simp [e,divide,glue,i.property]
  rw [←reindex e (fun x:Fin n→Fin q=>(valueAt t x:ℚ)),Dice.product_mean (fun s v=>(valueAt t (e (s,v)):ℚ))]
  simp_rw [cell,mean_const]
  have power:(q:ℚ)^(h-t.used.card)*(q:ℚ)^t.used.card=(q:ℚ)^h:=by rw [←pow_add,Nat.sub_add_cancel t.bound]
  have qpos:(0:ℚ)<q:=by exact_mod_cast p
  have term_:term (fun _=>none) t=(q:ℤ)^(h-t.used.card)*∑v,t.value v:=rfl
  rw [term_,←power,mean];push_cast
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
  field_simp
theorem initial (p:0<q) (T:List (Term n q h)):
    (score T (fun _=>none):ℚ)=(q:ℚ)^h*mean (fun x:Fin n→Fin q=>(whole T x:ℚ)):=by
  letI:NeZero q:=⟨Nat.ne_of_gt p⟩
  induction T with
  | nil=>simp [score,whole,mean]
  | cons t ts ih=>
    have plus(x:Fin n→Fin q):(whole (t::ts) x:ℚ)=(valueAt t x:ℚ)+(whole ts x:ℚ):=by simp [whole]
    change ((term (fun _=>none) t+score ts (fun _=>none):ℤ):ℚ)=_
    simp only [Int.cast_add,plus,mean_add,mul_add,initial_term p,ih]
theorem output_mean (p:0<q) (T:List (Term n q h)):
    (whole T (output T p):ℚ)≤mean (fun x:Fin n→Fin q=>(whole T x:ℚ)):=by
  letI:NeZero q:=⟨Nat.ne_of_gt p⟩
  have paid:((q:ℤ)^h*whole T (output T p):ℤ)≤score T (fun _=>none):=derandomize T p
  have scaled:(q:ℚ)^h*(whole T (output T p):ℚ)≤(score T (fun _=>none):ℚ):=by exact_mod_cast paid
  rw [initial p] at scaled
  exact (mul_le_mul_iff_right₀ (pow_pos (by exact_mod_cast p:(0:ℚ)<q) h)).mp scaled
end Paper7.FourCloneMoment.Conditional
#print axioms Paper7.FourCloneMoment.Conditional.output_mean

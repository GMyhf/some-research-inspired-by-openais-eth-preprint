import Paper7.AlgebraPermissionAtomicIntegral
import Paper7.FinitePrecisionWord

/-! The unique full-cube coefficients are computed by proper-subset
Möbius recursion, over the integer or any actual dyadic residue ring. -/
namespace Paper7.AtomicMobius
open Finset AtomicSpan AtomicIntegral FinitePrecision
variable {B:Type*} [DecidableEq B] {R:Type*} [CommRing R]
def below (s:Finset B):Finset (Finset B):=s.powerset.erase s

theorem decrease (s:Finset B) (t:↥(below s)):t.val.card<s.card:=by
  have h:=Finset.mem_erase.mp t.property
  exact card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp h.2) h.1)

def eval (a:Finset B→R) (x:Finset B):R:=∑s∈x.powerset,a s
noncomputable def coeff (f:Finset B→R) (s:Finset B):R:=
  f s-∑t∈(below s).attach,coeff f t.val
termination_by s.card
decreasing_by exact decrease s _

theorem step (f:Finset B→R) (s:Finset B):
    coeff f s=f s-∑t∈below s,coeff f t:=by rw [coeff,Finset.sum_attach]

theorem split (a:Finset B→R) (s:Finset B):eval a s=(∑t∈below s,a t)+a s:=
  (sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.Subset.rfl))).symm

theorem reconstruction (f:Finset B→R):eval (coeff f)=f:=by
  funext x
  rw [split,step (s:=x)];abel

theorem unique (a:Finset B→R):coeff (eval a)=a:=by
  funext s
  induction s using Finset.strongInductionOn
  rename_i s ih
  rw [step,split]
  have e:(∑t∈below s,coeff (eval a) t)=∑t∈below s,a t:=by
    apply sum_congr rfl
    intro t ht
    have props:=Finset.mem_erase.mp ht
    exact ih _ (ssubset_of_subset_of_ne (mem_powerset.mp props.2) props.1)
  rw [e];abel

theorem plus (f g:Finset B→R):
    coeff (fun x=>f x+g x)=fun s=>coeff f s+coeff g s:=by
  have eq_:eval (fun s=>coeff f s+coeff g s)=fun x=>f x+g x:=by
    funext x;simpa only [eval,Finset.sum_add_distrib] using congrArg₂ (·+·) (congrFun (reconstruction f) x) (congrFun (reconstruction g) x)
  rw [←eq_,unique]

theorem minus (f g:Finset B→R):
    coeff (fun x=>f x-g x)=fun s=>coeff f s-coeff g s:=by
  have eq_:eval (fun s=>coeff f s-coeff g s)=fun x=>f x-g x:=by
    funext x;simpa only [eval,Finset.sum_sub_distrib] using congrArg₂ (·-·) (congrFun (reconstruction f) x) (congrFun (reconstruction g) x)
  rw [←eq_,unique]

theorem single (s:Finset B) (z:R):
    coeff (fun x=>if s⊆x then z else 0)=fun t=>if t=s then z else 0:=by
  have eq_:eval (fun t=>if t=s then z else 0)=fun x=>if s⊆x then z else 0:=by
    funext x;simp [eval]
  rw [←eq_,unique]

theorem integer (v:B→ℕ) {f:Finset B→ℤ} (hf:Generated v f) (s:Finset B):
    (2:ℤ)^(Nat.clog 2 (mass v s))∣coeff f s:=by
  induction hf with
  | zero=>
    have z:coeff (fun _:Finset B=>(0:ℤ)) s=0:=by simpa using congrFun (single s (0:ℤ)) s
    rw [z];exact dvd_zero _
  | term t h room=>
    have e:(fun x=>(2:ℤ)^h*bit (flag t x))=fun x=>if t⊆x then 2^h else 0:=by
      funext x;by_cases ht:t⊆x <;> simp [bit,flag,ht]
    rw [e,single]
    by_cases same:s=t
    · subst s;simpa using (pow_dvd_pow (2:ℤ) ((Nat.clog_le_iff_le_pow (by decide:1<2)).mpr room))
    · simp [same]
  | add _ _ ih ig=>rw [plus];exact dvd_add ih ig
  | sub _ _ ih ig=>rw [minus];exact dvd_sub ih ig

theorem cast (f:Finset B→ℤ):coeff (fun x=>(f x:R))=fun s=>((coeff f s:ℤ):R):=by
  have eq_:eval (fun s=>((coeff f s:ℤ):R))=fun x=>(f x:R):=by
    funext x;simpa only [eval,Int.cast_sum] using congrArg (fun n:ℤ=>(n:R)) (congrFun (reconstruction f) x)
  rw [←eq_,unique]

#print axioms reconstruction
#print axioms unique
#print axioms integer
end Paper7.AtomicMobius

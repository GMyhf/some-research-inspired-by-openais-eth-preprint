import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A finite Taylor truncation is represented before collecting like terms.
A trace can therefore account for the absolute mass of every contributing
word and for its actual rational denominator, including cancellation. -/
namespace Paper7.GlobalTaylor

abbrev Atom (I:Type):=List I×ℚ
abbrev Terms (I:Type):=List (Atom I)
variable {I:Type}

def join (a b:Atom I):Atom I:=(a.1++b.1,a.2*b.2)
def scale (c:ℚ) (u:Terms I):Terms I:=u.map (fun a=>(a.1,c*a.2))
def times (u v:Terms I):Terms I:=u.flatMap (fun a=>v.map (join a))
def trim (d:ℕ) (u:Terms I):Terms I:=u.filter (fun a=>decide (a.1.length≤d))
def unit:Terms I:=[([],1)]
def pw (u:Terms I):ℕ→Terms I | 0=>unit | i+1=>times u (pw u i)

def total {α R:Type} [AddMonoid R] (ls:List α) (f:α→R):R:=(ls.map f).sum

theorem total_append {α R:Type} [AddMonoid R] (xs ys:List α) (f:α→R):total (xs++ys) f=total xs f+total ys f:=by simp [total]
theorem total_map {α β R:Type} [AddMonoid R] (xs:List α) (g:α→β) (f:β→R):total (xs.map g) f=total xs (f∘g):=by simp [total,List.map_map]
theorem total_flat {α β R:Type} [AddMonoid R] (xs:List α) (g:α→List β) (f:β→R):
    total (xs.flatMap g) f=total xs (fun x=>total (g x) f):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>rw [List.flatMap_cons,total_append,ih];rfl

theorem total_left {α R:Type} [Semiring R] (xs:List α) (c:R) (f:α→R):total xs (fun a=>c*f a)=c*total xs f:=by
  induction xs with
  | nil=>simp [total]
  | cons a xs ih=>change _+total xs _=c*(_+total xs _);rw [ih,mul_add]
theorem total_right {α R:Type} [Semiring R] (xs:List α) (c:R) (f:α→R):total xs (fun a=>f a*c)=total xs f*c:=by
  induction xs with
  | nil=>simp [total]
  | cons a xs ih=>change _+total xs _=(_+total xs _)*c;rw [ih,add_mul]

theorem total_times {R:Type} [Semiring R] (u v:Terms I) (f:Atom I→R) (mult:∀a b,f (join a b)=f a*f b):
    total (times u v) f=total u f*total v f:=by
  rw [times,total_flat]
  have inner (a:Atom I):total (v.map (join a)) f=f a*total v f:=by
    rw [total_map];change total v (fun b=>f (join a b))=_;simp_rw [mult];rw [total_left]
  simp_rw [inner];rw [total_right]

theorem total_nonneg {α:Type} (xs:List α) (f:α→ℚ) (h:∀a∈xs,0≤f a):0≤total xs f:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>exact add_nonneg (h _ (by simp)) (ih (fun y hy=>h y (by simp [hy])))

theorem total_filter_le {α:Type} (xs:List α) (keep:α→Bool) (f:α→ℚ) (h:∀a,0≤f a):
    total (xs.filter keep) f≤total xs f:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    cases e:keep a <;>simp only [List.filter_cons,e,if_false,if_true,Bool.false_eq_true]
    · exact ih.trans (le_add_of_nonneg_left (h a))
    · exact add_le_add_left ih _

def weight (ρ:ℚ) (a:Atom I):ℚ:=|a.2| * ρ^a.1.length
def mass (ρ:ℚ) (u:Terms I):ℚ:=total u (weight ρ)

theorem mass_nonneg {ρ:ℚ} (hρ:0≤ρ) (u:Terms I):0≤mass ρ u:=
  total_nonneg _ _ (fun a _=>mul_nonneg (abs_nonneg a.2) (pow_nonneg hρ a.1.length))
theorem mass_add (ρ:ℚ) (u v:Terms I):mass ρ (u++v)=mass ρ u+mass ρ v:=total_append ..
theorem mass_scale (ρ c:ℚ) (u:Terms I):mass ρ (scale c u)=|c| * mass ρ u:=by
  change total (u.map _) (weight ρ)=_;rw [total_map]
  change total u (fun a=>|c*a.2| * ρ^a.1.length)=_
  simp_rw [abs_mul,mul_assoc];exact total_left ..
theorem mass_times (ρ:ℚ) (u v:Terms I):mass ρ (times u v)=mass ρ u*mass ρ v:=by
  apply total_times;intro a b;simp only [weight,join,abs_mul,List.length_append,pow_add];ring

theorem mass_pw (ρ:ℚ) (u:Terms I) (i:ℕ):mass ρ (pw u i)=(mass ρ u)^i:=by
  induction i with
  | zero=>simp [pw,unit,mass,total,weight]
  | succ i ih=>rw [pw,mass_times,ih,pow_succ']
theorem mass_trim {ρ:ℚ} (hρ:0≤ρ) (d:ℕ) (u:Terms I):mass ρ (trim d u)≤mass ρ u:=
  total_filter_le _ _ _ (fun a=>mul_nonneg (abs_nonneg a.2) (pow_nonneg hρ a.1.length))

end Paper7.GlobalTaylor
#print axioms Paper7.GlobalTaylor.mass_times
#print axioms Paper7.GlobalTaylor.mass_trim

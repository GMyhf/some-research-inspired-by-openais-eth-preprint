import Paper7.FourCloneMomentLocalLaw
import Paper7.FourCloneMomentConditionalMean
/-! A marker row forces an even linear form precisely in the event used
below. Its two named markers are distinct whenever a shifted column exists.
All probability computations take place on the actual independent fair bits. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers
open MainAverage FourCloneMoment FourCloneMoment.LocalLaw
open scoped Classical BigOperators
variable {n:ℕ}
abbrev Tape (n:ℕ):=Fin n→Fin 2
structure Row (n:ℕ) where
  first:Fin n
  second:Option (Fin n)
  distinct:second≠some first

def Row.support (d:Row n):Finset (Fin n):=insert d.first d.second.toFinset
def Row.hit (d:Row n) (x:Tape n):Prop:=x d.first=1 ∧ ∀j,d.second=some j→x j=0
def Row.score (d:Row n) (x:Tape n):ℤ:=if d.hit x then 4 else 0
def Row.mass (d:Row n):ℤ:=if d.second.isSome then 1 else 2
def Row.center (d:Row n) (x:Tape n):ℤ:=d.score x-d.mass

theorem Row.support_size (d:Row n):d.support.card≤2:=by
  cases h:d.second with
  | none=>simp [support,h]
  | some j=>simp only [support,h,Option.toFinset_some];exact (Finset.card_insert_le ..).trans (by simp)

theorem Row.local_ (d:Row n):Sees d.support d.center:=by
  intro x y same
  have one:=same d.first (by simp [support])
  have other (j:Fin n) (h:d.second=some j):x j=y j:=same j (by simp [support,h])
  have e:d.hit x ↔d.hit y:=by
    constructor <;> rintro ⟨h,ht⟩
    · exact ⟨one ▸ h,fun j e=>(other j e) ▸ ht j e⟩
    · exact ⟨one.symm ▸ h,fun j e=>(other j e).symm ▸ ht j e⟩
  simp only [center,score,e]

theorem atom (i:Fin n) (b:Fin 2):mean (fun x:Tape n=>indicator (x i=b))=1/2:=by
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using Lens.mean_collision (Lens.key i) (fun _=>b) (fun _ _=>rfl)

theorem Row.expectation (d:Row n):mean (fun x:Tape n=>(d.score x:ℚ))=(d.mass:ℚ):=by
  cases h:d.second with
  | none=>
    have point(x:Tape n):(d.score x:ℚ)=4*indicator (x d.first=1):=by by_cases b:x d.first=1 <;>simp [score,hit,h,b,indicator]
    simp_rw [point];rw [constant_multiple,atom];norm_num [mass,h]
  | some j=>
    have ne:d.first≠j:=by rintro rfl;exact d.distinct h
    let f:=fun x:Tape n=>indicator (x d.first=1)
    let g:=fun x:Tape n=>indicator (x j=0)
    have point(x:Tape n):(d.score x:ℚ)=4*(f x*g x):=by
      by_cases a:x d.first=1 <;>by_cases c:x j=0 <;>simp [score,hit,h,a,c,f,g,indicator]
    have left:Sees {d.first} f:=by intro x y eq_;simp only [f,eq_ _ (Finset.mem_singleton_self _)]
    have right:Sees {j} g:=by intro x y eq_;simp only [g,eq_ _ (Finset.mem_singleton_self _)]
    simp_rw [point];rw [constant_multiple,independent _ _ (by simpa using ne.symm) f g left right,atom,atom]
    norm_num [mass,h]

theorem Row.centered (d:Row n):mean (fun x:Tape n=>(d.center x:ℚ))=0:=by
  simp only [center,Int.cast_sub,mean_sub,mean_const,expectation,sub_self]
theorem Row.bounded (d:Row n) (x:Tape n):-4≤d.center x ∧ d.center x≤4:=by
  cases h:d.second <;>by_cases p:d.hit x <;>simp [center,mass,score,h,p]
theorem covariance (d e:Row n) (apart:Disjoint d.support e.support):
    mean (fun x:Tape n=>(d.center x:ℚ)*(e.center x:ℚ))=0:=by
  rw [independent _ _ apart _ _ (fun x y h=>congrArg (fun z:ℤ=>(z:ℚ)) (d.local_ x y h))
    (fun x y h=>congrArg (fun z:ℤ=>(z:ℚ)) (e.local_ x y h)),d.centered,zero_mul]
theorem covariance_cap (d e:Row n):mean (fun x:Tape n=>(d.center x:ℚ)*(e.center x:ℚ))≤16:=by
  apply (mean_mono (Y:=fun _:Tape n=>(16:ℚ)) ?_).trans_eq (mean_const _);intro x
  obtain ⟨a,b⟩:=d.bounded x;obtain ⟨c,f⟩:=e.bounded x
  have lim:d.center x*e.center x≤16:=by
    nlinarith only [mul_nonneg (show 0≤4-d.center x by omega) (show 0≤4+e.center x by omega),
      mul_nonneg (show 0≤4+d.center x by omega) (show 0≤4-e.center x by omega)]
  change (d.center x:ℚ)*(e.center x:ℚ)≤16
  exact_mod_cast lim
end Paper7.OrdinaryMenuMarkers
#print axioms Paper7.OrdinaryMenuMarkers.Row.expectation
#print axioms Paper7.OrdinaryMenuMarkers.covariance
